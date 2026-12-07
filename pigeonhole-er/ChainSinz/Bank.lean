import ChainSinz.Gates
import ChainSinz.Serialize
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Sort

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization
namespace Bank

/-- Names shared by the rank circuit. Complementing a wire allocates no gate. -/
inductive Expr
  | bot
  | input (id : Nat)
  | inv (a : Expr)
  | meet (a b : Expr)
  deriving DecidableEq, Repr
namespace Expr
def code : Expr → Nat
  | bot => 0
  | input i => 4*i+1
  | inv a => 4*a.code+2
  | meet a b => 4*Nat.pair a.code b.code+3

private theorem code_inj_aux (a b : Expr) (h : a.code=b.code) : a=b := by
  induction a generalizing b with
  | bot => cases b <;> simp_all [code]
  | input i => cases b <;> simp_all [code] <;> omega
  | inv a ih =>
    cases b with
    | inv b => exact congrArg inv (ih b (by simp only [code] at h; omega))
    | _ => simp only [code] at h; omega
  | meet a a₂ ia ib =>
    cases b with
    | meet c d =>
      have pair : Nat.pair a.code a₂.code = Nat.pair c.code d.code := by simp only [code] at h; omega
      have eq := Nat.pair_eq_pair.mp pair
      rw [ia c eq.1,ib d eq.2]
    | _ => simp only [code] at h; omega

noncomputable instance : LinearOrder Expr := LinearOrder.lift' code (fun a b h => code_inj_aux a b h)
def join (a b : Expr) := inv (meet (inv a) (inv b))
end Expr
noncomputable section
abbrev Requests := Finset Expr
def slot (G : Requests) (x : Expr) (hx : x ∈ G) : Fin G.card := (G.orderIsoOfFin rfl).symm ⟨x,hx⟩
def name (G : Requests) (i : Fin G.card) : Expr := (G.orderIsoOfFin rfl i).val
theorem name_slot {G : Requests} {x} (hx : x ∈ G) : name G (slot G x hx) = x :=
  congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply _)
theorem slot_lt {G : Requests} {x y} (hx : x∈G) (hy : y∈G) (h : x.code<y.code) :
    slot G x hx < slot G y hy := (G.orderIsoOfFin rfl).symm.strictMono (show x<y from h)

abbrev Raw := Bit Nat

def simple : Raw → Raw → Option Raw
  | (none,true), _ => some ff
  | (none,false), b => some b
  | _, (none,true) => some ff
  | a, (none,false) => some a
  | (some i,p), (some j,q) => if i=j then if p=q then some (some i,p) else some ff else none

def eval (n : Nat) (G : Requests) : Expr → Raw
  | .bot => ff
  | .input i => if 0<i ∧ i≤base n then (some i,true) else ff
  | .inv a => neg (eval n G a)
  | .meet a b =>
    if h : Expr.meet a b ∈ G then
      (simple (eval n G a) (eval n G b)).getD (some (base n+(slot G _ h).val+1),true)
    else ff

def Within (n : Nat) (G : Requests) (x : Expr) (v : Nat) : Prop :=
  (0<v ∧ v≤base n) ∨ ∃ y, ∃ h : y∈G, y.code≤x.code ∧ v=base n+(slot G y h).val+1

private theorem within_mono {n G x y v} (h : Within n G x v) (xy : x.code ≤ y.code) :
    Within n G y v := h.imp_right fun ⟨z,hz,sz,eq⟩ => ⟨z,hz,sz.trans xy,eq⟩

private theorem simple_mem {a b c : Raw} (h : simple a b = some c) :
    c=ff ∨ c=a ∨ c=b := by
  rcases a with ⟨_|i,p⟩ <;> rcases b with ⟨_|j,q⟩ <;> cases p <;> cases q <;>
    simp [simple,ff] at * <;> simp_all [eq_comm]

theorem eval_bound (n : Nat) (G : Requests) (x : Expr) {v : Nat}
    (hv : (eval n G x).1=some v) : Within n G x v := by
  induction x with
  | bot => contradiction
  | input i =>
    unfold eval at hv; split at hv
    · simp at hv; subst v; exact Or.inl ‹_›
    · contradiction
  | inv a ih => exact within_mono (ih hv) (by simp [Expr.code]; omega)
  | meet a b ia ib =>
    unfold eval at hv; split at hv
    next hx =>
      cases eq : simple (eval n G a) (eval n G b) with
      | none => simp [eq] at hv; exact Or.inr ⟨_,hx,le_rfl,hv.symm⟩
      | some c =>
        simp [eq] at hv
        rcases simple_mem eq with rfl|rfl|rfl
        · contradiction
        · exact within_mono (ia hv) (by have := Nat.left_le_pair a.code b.code; simp [Expr.code]; omega)
        · exact within_mono (ib hv) (by have := Nat.right_le_pair a.code b.code; simp [Expr.code]; omega)
    next => contradiction

def signedRaw (p : Bool) (v : Nat) : Int := if p then Int.ofNat v else -Int.ofNat v
@[simp] theorem signed_mag (p : Bool) (v : Nat) : (signedRaw p v).natAbs=v := by cases p <;> simp [signedRaw]
theorem signed_pos (p : Bool) {v : Nat} (hv : 0<v) : decide (0<signedRaw p v) = p := by
  cases p <;> simp [signedRaw,hv]

def args (a b : Raw) : Int × Int := match a,b with
  | (some i,p),(some j,q) => if i≠j then (signedRaw p i,signedRaw q j) else (1,2)
  | _,_ => (1,2)

def opcode (n : Nat) (G : Requests) : Expr → Int × Int
  | .meet a b => args (eval n G a) (eval n G b)
  | _ => (1,2)

def build (n : Nat) (G : Requests) : Certificate :=
  ⟨Array.ofFn (fun i : Fin G.card => opcode n G (name G i)),[]⟩
@[simp] theorem build_size (n : Nat) (G : Requests) : (build n G).gates.size=G.card := by simp [build]

private theorem argBound {n G a x v} (hx : x∈G) (lt : a.code<x.code)
    (h : (eval n G a).1=some v) : 0<v ∧ v≤base n+(slot G x hx).val := by
  rcases eval_bound _ _ _ h with h|⟨y,hy,le,rfl⟩
  · omega
  · have small := slot_lt hy hx (le.trans_lt lt); change (slot G y hy).val < (slot G x hx).val at small
    omega

private theorem cheap {n : Nat} (hn : 0<n) : 2≤base n := by
  unfold base
  have := Nat.mul_le_mul (show 1≤n+1 by omega) hn
  have := Nat.mul_le_mul hn hn
  omega

private def good (m : Nat) (v : Int × Int) := v.1 != 0 && v.2 != 0 && v.1.natAbs != v.2.natAbs &&
    decide (v.1.natAbs ≤ m) && decide (v.2.natAbs ≤ m)

theorem legal (n : Nat) (hn : 0<n) (G : Requests) : (build n G).wellFormed n = true := by
  apply Bool.and_eq_true_iff.mpr; refine ⟨?_,rfl⟩
  apply List.all_eq_true.mpr; intro i _
  let j : Fin G.card := ⟨i.val,by simpa using i.isLt⟩
  have ix : slot G (name G j) (G.orderIsoOfFin rfl j).property = j :=
    (G.orderIsoOfFin rfl).symm_apply_apply _
  have lim := cheap hn
  change good (base n+i.val) ((build n G).gates[i.val]) = true
  have read : (build n G).gates[i.val] = opcode n G (name G j) := by simp [build,j]
  rw [read]; change good (base n+j.val) _ = true
  generalize eq : name G j = t
  have member : t∈G := eq ▸ (G.orderIsoOfFin rfl j).property
  have idx : slot G t member = j := by subst t; exact ix
  unfold good
  cases t with
  | meet a b =>
    have al (v : Nat) := argBound (n:=n) (v:=v) member (a:=a) (by have := Nat.left_le_pair a.code b.code; simp [Expr.code]; omega)
    have bl (v : Nat) := argBound (n:=n) (v:=v) member (a:=b) (by have := Nat.right_le_pair a.code b.code; simp [Expr.code]; omega)
    cases ea : eval n G a with | mk xa pa =>
     cases eb : eval n G b with | mk xb pb =>
      cases xa <;> cases xb <;> simp only [opcode,ea,eb,args]
      all_goals try (norm_num; omega)
      next u v =>
        have au := al u (by simp [ea]); have bv := bl v (by simp [eb])
        rw [idx] at au bv
        split
        · simp [Int.natAbs_pos.mp (by simpa using au.1 : 0<(signedRaw pa u).natAbs),
            Int.natAbs_pos.mp (by simpa using bv.1 : 0<(signedRaw pb v).natAbs),au.2,bv.2, *]
        · norm_num; omega
  | _ => norm_num [opcode]; omega

def varAt (n k v : Nat) : ExtVar Nat k :=
  if h : base n < v ∧ v ≤ base n+k then .inr ⟨v-base n-1, by omega⟩ else .inl v

def liftRaw (n k : Nat) : Raw → Bit (ExtVar Nat k)
  | (none,p) => (none,p)
  | (some v,p) => real (varAt n k v,p)

@[simp] theorem lift_neg (n k : Nat) (a : Raw) : liftRaw n k (neg a) = neg (liftRaw n k a) := by
  rcases a with ⟨_|v,p⟩ <;> rfl
@[simp] theorem lift_ff (n k : Nat) : liftRaw n k ff = ff := rfl

private theorem read_signed (n : Nat) {s k v : Nat} (hs : s≤k) (hv : 0<v)
    (hb : v≤base n+s) (p : Bool) : readAt (base n) s hs (signedRaw p v) = (varAt n k v,p) := by
  have hb' : v≤base n+k := by omega
  by_cases h : base n<v <;> simp [readAt,varAt,signed_pos _ hv,h,hb,hb']

theorem simple_sound (n k : Nat) (db : Array (Clause (ExtVar Nat k))) {a b c : Raw}
    (h : simple a b = some c) : AndGate db (liftRaw n k a) (liftRaw n k b) (liftRaw n k c) := by
  rcases a with ⟨_|u,p⟩
  · cases p
    · simp only [simple,Option.some.injEq] at h; subst c; exact andTrue .. 
    · simp only [simple,Option.some.injEq] at h; subst c; exact andFalse ..
  · rcases b with ⟨_|v,q⟩
    · cases q
      · simp only [simple,Option.some.injEq] at h; subst c; exact andComm (andTrue ..)
      · simp only [simple,Option.some.injEq] at h; subst c; exact andComm (andFalse ..)
    · by_cases same : u=v
      · subst v; cases p <;> cases q <;> simp [simple] at h <;> subst c
        all_goals first | exact andSame .. | exact andOpposite ..
      · simp [simple,same] at h

abbrev BankVars (n : Nat) (G : Requests) := ExtVar Nat (build n G).gates.size
def wire (n : Nat) (G : Requests) (x : Expr) : Bit (BankVars n G) :=
  liftRaw n (build n G).gates.size (eval n G x)
abbrev seed (n : Nat) (G : Requests) := Seed n ((build n G).table n)

@[simp] theorem wire_inv (n : Nat) (G : Requests) (x : Expr) : wire n G x.inv = neg (wire n G x) :=
  lift_neg .. 
@[simp] theorem wire_bot (n : Nat) (G : Requests) : wire n G .bot = ff := rfl
theorem wire_meet {n : Nat} {G : Requests} {a b : Expr} (h : a.meet b ∈ G) :
    AndGate (seed n G) (wire n G a) (wire n G b) (wire n G (a.meet b)) := by
  let c := build n G
  let j := slot G (a.meet b) h
  let i : Fin c.gates.size := ⟨j.val, by simp [c]⟩
  have fresh : varAt n c.gates.size (base n+j.val+1) = Sum.inr i := by
    have bound : base n+j.val+1 ≤ base n+c.gates.size := by have := i.isLt; change j.val < _ at this; omega
    simp only [varAt,dif_pos (show base n < base n+j.val+1 ∧ _ from ⟨by omega,bound⟩),Sum.inr.injEq]
    apply Fin.ext; dsimp [i]; omega
  have code : c.gates[i] = args (eval n G a) (eval n G b) := by
    change (Array.ofFn (fun j : Fin G.card => opcode n G (name G j)))[i.val] = _
    simp only [Array.getElem_ofFn]
    change opcode n G (name G (slot G (a.meet b) h)) = _
    rw [name_slot h]; rfl
  have al (v : Nat) := argBound (n:=n) (v:=v) h (a:=a) (by have := Nat.left_le_pair a.code b.code; simp [Expr.code]; omega)
  have bl (v : Nat) := argBound (n:=n) (v:=v) h (a:=b) (by have := Nat.right_le_pair a.code b.code; simp [Expr.code]; omega)
  unfold wire; rw [eval,dif_pos h]
  cases sm : simple (eval n G a) (eval n G b) with
  | some z => exact simple_sound _ _ _ sm
  | none =>
    have gg := tableAnd (c.table n) (inputs n) i
    cases ea : eval n G a with | mk xa pa =>
     cases eb : eval n G b with | mk xb pb =>
      cases xa with
      | none => cases pa <;> simp [ea,eb,simple] at sm
      | some u =>
        cases xb with
        | none => cases pb <;> simp [ea,eb,simple] at sm
        | some v =>
          have uv : u≠v := by intro eq; subst v; cases pa <;> cases pb <;> simp [ea,eb,simple] at sm
          have au := al u (by simp [ea]); have bv := bl v (by simp [eb])
          rw [ea,eb] at code; simp only [args,if_pos uv] at code
          have left : (c.table n).left i = (varAt n c.gates.size u,pa) := by
            change readAt (base n) i.val (Nat.le_of_lt i.isLt) c.gates[i].1 = _; rw [code]
            exact read_signed _ (Nat.le_of_lt i.isLt) au.1 au.2 _
          have right : (c.table n).right i = (varAt n c.gates.size v,pb) := by
            change readAt (base n) i.val (Nat.le_of_lt i.isLt) c.gates[i].2 = _; rw [code]
            exact read_signed _ (Nat.le_of_lt i.isLt) bv.1 bv.2 _
          rw [left,right] at gg
          change AndGate _ (real (varAt n c.gates.size u,pa)) (real (varAt n c.gates.size v,pb))
            (real (varAt n c.gates.size (base n+j.val+1),true))
          rw [fresh]; exact gg

theorem wire_join {n : Nat} {G : Requests} {a b : Expr} (h : a.inv.meet b.inv ∈ G) :
    OrGate (seed n G) (wire n G a) (wire n G b) (wire n G (a.join b)) := by
  apply asOr; simpa only [Expr.join,wire_inv,neg_neg] using wire_meet (n:=n) h

end
end Bank
end ChainSinz
