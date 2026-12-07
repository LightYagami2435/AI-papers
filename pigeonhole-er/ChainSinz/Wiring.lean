import ChainSinz.Bank
import ChainSinz.SortCost

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section

abbrev Vec := Nat → Expr
abbrev Mat := Nat → Vec
def readVec (n : Nat) (G : Requests) (a : Vec) : Boundary (BankVars n G) := fun j => wire n G (a j)

structure Circuit (α : Type) where
  out : α
  need : Requests

def tab (k : Nat) (f : Nat → Requests) : Requests :=
  match k with
  | 0 => ∅
  | k+1 => tab k f ∪ f k

theorem tab_sub {k i : Nat} (hi : i<k) (f : Nat → Requests) : f i ⊆ tab k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · subst i; exact Finset.subset_union_right
    · exact (ih (by omega)).trans Finset.subset_union_left

theorem tab_size (k c : Nat) (f : Nat → Requests) (h : ∀ i<k, (f i).card≤c) :
    (tab k f).card ≤ k*c := by
  induction k with
  | zero => simp [tab]
  | succ k ih =>
    apply (Finset.card_union_le ..).trans
    rw [Nat.succ_mul]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h k (by omega))

def joinKey (a b : Expr) := a.inv.meet b.inv
def cmpKeys (a b : Expr) : Requests := {a.meet b,joinKey a b}
def cmp0 (a b : Vec) : Circuit Vec :=
  ⟨fun i => if i=0 then (a 0).join (b 0) else if i=1 then (a 0).meet (b 0) else .bot,
    cmpKeys (a 0) (b 0)⟩
def weave (m : Nat) (e o : Vec) : Circuit Vec :=
  ⟨fun j =>
    if j≥2*m then .bot
    else if j=0 then e 0
    else if j=2*m-1 then o (m-1)
    else if j%2=0 then (e (j/2)).meet (o (j/2-1))
    else (e (j/2+1)).join (o (j/2)),
    tab (m-1) (fun i => cmpKeys (e (i+1)) (o i))⟩

def merge : Nat → Vec → Vec → Circuit Vec
  | 0,a,b => cmp0 a b
  | d+1,a,b =>
    let e := merge d (fun i => a (2*i)) (fun i => b (2*i))
    let o := merge d (fun i => a (2*i+1)) (fun i => b (2*i+1))
    let w := weave (width (d+1)) e.out o.out
    ⟨w.out,(e.need ∪ o.need) ∪ w.need⟩

def sorter : Nat → Vec → Circuit Vec
  | 0,a => ⟨a,∅⟩
  | d+1,a =>
    let l := sorter d a
    let r := sorter d (fun i => a (width d+i))
    let z := merge d l.out r.out
    ⟨z.out,(l.need ∪ r.need) ∪ z.need⟩

def mergeCount : Nat → Nat
  | 0 => 1
  | d+1 => 2*mergeCount d + (width (d+1)-1)
def sortCount : Nat → Nat
  | 0 => 0
  | d+1 => 2*sortCount d + mergeCount d

theorem merge_size (d : Nat) (a b : Vec) : (merge d a b).need.card ≤ 2*mergeCount d := by
  induction d generalizing a b with
  | zero => exact Finset.card_le_two
  | succ d ih =>
    dsimp only [merge,mergeCount]
    have w := tab_size (width (d+1)-1) 2 (fun i =>
      cmpKeys ((merge d (fun k => a (2*k)) (fun k => b (2*k))).out (i+1))
        ((merge d (fun k => a (2*k+1)) (fun k => b (2*k+1))).out i)) (fun _ _ => Finset.card_le_two)
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add (Finset.card_union_le ..) w).trans
    have e := ih (fun k => a (2*k)) (fun k => b (2*k))
    have o := ih (fun k => a (2*k+1)) (fun k => b (2*k+1)); omega

theorem sorter_size (d : Nat) (a : Vec) : (sorter d a).need.card ≤ 2*sortCount d := by
  induction d generalizing a with
  | zero => simp [sorter,sortCount]
  | succ d ih =>
    dsimp only [sorter,sortCount]
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add (Finset.card_union_le ..) (merge_size ..)).trans
    have l := ih a; have r := ih (fun i => a (width d+i)); omega

theorem merge_count_bound (d : Nat) : mergeCount d ≤ width d*(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [mergeCount,width_succ]
    have small := Nat.sub_le (2*width d) 1
    nlinarith

theorem sort_count_bound (d : Nat) : sortCount d ≤ width d*d^2 := by
  induction d with
  | zero => decide
  | succ d ih => rw [sortCount,width_succ]; have m := merge_count_bound d; nlinarith

theorem merge_stop (d : Nat) (a b : Vec) : (merge d a b).out (2*width d) = .bot := by
  cases d with
  | zero => rfl
  | succ d => simp only [merge,weave,ge_iff_le,le_refl,if_true]

theorem weave_even {m i : Nat} (hm : 0<m) (hi : i<m) (e o : Vec) :
    (weave m e o).out (2*i) = if i=0 then e 0 else (e i).meet (o (i-1)) := by
  simp [weave,show ¬2*m≤2*i by omega,show 2*i ≠ 2*m-1 by omega]
theorem weave_odd {m i : Nat} (hm : 0<m) (hi : i<m) (e o : Vec) :
    (weave m e o).out (2*i+1) = if i=m-1 then o i else (e (i+1)).join (o i) := by
  by_cases last : i=m-1
  · subst i; simp [weave,show 2*(m-1)+1 = 2*m-1 by omega,show ¬2*m ≤ 2*m-1 by omega,
      show 2*m-1≠0 by omega]
  · simp [weave,last,show ¬2*m ≤ 2*i+1 by omega,show ¬2*i+1=2*m-1 by omega,
      show (2*i+1)/2 = i by omega]

private theorem layer_wire {n G m} (hm : 0<m) (e o : Vec) (stop : e m = .bot)
    (ok : (weave m e o).need ⊆ G) :
    MergeLayer (seed n G) (m-1) (readVec n G e) (readVec n G o) (readVec n G (weave m e o).out) := by
  have get (i : Nat) (hi : i<m-1) := (tab_sub hi (fun k => cmpKeys (e (k+1)) (o k))).trans ok
  constructor
  · intro i hi; change AndGate _ _ _ (wire n G ((weave m e o).out (2*i)))
    rw [weave_even hm (by omega)]
    cases i with
    | zero => exact andComm (andTrue ..)
    | succ i =>
      apply wire_meet
      exact get i (by omega) (by simp [cmpKeys])
  · intro i hi; change OrGate _ _ _ (wire n G ((weave m e o).out (2*i+1)))
    rw [weave_odd hm (by omega)]
    by_cases last : i=m-1
    · rw [if_pos last]
      have s : e (i+1) = .bot := by rwa [show i+1=m by omega]
      change OrGate _ (wire n G (e (i+1))) _ _
      rw [s,wire_bot]; apply asOr; exact andTrue ..
    · rw [if_neg last]; exact wire_join (get i (by omega) (by simp [cmpKeys,joinKey]))
  · change wire n G (e (m-1+1))=ff
    rw [show m-1+1=m by omega,stop,wire_bot]

theorem merge_wire (n d : Nat) (G : Requests) (a b : Vec) (ok : (merge d a b).need ⊆ G) :
    Merge (seed n G) d (readVec n G a) (readVec n G b) (readVec n G (merge d a b).out) := by
  induction d generalizing a b with
  | zero =>
    exact .one (wire_join (ok (by simp [merge,cmp0,cmpKeys,joinKey])))
      (wire_meet (ok (by simp [merge,cmp0,cmpKeys])))
  | succ d ih =>
    have e := ih (fun i => a (2*i)) (fun i => b (2*i)) (Finset.subset_union_left.trans (Finset.subset_union_left.trans ok))
    have o := ih (fun i => a (2*i+1)) (fun i => b (2*i+1)) (Finset.subset_union_right.trans (Finset.subset_union_left.trans ok))
    exact .join e o (layer_wire (width_pos _) _ _ (by rw [width_succ]; exact merge_stop ..) (Finset.subset_union_right.trans ok))

theorem sorter_wire (n d : Nat) (G : Requests) (a : Vec) (ok : (sorter d a).need ⊆ G) :
    SortCircuit (seed n G) d (readVec n G a) (readVec n G (sorter d a).out) := by
  induction d generalizing a with
  | zero => exact .singleton _
  | succ d ih =>
    exact .halves (ih a (Finset.subset_union_left.trans (Finset.subset_union_left.trans ok)))
      (ih _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans ok)))
      (merge_wire _ _ _ _ _ (Finset.subset_union_right.trans ok))

end
end ChainSinz.Bank
