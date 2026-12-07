import ChainSinz.Tovey.Incidence
import ChainSinz.Bank

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics
abbrev Op := Int × Int
abbrev Instr := Nat × Nat × Int
def getOp (ops : Array Op) (j : Nat) : Op := ops[j]?.getD (0,0)

def table (N k : Nat) (op : Nat→Op) : Table Nat k where
  left i := readAt N i.val (Nat.le_of_lt i.isLt) (op i).1
  right i := readAt N i.val (Nat.le_of_lt i.isLt) (op i).2
  left_lt i j := readAt_lt i j _
  right_lt i j := readAt_lt i j _

def program (N k : Nat) (ss : List Instr) : List (Step (ExtVar Nat k)) :=
  ss.map fun (i,j,z) => ⟨i,j,readAt N k le_rfl z⟩

def legalOp (N i : Nat) (ab : Op) :=
  ab.1 != 0 && ab.2 != 0 && ab.1.natAbs != ab.2.natAbs &&
    decide (ab.1.natAbs≤N+i) && decide (ab.2.natAbs≤N+i)

def checkData (n k : Nat) (op : Nat→Op) (ss : List Instr) :=
  (List.range k).all (fun i => legalOp (bound n) i (op i)) &&
  ss.all (fun (_,_,z) => z != 0 && decide (z.natAbs≤bound n+k)) &&
  accepts (inputs n) (table (bound n) k op) (program (bound n) k ss)

def check (n : Nat) (c : Certificate) := checkData n c.gates.size (getOp c.gates) c.steps

theorem derives {n c} (ok : check n c=true) :
    ER (formula n) (table (bound n) c.gates.size (getOp c.gates)) ∅ :=
  accepts_derives (fun _ hc => formula_width (List.mem_toFinset.mpr hc)) (Bool.and_eq_true_iff.mp ok).2

def bumpId (lo hi v : Nat) := if v≤lo then v else hi+(v-lo)
def bump (lo hi : Nat) (z : Int) := Bank.signedRaw (decide (0<z)) (bumpId lo hi z.natAbs)
def bumped (lo hi : Nat) (g : Array Op) (i : Nat) : Op :=
  (bump lo hi (getOp g i).1,bump lo hi (getOp g i).2)

theorem bump_inj {lo hi} (h : lo≤hi) : Function.Injective (bumpId lo hi) := by
  intro a b eq; unfold bumpId at eq; split_ifs at eq <;> omega

private theorem bump_read {lo hi k i} (le : lo≤hi) (s : i≤k) (z : Int) (nz : z≠0) (lim : z.natAbs≤lo+i) :
    readAt hi i s (bump lo hi z)=readAt lo i s z := by
  have pos : 0<z.natAbs := Int.natAbs_pos.mpr nz
  have pp : 0<bumpId lo hi z.natAbs := by unfold bumpId; split <;> omega
  apply Prod.ext
  · by_cases old : z.natAbs≤lo
    · simp only [readAt,bump,Bank.signed_mag,bumpId,if_pos old,
        dif_neg (show ¬(hi<z.natAbs ∧ z.natAbs≤hi+i) by omega),dif_neg (show ¬(lo<z.natAbs ∧ z.natAbs≤lo+i) by omega)]
    · have A : hi<hi+(z.natAbs-lo) ∧ hi+(z.natAbs-lo)≤hi+i := by omega
      have B : lo<z.natAbs ∧ z.natAbs≤lo+i := by omega
      simp only [readAt,bump,Bank.signed_mag,bumpId,if_neg old,dif_pos A,dif_pos B,Sum.inr.injEq]
      apply Fin.ext; dsimp; omega
  · exact Bank.signed_pos _ pp

private theorem legal_bump {lo hi i} (le : lo≤hi) {u v : Int} (old : legalOp lo i (u,v)=true) :
    legalOp hi i (bump lo hi u,bump lo hi v)=true := by
  simp only [legalOp,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at old ⊢
  obtain ⟨⟨⟨⟨un,vn⟩,diff⟩,ul⟩,vl⟩ := old
  have mag (z : Int) := Bank.signed_mag (decide (0<z)) (bumpId lo hi z.natAbs)
  have number (z : Int) (nz : z≠0) (cap : z.natAbs≤lo+i) : 0<bumpId lo hi z.natAbs ∧ bumpId lo hi z.natAbs≤hi+i := by
    have := Int.natAbs_pos.mpr nz; unfold bumpId; split <;> omega
  have a := number u un ul; have b := number v vn vl
  simp only [bump,Bank.signed_mag]
  exact ⟨⟨⟨⟨Int.natAbs_pos.mp ((mag u).symm ▸ a.1),Int.natAbs_pos.mp ((mag v).symm ▸ b.1)⟩,
    fun eq => diff (bump_inj le eq)⟩,a.2⟩,b.2⟩

theorem old_gate {n} (c : Certificate) (wf : c.wellFormed n=true) (i : Nat) (hi : i<c.gates.size) :
    legalOp (base n) i (getOp c.gates i)=true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp wf).1 (⟨i,hi⟩ : Fin c.gates.size) (by simp)
  simpa only [getOp,Array.getElem?_eq_getElem hi,Option.getD_some,legalOp] using h

theorem rebase_gates {n} (c : Certificate) (wf : c.wellFormed n=true) :
    let ops := bumped (base n) (bound n) c.gates
    table (bound n) c.gates.size ops=c.table n ∧
    ∀ i<c.gates.size, legalOp (bound n) i (ops i)=true := by
  let N := bound n
  have le : base n≤N := Nat.le_add_right ..
  constructor
  · cases target : c.table n with
    | mk left right _ _ =>
      have leftEq : (table N c.gates.size (bumped (base n) N c.gates)).left=left := by
        funext i; have e := congrArg (fun t : Table Nat c.gates.size => t.left i) target
        dsimp only at e; rw [← e]; change readAt N i.val (Nat.le_of_lt i.isLt) (bump (base n) N (getOp c.gates i.val).1)=_
        have g := old_gate c wf i.val i.isLt
        simp only [legalOp,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at g
        rw [bump_read le _ _ g.1.1.1.1 g.1.2]; simp [Certificate.table,getOp]
      have rightEq : (table N c.gates.size (bumped (base n) N c.gates)).right=right := by
        funext i; have e := congrArg (fun t : Table Nat c.gates.size => t.right i) target
        dsimp only at e; rw [← e]; change readAt N i.val (Nat.le_of_lt i.isLt) (bump (base n) N (getOp c.gates i.val).2)=_
        have g := old_gate c wf i.val i.isLt
        simp only [legalOp,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at g
        rw [bump_read le _ _ g.1.1.1.2 g.2]; simp [Certificate.table,getOp]
      cases leftEq; cases rightEq; rfl
  · exact fun i hi => legal_bump le (old_gate c wf i hi)

def Valid (N : Nat) (l : Literal (ExtVar Nat k)) : Prop := match l.1 with
  | .inl v => 0<v ∧ v≤N
  | .inr _ => True

private theorem read_valid {N i k} (s : i≤k) {z : Int} (nz : z≠0) (lim : z.natAbs≤N+i) : Valid N (readAt N i s z) := by
  by_cases gt : N<z.natAbs
  · simp [readAt,Valid,gt,lim]
  · simp [readAt,Valid,gt,Int.natAbs_pos.mpr nz,show z.natAbs≤N by omega]

def encode (N : Nat) (l : Literal (ExtVar Nat k)) :=
  Bank.signedRaw l.2 (match l.1 with | .inl v => v | .inr i => N+i.val+1)

private theorem encode_spec {N k} {l : Literal (ExtVar Nat k)} (ok : Valid N l) :
    readAt N k le_rfl (encode N l)=l ∧ encode N l≠0 ∧ (encode N l).natAbs≤N+k := by
  rcases l with ⟨v,b⟩
  let id := match v with | .inl u => u | .inr i => N+i.val+1
  have lim : 0<id ∧ id≤N+k := by
    cases v with
    | inl u => obtain ⟨nz,cap⟩ := ok; exact ⟨nz,by dsimp [id]; omega⟩
    | inr i => dsimp [id]; have := i.isLt; omega
  change readAt N k _ (Bank.signedRaw b id)=_ ∧ Bank.signedRaw b id≠0 ∧ _
  refine ⟨Prod.ext ?_ (Bank.signed_pos b lim.1),Int.natAbs_pos.mp (by simpa using lim.1),by simpa [encode,id] using lim.2⟩
  cases v with
  | inl u => obtain ⟨_,cap⟩ := ok; simp only [readAt,id,Bank.signed_mag,dif_neg (show ¬(N<u ∧ u≤N+k) by omega)]
  | inr i =>
    have cap : N<N+i.val+1 ∧ N+i.val+1≤N+k := by have := i.isLt; omega
    simp only [readAt,id,Bank.signed_mag,dif_pos cap,Sum.inr.injEq]
    apply Fin.ext; dsimp; omega

private theorem seed_valid {n k ops} (ok : ∀ i<k, legalOp (bound n) i (ops i)=true) :
    ∀ c∈axiomsFor (inputs n) (table (bound n) k ops), ∀ l∈c, Valid (bound n) l := by
  intro c hc l hl
  simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_map,List.mem_flatMap] at hc
  rcases hc with ⟨C,hC,rfl⟩|⟨i,_,hc⟩
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl; exact input_number hC hv
  · have g := ok i.val i.isLt
    simp only [legalOp,Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at g
    have A := read_valid (Nat.le_of_lt i.isLt) g.1.1.1.1 g.1.2
    have B := read_valid (Nat.le_of_lt i.isLt) g.1.1.1.2 g.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    · rcases hl with rfl|rfl; trivial; exact A
    · rcases hl with rfl|rfl; trivial; exact B
    · rcases hl with rfl|rfl|rfl; trivial; exact A; exact B

/-- A list of serialized operands has exactly the same lookup function through
its first k positions as the finite bank used in the mathematical proof. -/
private theorem table_ext {N k} {f g : Nat→Op} (h : ∀ i<k,f i=g i) : table N k f=table N k g := by
  unfold table; congr 1 <;> funext i <;> rw [h i.val i.isLt]

theorem serialize {n k ops} (gates : ∀ i<k, legalOp (bound n) i (ops i)=true)
    (ss : List (Step (ExtVar Nat k))) (ok : accepts (inputs n) (table (bound n) k ops) ss=true) :
    ∃ c : Certificate, check n c=true ∧ c.gates=Array.ofFn (fun i : Fin k => ops i) ∧ c.steps.length=ss.length := by
  have run : ∃ out, replay (axiomsFor (inputs n) (table (bound n) k ops)) ss=some out := by
    cases eq : replay _ ss with
    | none => simp [accepts,eq] at ok
    | some out => exact ⟨_,rfl⟩
  obtain ⟨out,run⟩ := run
  have valid := pivot_valid (Valid (bound n)) (seed_valid gates) run
  let prog := ss.map (fun s => (s.first,s.second,encode (bound n) s.pivot))
  let bank := Array.ofFn (fun i : Fin k => ops i)
  let c : Certificate := ⟨bank,prog⟩
  have pack : program (bound n) k prog=ss := by
    unfold program; simp only [prog,List.map_map]; conv_rhs => rw [← List.map_id ss]
    apply List.map_congr_left; intro s hs; simp [(encode_spec (valid s hs)).1]
  have lookup (i : Nat) (hi : i<k) : getOp bank i=ops i := by simp [bank,getOp,hi]
  refine ⟨c,?_,rfl,by simp [c,prog]⟩
  change checkData n bank.size (getOp bank) prog=true
  have size : bank.size=k := by simp [bank]
  rw [size]; unfold checkData; apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun i hi => ?_),List.all_eq_true.mpr ?_⟩,?_⟩
  · rw [lookup _ (List.mem_range.mp hi)]; exact gates _ (List.mem_range.mp hi)
  · intro s hs; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    have h := encode_spec (valid v hv); simp [h.2.1,h.2.2]
  · rwa [table_ext lookup,pack]
end ChainSinz.Tovey
