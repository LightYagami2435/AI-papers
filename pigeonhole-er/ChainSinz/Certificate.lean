import ChainSinz.Grid
import ChainSinz.Dag
import ChainSinz.Budget

namespace ChainSinz
open LeanCNF.ResolutionBasics

/-- Flatten the input namespace for serialization. Gate i has DIMACS number
base+i+1. A triangle bound in readAt makes forward references unrepresentable
in the semantic extension table. The raw format additionally rejects them. -/
def base (n : Nat) := n*n + (n+1)*n + (n+1)*(n-1)
structure Certificate where
  gates : Array (Int × Int)
  steps : List (Nat × Nat × Int)
  deriving Repr

def readAt {k : Nat} (bound stage : Nat) (hs : stage ≤ k) (z : Int) :
    Literal (ExtVar Nat k) :=
  let a := z.natAbs
  let v : ExtVar Nat k :=
    if h : bound < a ∧ a ≤ bound+stage then .inr ⟨a-bound-1, by omega⟩
    else .inl a
  (v,decide (0 < z))

theorem readAt_lt {k bound : Nat} (i j : Fin k) (z : Int)
    (h : (readAt bound i.val (Nat.le_of_lt i.isLt) z).1 = Sum.inr j) : j < i := by
  unfold readAt at h; dsimp only at h
  split at h
  · cases h; change z.natAbs - bound - 1 < i.val; omega
  · contradiction

def Certificate.table (c : Certificate) (n : Nat) : Table Nat c.gates.size where
  left i := readAt (base n) i.val (Nat.le_of_lt i.isLt) c.gates[i].1
  right i := readAt (base n) i.val (Nat.le_of_lt i.isLt) c.gates[i].2
  left_lt i j := readAt_lt i j _
  right_lt i j := readAt_lt i j _

def Certificate.program (c : Certificate) (n : Nat) : List (Step (ExtVar Nat c.gates.size)) :=
  c.steps.map fun (a,b,z) => ⟨a,b,readAt (base n) c.gates.size (Nat.le_refl _) z⟩

def Certificate.wellFormed (c : Certificate) (n : Nat) : Bool :=
  (List.finRange c.gates.size).all (fun i =>
    let (a,b) := c.gates[i]
    a != 0 && b != 0 && a.natAbs != b.natAbs &&
      decide (a.natAbs ≤ base n+i) && decide (b.natAbs ≤ base n+i)) &&
  c.steps.all (fun (_,_,z) => z != 0 && decide (z.natAbs ≤ base n+c.gates.size))

def Certificate.check (c : Certificate) (n : Nat) : Bool :=
  c.wellFormed n && accepts (inputs n) (c.table n) (c.program n)

theorem Certificate.derives {c : Certificate} {n : Nat} (ok : c.check n = true) :
    ER (formula n) (c.table n) ∅ :=
  accepts_derives (fun _ hc => formula_width (List.mem_toFinset.mpr hc)) (Bool.and_eq_true_iff.mp ok).2

@[simp] theorem Certificate.program_length (c : Certificate) (n : Nat) :
    (c.program n).length = c.steps.length := by simp [Certificate.program]

/-- The family-level target. Constants are chosen before the hole count.
The program is a DAG with one exact strict-width inference per instruction. -/
def Coefficient23 : Prop :=
  ∃ (gen : Nat → Certificate) (cr ce : Nat), ∀ n, 0 < n →
    (gen n).check n = true ∧
    (gen n).steps.length ≤ 23*n^2 + cr*Budget.remainder n ∧
    (gen n).gates.size ≤ 2*n^2 + ce*Budget.remainder n

/-- It suffices to give a valid constructor with the indicated dense budgets
and absolute lower-order allowances. This lemma does not assume Coefficient23. -/
theorem of_phase_bounds (gen : Nat → Certificate) (r e : Nat)
    (proof : ∀ n, 0 < n → (gen n).check n = true)
    (rs : ∀ n, 0 < n → (gen n).steps.length ≤ Budget.denseR n + r*Budget.remainder n)
    (es : ∀ n, 0 < n → (gen n).gates.size ≤ Budget.denseE n + e*Budget.remainder n) :
    Coefficient23 := by
  refine ⟨gen,27+r,4+e,fun n hn => ⟨proof n hn,?_,?_⟩⟩
  · calc
      _ ≤ _ := rs n hn
      _ ≤ _ := Nat.add_le_add_right (Budget.denseR_le n hn) _
      _ = _ := by ring
  · calc
      _ ≤ _ := es n hn
      _ ≤ _ := Nat.add_le_add_right (Budget.denseE_le n hn) _
      _ = _ := by ring

end ChainSinz
