import ChainSinz.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace ChainSinz.OddEven
open LeanCNF.ResolutionBasics

theorem point_bound (d : Nat) : pointCost d ≤ 8*width d*(d+1) := by
  induction d with
  | zero => decide
  | succ d ih => rw [pointCost,width_succ]; nlinarith

theorem shift_bound (d : Nat) : shiftCost d ≤ 24*width d*(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [shiftCost,width_succ]
    have p := point_bound d
    have small : 2*width d-1≤2*width d := Nat.sub_le .. 
    nlinarith

theorem merge_bound (d : Nat) : mergeProofCost d ≤ 32*width d*(d+1)^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [mergeProofCost,width_succ]
    have p := point_bound d; have s := shift_bound d
    nlinarith

theorem sort_bound (d : Nat) : sortProofCost d ≤ 32*width d*(d+1)^3 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sortProofCost,width_succ]
    have m := merge_bound d
    nlinarith

theorem padded_width (n : Nat) (hn : 0<n) : n < width (Budget.L n) ∧ width (Budget.L n) ≤ 2*n := by
  exact ⟨Nat.lt_log2_self,by
    rw [Budget.L,width_succ]; apply Nat.mul_le_mul_left; exact Nat.log2_self_le (Nat.ne_of_gt hn)⟩

theorem padded_sort_bound (n : Nat) (hn : 0<n) :
    sortProofCost (Budget.L n) ≤ 512*Budget.remainder n := by
  have h := (padded_width n hn).2
  have hL : Budget.L n+1 ≤ 2*Budget.L n := by unfold Budget.L; omega
  calc
    _ ≤ _ := sort_bound (Budget.L n)
    _ ≤ 32*(2*n)*(2*Budget.L n)^3 := by gcongr
    _ = _ := by unfold Budget.remainder; ring

/-- A complete strict proof that the padded sorter outputs are nonincreasing,
within the lower-order budget of the PHP theorem. -/
theorem padded_sort_certificate {V : Type} [DecidableEq V] {n : Nat} (hn : 0<n)
    {src db : Array (Clause V)} {a z : Boundary V} (s : SortCircuit src (Budget.L n) a z)
    (prior : Segment src db t) :
    ∃ out, Segment db out (512*Budget.remainder n) ∧ Rel out (width (Budget.L n)) 1 z z := by
  obtain ⟨out,run,sorted⟩ := sorted_network s prior
  exact ⟨out,segment_le run (padded_sort_bound n hn),sorted⟩

end ChainSinz.OddEven
