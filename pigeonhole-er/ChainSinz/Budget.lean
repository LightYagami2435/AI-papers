import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ChainSinz
namespace Budget

/-- With q+1 intervals remaining, padding to even and halving leaves q/2+1.
Recording only the new heights avoids counting the final singleton twice. -/
def heights (q : Nat) : List Nat :=
  if q = 0 then [] else (q/2+1) :: heights (q/2)
termination_by q
decreasing_by omega

theorem height_count (q : Nat) (hq : 0 < q) : (heights q).length = q.log2+1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rw [heights, if_neg (by omega : ¬q = 0), List.length_cons]
    by_cases h : 2 ≤ q
    · rw [ih (q/2) (by omega) (by omega), Nat.log2_def q, if_pos h]
    · have : q = 1 := by omega
      subst q; rw [heights]; decide

theorem height_sum (q : Nat) : (heights q).sum ≤ q + (heights q).length := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q = 0
    · subst q; rw [heights]; decide
    · have s := ih (q/2) (by omega)
      rw [heights, if_neg h, List.sum_cons, List.length_cons]; omega

def L (n : Nat) := n.log2+1
def remainder (n : Nat) := n*(L n)^3
def denseR (n : Nat) :=
  19*n*(heights n).sum + 4*n*(heights n).length + 4*n*(n+1)
def denseE (n : Nat) := 2*n*((heights n).sum + (heights n).length)

private theorem small (n : Nat) : L n ≤ (L n)^3 := by
  have h : 1 ≤ L n := by simp [L]
  calc L n = L n*1*1 := by simp
       _ ≤ L n*L n*L n := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
       _ = _ := by ring

theorem denseR_le (n : Nat) (hn : 0 < n) : denseR n ≤ 23*n^2 + 27*remainder n := by
  have len : (heights n).length = L n := height_count n hn
  have h := height_sum n
  rw [len] at h
  unfold denseR; rw [len]
  calc
    _ ≤ 19*n*(n+L n) + 4*n*L n + 4*n*(n+1) := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _
    _ = 23*n^2 + 23*n*L n + 4*n*1 := by ring
    _ ≤ 23*n^2 + 23*n*((L n)^3) + 4*n*((L n)^3) := by
      have m : 1 ≤ L n := by simp [L]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (small n)) _)
        (Nat.mul_le_mul_left _ (m.trans (small n)))
    _ = _ := by unfold remainder; ring

theorem denseE_le (n : Nat) (hn : 0 < n) : denseE n ≤ 2*n^2 + 4*remainder n := by
  have len : (heights n).length = L n := height_count n hn
  have h := height_sum n; rw [len] at h
  unfold denseE; rw [len]
  calc
    _ ≤ 2*n*((n+L n)+L n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ = 2*n^2+4*n*L n := by ring
    _ ≤ 2*n^2+4*n*((L n)^3) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (small n)) _
    _ = _ := by unfold remainder; ring

end Budget
end ChainSinz
