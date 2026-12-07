import ChainSinz.Budget
import Mathlib.Data.List.Range

namespace ChainSinz
namespace Labels

/-- The physical labels of a live prefix of length t followed by repetitions of
its last boundary. A zero-length prefix describes a wholly padded interval. -/
def label (start t i : Nat) := start + min i t

theorem low_label (a t k i : Nat) (hi : i≤k) :
    label a (min t k) i = label a t i := by unfold label; omega

theorem high_label (a t k i : Nat) :
    label (a+min t k) (t-k) i = label a t (k+i) := by unfold label; omega

/-- Terminal endpoints in lexicographic forward-history order. The height is
q+1 even when there are fewer than q+1 distinct physical intervals. -/
def endpoints (q a t : Nat) : List (Nat × Nat) :=
  if q=0 then [(a,a+min t 1)] else
    let k := q/2+1
    endpoints (q/2) a (min t k) ++ endpoints (q/2) (a+min t k) (t-k)
termination_by q
decreasing_by all_goals omega

theorem endpoint_form {q a t : Nat} {p : Nat × Nat} (h : p ∈ endpoints q a t) :
    p.2 = p.1 ∨ p.2 = p.1+1 := by
  induction q using Nat.strong_induction_on generalizing a t with
  | h q ih =>
    by_cases e : q=0
    · rw [endpoints,if_pos e] at h; rcases List.mem_singleton.mp h with rfl; dsimp; omega
    · rw [endpoints,if_neg e] at h
      rcases List.mem_append.mp h with l|r <;> apply ih (q/2) (by omega) <;> assumption

def realStarts (ps : List (Nat × Nat)) :=
  ps.filterMap fun p => if p.1 < p.2 then some p.1 else none

/-- Every real row occurs exactly once. A repeated boundary is never counted,
even if the corresponding history goes through several padded stages. -/
theorem realStarts_eq (q a t : Nat) (ht : t≤q+1) :
    realStarts (endpoints q a t) = List.range' a t := by
  induction q using Nat.strong_induction_on generalizing a t with
  | h q ih =>
    by_cases e : q=0
    · subst q; rw [endpoints,if_pos rfl]
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [realStarts]
    · rw [endpoints,if_neg e]
      change realStarts (_ ++ _) = _
      unfold realStarts; rw [List.filterMap_append]
      change realStarts _ ++ realStarts _ = _
      rw [ih (q/2) (by omega) a (min t (q/2+1)) (by omega),
        ih (q/2) (by omega) (a+min t (q/2+1)) (t-(q/2+1)) (by omega)]
      have eq : min t (q/2+1) + (t-(q/2+1)) = t := by omega
      rw [List.range'_append_1,eq]

theorem history_count (q a t : Nat) :
    (endpoints q a t).length = 2^(Budget.heights q).length := by
  induction q using Nat.strong_induction_on generalizing a t with
  | h q ih =>
    by_cases e : q=0
    · rw [endpoints,if_pos e,Budget.heights,if_pos e]; simp
    · rw [endpoints,if_neg e,Budget.heights,if_neg e,List.length_cons,List.length_append,
        ih (q/2) (by omega),ih (q/2) (by omega),pow_succ]; omega

theorem initial_rows (n : Nat) :
    realStarts (endpoints n 0 (n+1)) = List.range (n+1) := by
  simpa only [List.range_eq_range'] using realStarts_eq n 0 (n+1) (by omega)

end Labels
end ChainSinz
