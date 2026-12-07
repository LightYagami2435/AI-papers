import ChainSinz.Serialize

namespace ChainSinz

/-- Size of the original variable namespace before extension gates. -/
theorem base_count (n : Nat) (hn : 0<n) : base n = 3*n^2+n-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply Nat.eq_sub_of_add_eq; simp only [base,Nat.succ_eq_add_one,Nat.add_sub_cancel]; ring

def totalLines (n : Nat) (c : Certificate) := (inputs n).length+3*c.gates.size+c.steps.length

/-- The input and all three axioms per fresh extension are charged. -/
theorem total_of_coefficient23 (h : Coefficient23) :
    ∃ (gen : Nat → Certificate) (C : Nat), ∀ n, 0<n →
      (gen n).check n = true ∧ totalLines n (gen n) ≤ 33*n^2+C*Budget.remainder n := by
  obtain ⟨gen,r,e,proof⟩ := h
  refine ⟨gen,3*e+r,fun n hn => ?_⟩
  obtain ⟨ok,rs,es⟩ := proof n hn
  refine ⟨ok,?_⟩
  unfold totalLines; rw [inputs_length n hn]
  calc
    _ ≤ 4*n^2+3*(2*n^2+e*Budget.remainder n)+(23*n^2+r*Budget.remainder n) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ es) _) rs
    _ = _ := by ring

end ChainSinz
