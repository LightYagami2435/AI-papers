import ChainSinz.Uniform

namespace ChainSinz.Budget
private theorem fourth_le_pow (j : Nat) : (16+j)^4 ≤ 2^(16+j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 16+(j+1)=(16+j)+1 by omega,pow_succ (2:Nat)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf; omega

/-- The remainder is little-o of n² in integer arithmetic. The threshold is
explicit and may be large because the proof compares powers directly. -/
theorem remainder_eventually (a : Nat) : ∃ N>0, ∀ n≥N, a*remainder n ≤ n^2 := by
  let k := max 16 (8*a)
  refine ⟨2^k,Nat.two_pow_pos _,?_⟩
  intro n large
  have hn : 0<n := (Nat.two_pow_pos _).trans_le large
  have le : k≤n.log2 := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr large
  let m := n.log2
  have key : 16≤m := (Nat.le_max_left ..).trans le
  have a8 : 8*a≤m := (Nat.le_max_right ..).trans le
  have power := fourth_le_pow (m-16)
  rw [show 16+(m-16)=m by omega] at power
  have bound : a*(m+1)^3 ≤ n := by
    calc _ ≤ a*(2*m)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
         _ = (8*a)*m^3 := by ring
         _ ≤ m*m^3 := Nat.mul_le_mul_right _ a8
         _ = m^4 := by ring
         _ ≤ 2^m := power
         _ ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
  calc a*remainder n = n*(a*(m+1)^3) := by unfold remainder L; dsimp [m]; ring
       _ ≤ n*n := Nat.mul_le_mul_left n bound
       _ = n^2 := by ring
end ChainSinz.Budget

namespace ChainSinz

/-- For every positive integer k, all sufficiently large instances in the same
certificate family have R/n² ≤ 23+1/k, E/n² ≤ 2+1/k and T/n² ≤ 33+1/k. -/
theorem coefficient23_eventually :
    ∃ gen : Nat → Certificate, (∀ n, 0<n → (gen n).check n=true) ∧ ∀ k : Nat, 0<k →
      ∃ N>0, ∀ n≥N, k*(gen n).steps.length ≤ (23*k+1)*n^2 ∧
        k*(gen n).gates.size ≤ (2*k+1)*n^2 ∧ k*totalLines n (gen n) ≤ (33*k+1)*n^2 := by
  obtain ⟨gen,spec⟩ := coefficient23_explicit
  refine ⟨gen,fun n hn => (spec n hn).1,fun k _ => ?_⟩
  obtain ⟨N,pos,bnd⟩ := Budget.remainder_eventually (k*1683)
  refine ⟨N,pos,fun n hn => ?_⟩
  obtain ⟨_,r,e,t⟩ := spec n (pos.trans_le hn)
  have atN := bnd n hn
  have scale {v b c : Nat} (h : v≤b*n^2+c*Budget.remainder n) (cap : c≤1683) :
      k*v ≤ (b*k+1)*n^2 := by
    calc _ ≤ k*(b*n^2+1683*Budget.remainder n) := Nat.mul_le_mul_left _ (h.trans
             (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _))
         _ = (b*k)*n^2+(k*1683)*Budget.remainder n := by ring
         _ ≤ (b*k)*n^2+n^2 := Nat.add_le_add_left atN _
         _ = _ := by ring
  exact ⟨scale r (by decide),scale e (by decide),scale t le_rfl⟩

end ChainSinz
