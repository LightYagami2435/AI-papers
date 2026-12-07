import ChainSinz.Plan
namespace ChainSinz.Bank
open OddEven
noncomputable section

private theorem finish_size (n v) : (finishKeys n v).card ≤ 10*sortCount (Budget.L n) := by
  apply (Finset.card_union_le ..).trans
  apply (Nat.add_le_add (Finset.card_union_le ..) (sorter_size ..)).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (hop_size ..) (sorter_size ..)) _).trans
  omega

def perLevel (n : Nat) := 24*sortCount (Budget.L n)+5*2^(Budget.L n)

theorem allKeys_size (n q : Nat) (v : Mat) {d} (h : Book d)
    (depth : d+(Budget.heights q).length≤Budget.L n) :
    (allKeys n q v h).card ≤ 2*n*((Budget.heights q).sum+(Budget.heights q).length)
      +perLevel n*((Budget.heights q).length+1) := by
  have hd : 2^d ≤ 2^Budget.L n := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases z : q=0
  · subst q; rw [allKeys,if_pos rfl,Budget.heights,if_pos rfl]; simp only [List.sum_nil,List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add (Finset.card_union_le ..) (finish_size ..)).trans
    have A := h.guards_size Expr.bot.inv; have B := history_size h
    unfold perLevel; omega
  · rw [allKeys,if_neg z]
    let k := half q
    let s := (selector n q v h).out
    let w := nextMat q s v
    have hs : Budget.heights q=k::Budget.heights (q/2) := by rw [Budget.heights,if_neg z]; rfl
    rw [hs,List.length_cons] at depth
    have rest := allKeys_size n (q/2) w (h.grow k s) (by omega)
    have a := h.guards_size Expr.bot.inv
    have b := h.select_size (fun a t => ranked n (v k) (a+min t k))
    change (selector n q v h).need.card+3≤_ at b
    have c := cells_size n q s v
    have e := extra_size n q s v w
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add (Finset.card_union_le ..) rest).trans
    apply (Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le ..) e) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le ..) c) _) _).trans
    rw [hs,List.sum_cons,List.length_cons]
    change _ ≤ 2*n*(k+_+(_+1)) + perLevel n*(_+1+1)
    have small : (h.guards Expr.bot.inv).card+(selector n q v h).need.card+24*sortCount (Budget.L n) ≤ perLevel n := by unfold perLevel; omega
    dsimp only [k] at *; nlinarith only [small]
termination_by q
decreasing_by omega

/-- All gate slots, including the entire lookup and reverse guard trees.
Only the two dense select gates per cell contribute to the quadratic term. -/
theorem physical_gate_budget (n : Nat) (hn : 0<n) :
    (bank n).gates.size ≤ Budget.denseE n+116*Budget.remainder n := by
  have len := Budget.height_count n hn
  change (Budget.heights n).length=Budget.L n at len
  have b := allKeys_size n n (initial n) (.leaf 0 (n+1)) (by omega)
  change (requests n).card≤_ at b
  have pos : 1≤Budget.L n := by simp [Budget.L]
  have w := (padded_width n hn).2
  have sc := (sort_count_bound (Budget.L n)).trans (Nat.mul_le_mul_right _ w)
  change 2^(Budget.L n)≤2*n at w
  have big : 1≤(Budget.L n)^2 := Nat.one_le_pow _ _ pos
  have m : perLevel n ≤ 58*n*(Budget.L n)^2 := by
    unfold perLevel
    calc _ ≤ 24*(2*n*(Budget.L n)^2)+5*(2*n) := by gcongr
         _ ≤ 24*(2*n*(Budget.L n)^2)+5*(2*n)*(Budget.L n)^2 := by
           exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ big) _
         _ = _ := by ring
  change (build n (requests n)).gates.size ≤ _
  rw [build_size]; apply b.trans
  unfold Budget.denseE; rw [len]; apply Nat.add_le_add_left
  calc _ ≤ (58*n*(Budget.L n)^2)*(2*Budget.L n) := Nat.mul_le_mul m (by omega)
       _ = _ := by unfold Budget.remainder; ring

end
end ChainSinz.Bank
