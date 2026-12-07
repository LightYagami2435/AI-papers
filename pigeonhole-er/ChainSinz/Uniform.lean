import ChainSinz.RankScan
import ChainSinz.CloseForest
import ChainSinz.Size

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven Book
noncomputable section

theorem scan_budget (n : Nat) (hn : 0<n) :
    scanCost n (Budget.L n) ≤ 1092*Budget.remainder n := by
  let L := Budget.L n
  have pos : 1≤L := by simp [L,Budget.L]
  have w := (padded_width n hn).2
  have sc := (sort_count_bound L).trans (Nat.mul_le_mul_right _ w)
  change 2^L≤2*n at w
  have a : 2*L+14≤16*L^3 := by nlinarith only [Nat.le_self_pow (by decide : 3≠0) L,pos]
  have pow : L^2≤L^3 := Nat.pow_le_pow_right pos (by decide)
  unfold scanCost
  calc _ ≤ 1024*Budget.remainder n+18*(2*n*L^3)+(16*L^3)*(2*n) := by gcongr; exact sc.trans (Nat.mul_le_mul_left _ pow)
       _ = _ := by unfold Budget.remainder; dsimp [L]; ring

theorem guard_budget (n : Nat) (hn : 0<n) :
    (Budget.L n+1)*(Budget.heights n).sum+(4*2^Budget.L n)*Budget.L n ≤ 12*Budget.remainder n := by
  let L := Budget.L n
  have pos : 1≤L := by simp [L,Budget.L]
  have small : L≤n := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr Nat.lt_two_pow_self
  have H := Budget.height_sum n
  have l : (Budget.heights n).length=L := Budget.height_count n hn
  rw [l] at H
  have w := (padded_width n hn).2
  change 2^L≤2*n at w
  have c := Nat.le_self_pow (by decide : 3≠0) L
  calc _ ≤ (2*L)*(2*n)+(4*(2*n))*L := by gcongr <;> omega
       _ = 12*n*L := by ring
       _ ≤ _ := by unfold Budget.remainder; dsimp only [L] at *; nlinarith only [Nat.mul_le_mul_left (12*n) c]

/-- The rank interface is inhabited for the specific legal bank at every positive size. -/
def uniformRank (n : Nat) (hn : 0<n) :
    RankInterface ((bank n).table n) (n:=n) (1296*Budget.remainder n) where
  tower := physicalTower n
  complete := by
    intro mid forward xp
    let G := requests n
    let p := physicalEnd n
    have len : (Budget.heights n).length=Budget.L n := Budget.height_count n hn
    have dep : p.depth=Budget.L n := by change (endpoint n n (initial n) (.leaf 0 (n+1))).depth=_; rw [endpoint_depth,len,Nat.zero_add]
    have same := initial_agrees n G
    have sub : allKeys n n (initial n) (.leaf 0 (n+1)) ⊆ G := Finset.Subset.refl _
    obtain ⟨a,r,good,ord⟩ := endpoint_ranks n n hn (initial n) (.leaf 0 (n+1)) G sub _ same
      (by omega) forward xp (by
        intro e he; rcases List.mem_singleton.mp he with rfl
        constructor <;> simp only [ranked,wire_inv,wire_bot,Nat.zero_add,
          show n+1≠0 by omega,show ¬n+1≤n by omega,if_false] <;> exact link_self ..)
    obtain ⟨hg,hs,hf⟩ := end_keys n n (initial n) (.leaf 0 (n+1)) G sub
    change p.h.guards Expr.bot.inv ⊆ G at hg
    change historyKeys p.h ⊆ G at hs
    obtain ⟨uni,part,small⟩ := physical_geometry n
    obtain ⟨pre,s,flat,dead,side⟩ := terminal_flat hn p.v p.h hg (Finset.subset_union_right.trans hs) hf
      part small (forward.join r) ord good
    let rank := r.join s
    let path := forward.join rank
    let f := fun ω => wire n G (p.h.pick Expr.bot.inv ω).guard
    let C := 4*2^p.depth
    obtain ⟨u,b,tree,flatten,rows,forks,pad⟩ := forest_close n n (initial n) (.leaf 0 (n+1)) G sub _ same path
      (Stages_keep _ xp rank) f (Budget.L n) C (Budget.heights n).sum initialShape (firstTrees hn path)
      (final_rejector p.h hg path) (by omega) (by intro ω; exact le_rfl)
      (by simp [initialShape,tally]) (by simp [initialShape,tally]) (by simp [initialShape,tally,len])
      (p.h.follows _ uni side) (by
        intro ω; by_cases live : 0<(p.h.pick Expr.bot.inv ω).live
        · exact Or.inr live
        · exact Or.inl (dead _ (p.h.pick_mem ..) (by omega))) flat
    refine ⟨pre,u,b,_,tree,rank,flatten,rows,forks,?_⟩
    have rc := endpoint_budget n hn; have sc := scan_budget n hn; have gc := guard_budget n hn
    dsimp only [C] at pad; rw [dep] at pad
    change forwardCost n*(Budget.heights n).length+scanCost n p.depth+tree.overhead ≤ _
    rw [len,dep]; omega

end
end ChainSinz.Bank

namespace ChainSinz
/-- For the unsplit 3–4-CNF, strict width-three ER refutations have quadratic
leading coefficients 23 for resolutions and 2 for binary extension gates. -/
theorem coefficient23 : Coefficient23 :=
  coefficient23_of_rank_interface Bank.bank 1296 116
    (fun n hn => Bank.legal n hn _) Bank.uniformRank Bank.physical_gate_budget

/-- Explicit constants with the ordered input and every extension axiom charged. -/
theorem coefficient23_explicit :
    ∃ gen : Nat → Certificate, ∀ n, 0<n → (gen n).check n = true ∧
      (gen n).steps.length ≤ 23*n^2+1323*Budget.remainder n ∧
      (gen n).gates.size ≤ 2*n^2+120*Budget.remainder n ∧
      totalLines n (gen n) ≤ 33*n^2+1683*Budget.remainder n := by
  classical
  have ex (n : Nat) (hn : 0<n) : ∃ c : Certificate, c.check n=true ∧
      c.steps.length≤23*n^2+1323*Budget.remainder n ∧ c.gates.size≤2*n^2+120*Budget.remainder n := by
    obtain ⟨ss,ok,bs⟩ := assemble (Bank.uniformRank n hn)
    obtain ⟨c,h,g,e⟩ := serialize _ n (Bank.legal n hn _) ss ok
    have R := Budget.denseR_le n hn
    have E := Budget.denseE_le n hn
    have B := Bank.physical_gate_budget n hn
    refine ⟨c,h,?_,?_⟩
    · rw [e]; apply bs.trans; omega
    · change c.gates=(Bank.bank n).gates at g; rw [g]; omega
  let gen := fun n => if hn : 0<n then (ex n hn).choose else Bank.bank n
  refine ⟨gen,fun n hn => ?_⟩
  obtain ⟨ok,r,e⟩ := (ex n hn).choose_spec
  simp only [gen,dif_pos hn]
  refine ⟨ok,r,e,?_⟩
  unfold totalLines; rw [inputs_length n hn]; omega

end ChainSinz
