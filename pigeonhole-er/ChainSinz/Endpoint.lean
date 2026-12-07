import ChainSinz.RankStep
import ChainSinz.PlanSize

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section
set_option maxHeartbeats 900000

structure Endpoint where
  v : Mat
  depth : Nat
  h : Book depth

def endpoint (n q : Nat) (v : Mat) {d} (h : Book d) : Endpoint :=
  if q=0 then ⟨v,d,h⟩ else
    let s := (selector n q v h).out
    endpoint n (q/2) (nextMat q s v) (h.grow (half q) s)
termination_by q
decreasing_by omega

theorem endpoint_depth (n q : Nat) (v : Mat) {d} (h : Book d) :
    (endpoint n q v h).depth = d+(Budget.heights q).length := by
  by_cases z : q=0
  · rw [endpoint,if_pos z,Budget.heights,if_pos z]; simp
  · have eq : Budget.heights q=(q/2+1)::Budget.heights (q/2) := by rw [Budget.heights,if_neg z]
    rw [endpoint,if_neg z,endpoint_depth,eq,List.length_cons]; omega
termination_by q
decreasing_by omega

theorem root_keys {n q v d} (h : Book d) : h.guards Expr.bot.inv ⊆ allKeys n q v h := by
  rw [allKeys]; split
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left

def forwardCost (n : Nat) :=
  72*sortCount (Budget.L n)+(6*Budget.L n+18)*2^Budget.L n

theorem work_le {n d} (dep : d≤Budget.L n) : workStep n d ≤ forwardCost n := by
  unfold workStep forwardCost; gcongr; decide

theorem endpoint_ranks (n q : Nat) (hn : 0<n) (v : Mat) {d} (h : Book d) (G : Requests)
    (need : allKeys n q v h ⊆ G) (w : Matrix (BankVars n G)) (same : Agrees n q G v w)
    (depth : d+(Budget.heights q).length≤Budget.L n)
    {db} (prior : Segment (seed n G) db t) (xp : (tower n q v h G need w same).exports db)
    (good : ∀ e∈h.entries Expr.bot.inv, Good n G db (v 0) (v (q+1)) e) :
    let endp := endpoint n q v h
    ∃ out, Segment db out (forwardCost n*(Budget.heights q).length) ∧
      (∀ e∈endp.h.entries Expr.bot.inv, Good n G out (endp.v 0) (endp.v 1) e) ∧
      (∀ j<n, Link out (wire n G (endp.v 0 j)) (wire n G (endp.v 1 j))) := by
  by_cases z : q=0
  · subst q; rw [endpoint,if_pos rfl,Budget.heights,if_pos rfl]
    rw [tower,dif_pos rfl] at xp
    refine ⟨db,.stay _ _,good,?_⟩
    intro j hj; rw [same 0 (by omega) j hj,same 1 (by omega) j hj]; exact xp 0 (by omega) j hj
  · let k := half q
    let s := (selector n q v h).out
    let u := nextMat q s v
    let b := h.grow k s
    rw [endpoint,if_neg z]
    rw [tower,dif_neg z] at xp
    rw [allKeys,if_neg z] at need
    have last : allKeys n (q/2) u b ⊆ G := Finset.subset_union_right.trans need
    have reserve := Finset.subset_union_left.trans need
    have pre := Finset.subset_union_left.trans reserve
    have hs : Budget.heights q = k::Budget.heights (q/2) := by rw [Budget.heights,if_neg z]; rfl
    rw [hs,List.length_cons] at depth ⊢
    obtain ⟨a,r,ga⟩ := rank_step hn v h Expr.bot.inv s rfl u (Finset.subset_union_right.trans reserve)
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans pre))
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans pre)) ((root_keys b).trans last)
      prior (by
        intro j hj i hi
        have eq (i) : wire n G (old q v i j)=pad q w i j := same _ (Nat.min_le_right ..) j hj
        rw [eq,eq]; exact xp.1 j hj i hi) good
    have keep {q' : Nat} {w' : Matrix (BankVars n G)} (st : Stages (seed n G) n q' w')
        (e : st.exports db) : st.exports a := by
      induction st with
      | last => exact fun i hi j hj => (e i hi j hj).keep r
      | layer _ _ _ _ _ _ _ ih => exact ⟨fun j hj i hi => (e.1 j hj i hi).keep r,ih e.2⟩
    obtain ⟨out,t,lo,ord⟩ := endpoint_ranks n (q/2) hn u b G last _ (fun _ _ _ _ => rfl)
      (by omega) (prior.join r) (keep _ xp.2) ga
    refine ⟨out,segment_le (r.join t) ?_,lo,ord⟩
    rw [Nat.mul_succ]; have le := work_le (n:=n) (d:=d) (by omega); omega
termination_by q
decreasing_by omega

def physicalEnd (n : Nat) := endpoint n n (initial n) (.leaf 0 (n+1))

theorem endpoint_budget (n : Nat) (hn : 0<n) : forwardCost n*Budget.L n ≤ 192*Budget.remainder n := by
  have pos : 1≤Budget.L n := by simp [Budget.L]
  have w := (padded_width n hn).2
  have sc := (sort_count_bound (Budget.L n)).trans (Nat.mul_le_mul_right _ w)
  change 2^Budget.L n≤2*n at w
  have a : 6*Budget.L n+18≤24*Budget.L n^2 := by nlinarith only [pos,Nat.one_le_pow 2 _ pos,Nat.le_self_pow (by decide : 2≠0) (Budget.L n)]
  calc _ ≤ (72*(2*n*Budget.L n^2)+(24*Budget.L n^2)*(2*n))*Budget.L n := by unfold forwardCost; gcongr
       _ = _ := by unfold Budget.remainder; ring

/-- Unconditional bounded strict derivation of both favorable endpoint ranks
for every final selector history, starting from the numbered checker seed. -/
theorem physical_endpoint_ranks (n : Nat) (hn : 0<n) :
    let G := requests n; let z := physicalEnd n
    ∃ out, Segment (seed n G) out (Stages.cost n n+192*Budget.remainder n) ∧
      (∀ e∈z.h.entries Expr.bot.inv, Good n G out (z.v 0) (z.v 1) e) ∧
      (∀ j<n, Link out (wire n G (z.v 0 j)) (wire n G (z.v 1 j))) := by
  let G := requests n
  obtain ⟨m,r,xp⟩ := (physicalTower n).forward_all _ (Segment.stay _ 0) (input_edges _)
  have len := Budget.height_count n hn; change (Budget.heights n).length=Budget.L n at len
  obtain ⟨out,s,good,ord⟩ := endpoint_ranks n n hn _ (.leaf 0 (n+1)) G (Finset.Subset.refl _) _
    (initial_agrees n _) (by omega) r xp (by
      intro e he; rcases List.mem_singleton.mp he with rfl
      constructor <;> simp only [ranked,wire_inv,wire_bot,Nat.zero_add,show n+1≠0 by omega,
        show ¬n+1≤n by omega,if_false] <;> exact link_self ..)
  exact ⟨out,segment_le (r.join s) (Nat.add_le_add_left (by simpa only [len] using endpoint_budget n hn) _),good,ord⟩
end
end ChainSinz.Bank
