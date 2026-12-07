import ChainSinz.Forest
import ChainSinz.Partition
namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven Book
noncomputable section
set_option maxHeartbeats 900000

theorem Stages_keep {V : Type} [DecidableEq V] {src db out : Array (Clause V)} {n q w}
    (st : Stages src n q w) (xp : st.exports db) (run : Segment db out k) : st.exports out := by
  induction st with
  | last => exact fun i hi j hj => (xp i hi j hj).keep run
  | layer _ _ _ _ _ _ _ ih => exact ⟨fun j hj i hi => (xp.1 j hj i hi).keep run,ih xp.2⟩

theorem end_keys (n q : Nat) (v : Mat) {d} (h : Book d) (G : Requests) (need : allKeys n q v h ⊆ G) :
    let z := endpoint n q v h
    z.h.guards Expr.bot.inv ⊆ G ∧ historyKeys z.h ⊆ G ∧ finishKeys n z.v ⊆ G := by
  by_cases zero : q=0
  · rw [endpoint,if_pos zero]; rw [allKeys,if_pos zero] at need
    exact ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans need),
      Finset.subset_union_right.trans (Finset.subset_union_left.trans need),Finset.subset_union_right.trans need⟩
  · rw [endpoint,if_neg zero]; rw [allKeys,if_neg zero] at need
    exact end_keys n (q/2) _ _ G (Finset.subset_union_right.trans need)
termination_by q
decreasing_by omega

theorem forest_close (n q : Nat) (v : Mat) {d} (h : Book d) (G : Requests) (need : allKeys n q v h ⊆ G)
    (w : Matrix (BankVars n G)) (same : Agrees n q G v w) {db} (prior : Segment (seed n G) db t)
    (xp : (tower n q v h G need w same).exports db)
    (f : World → Bit (BankVars n G)) (L C lim : Nat) (p : Shape)
    (trees : Trees db L C f q w h p) (reject : Rejector db C f)
    (depth : d+(Budget.heights q).length≤L) (bound : ∀ ω, (h.pick Expr.bot.inv ω).live≤q+1)
    (rows : tally (q+1) p.rows ≤ n+1) (forks : tally (q+1) p.forks+(Budget.heights q).sum ≤ lim)
    (pads : tally (q+1) p.pads+(Budget.heights q).length ≤ L)
    (follow : Follows db f (endpoint n q v h).h.choices)
    (alive : ∀ ω, Available db [neg (f ω)] ∨ 0<((endpoint n q v h).h.pick Expr.bot.inv ω).live)
    (flat : ∀ j<n, Flat db (neg ff) (wire n G ((endpoint n q v h).v 0 j)) (wire n G ((endpoint n q v h).v 1 j))) :
    ∃ u b, ∃ tree : ReturnTree db n [] (neg ff) u b,
      (∀ j<n, Flat db (neg ff) (u j) (b j)) ∧ tree.realLeaves≤n+1 ∧ tree.forks≤lim ∧ tree.overhead≤(L+1)*lim+C*L := by
  by_cases zero : q=0
  · subst q
    have ez : endpoint n 0 v h=⟨v,d,h⟩ := by rw [endpoint,if_pos rfl]
    rw [ez] at follow alive flat
    have eq : Budget.heights 0=[] := by rw [Budget.heights,if_pos rfl]
    simp only [eq,List.length_nil,List.sum_nil,Nat.add_zero] at depth forks pads
    have ss := (end_keys n 0 v h G need).2.1
    rw [endpoint,if_pos rfl] at ss
    obtain ⟨tree,rs,fs,ps⟩ := trees.make 0 (by omega) Expr.bot.inv [] (by simpa using depth)
      (Finset.subset_union_left.trans ss) follow (fun ω => (alive ω).imp_right Or.inr)
    simp only [tally,Nat.zero_add,Finset.sum_range_one] at rows forks pads
    refine ⟨w 0,w 1,tree,?_,rs.trans rows,fs.trans forks,ps.trans (Nat.add_le_add (Nat.mul_le_mul_left _ forks) (Nat.mul_le_mul_left _ pads))⟩
    intro j hj; rw [← same 0 (by omega) j hj,← same 1 (by omega) j hj]; exact flat j hj
  · let k := half q; let s := (selector n q v h).out; let u := nextMat q s v
    let b := h.grow k s
    rw [tower,dif_neg zero] at xp
    rw [endpoint,if_neg zero] at follow alive flat
    rw [allKeys,if_neg zero] at need
    have eq : Budget.heights q=k::Budget.heights (q/2) := by rw [Budget.heights,if_neg zero]; rfl
    rw [eq,List.length_cons] at depth pads; rw [eq,List.sum_cons] at forks
    have padCount : 2*half q-(q+1)≤1 := by unfold half; omega
    exact forest_close n (q/2) u b G (Finset.subset_union_right.trans need) _ (fun _ _ _ _ => rfl)
      prior xp.2 f L C lim (p.next q) (trees_next trees reject s _ bound xp.1 prior) reject (by omega)
      (fun ω => by rw [show b=h.grow k s from rfl,Book.pick_grow_live]; have := bound ω
                   split <;> dsimp [k,half] <;> omega)
      (by change tally (half q) (advance q 0 0 p.rows)≤_; rw [tally_next]; simpa using rows)
      (by change tally (half q) (advance q 0 1 p.forks)+_≤_; rw [tally_next]; dsimp [k] at *; omega)
      (by change tally (half q) (advance q 1 0 p.pads)+_≤_; rw [tally_next]; omega)
      follow alive flat
termination_by q
decreasing_by omega

end
end ChainSinz.Bank
