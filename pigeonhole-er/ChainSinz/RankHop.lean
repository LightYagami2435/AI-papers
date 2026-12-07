import ChainSinz.Plan
namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven Macros
noncomputable section
set_option maxHeartbeats 1100000
attribute [local irreducible] sortedNet sorter

theorem guarded_self {V : Type} [DecidableEq V] (db : Array (Clause V)) (g a : Bit V) :
    Guarded db g a a := by left; exact ⟨a,by simp,by simp⟩

theorem true_guard {V : Type} [DecidableEq V] (db : Array (Clause V)) (a b : Bit V) :
    Guarded db (neg ff) a b ↔ Link db a b := by simp [Guarded,Link,Available,Specialization.neg_neg]

/-- One guarded transfer for every threshold, including both constant ranks. -/
theorem ranked_hop {n : Nat} (hn : 0<n) {G : Requests} {a b : Vec} {g : Expr}
    (need : hop n g a b ⊆ G) {db} (prior : Segment (seed n G) db k)
    (ins : ∀ j<n, Guarded db (wire n G g) (wire n G (a j)) (wire n G (b j))) :
    ∃ out, Segment db out (18*sortCount (Budget.L n)) ∧ ∀ i,
      Guarded out (wire n G g) (wire n G (ranked n a i)) (wire n G (ranked n b i)) := by
  let P := sortedNet (Budget.L n) (trim n a) (trim n b)
  obtain ⟨out,run,done⟩ := P.plan.guarded need prior (by
    intro x hx; obtain ⟨j,hj,rfl⟩ := in_ports.mp hx
    by_cases h : j<n
    · simpa only [Diagram.lane,trim,if_pos h] using ins j h
    · simpa only [Diagram.lane,trim,if_neg h] using guarded_self db (wire n G g) (wire n G .bot))
  refine ⟨out,segment_le run (Nat.mul_le_mul_left 18 P.cost),?_⟩
  intro i; by_cases z : i=0
  · simp only [ranked,if_pos z]; exact guarded_self ..
  by_cases h : i≤n
  · simp only [ranked,if_neg z,if_pos h]
    have width' := (padded_width n hn).1
    let x := (sorter (Budget.L n) (trim n a)).out
    let y := (sorter (Budget.L n) (trim n b)).out
    exact done (x (i-1),y (i-1)) ((in_ports (k:=width (Budget.L n)) (a:=x) (b:=y)).mpr ⟨i-1,by omega,rfl⟩)
  · simp only [ranked,if_neg z,if_neg h]; exact guarded_self ..

structure Transfers (n : Nat) (G : Requests) (db : Array (Clause (BankVars n G))) (q : Nat) (s : Expr) (v w : Mat) : Prop where
  low : ∀ i, Link db (wire n G (ranked n (v 0) i)) (wire n G (ranked n (w 0) i))
  high : ∀ i, Link db (wire n G (ranked n (w (half q)) i)) (wire n G (ranked n (v (q+1)) i))
  up : ∀ i, Guarded db (wire n G s) (wire n G (ranked n (v (half q)) i)) (wire n G (ranked n (w 0) i))
  down : ∀ i, Guarded db (neg (wire n G s)) (wire n G (ranked n (w (half q)) i)) (wire n G (ranked n (v (half q)) i))

theorem transfers {n q G s v w} (hn : 0<n) (need : extra n q s v w ⊆ G) {db} (prior : Segment (seed n G) db t)
    (p : ∀ j<n, ∀ i≤half q, Projections db (wire n G s) (wire n G (old q v i j))
      (wire n G (old q v (half q+i) j)) (wire n G (w i j))) :
    ∃ out, Segment db out (72*sortCount (Budget.L n)) ∧ Transfers n G out q s v w := by
  have h : half q≤q+1 := by unfold half; omega
  have hh : q+1≤half q+half q := by unfold half; omega
  have top (j) (hj : j<n) := p j hj 0 (Nat.zero_le _)
  have bot (j) (hj : j<n) := p j hj (half q) le_rfl
  simp only [old,Nat.zero_min,Nat.add_zero,Nat.min_eq_left h,Nat.min_eq_right hh] at top bot
  have sub := Finset.subset_union_left.trans need
  have sub' := Finset.subset_union_left.trans sub
  obtain ⟨a,r,lo⟩ := ranked_hop hn (Finset.subset_union_left.trans sub') prior (fun j hj =>
    (true_guard ..).mpr (top j hj).fromLow)
  obtain ⟨b,t,hi⟩ := ranked_hop hn (Finset.subset_union_right.trans sub') (prior.join r) (fun j hj =>
    (true_guard ..).mpr ((bot j hj).toHigh.keep r))
  let rt := r.join t
  obtain ⟨c,f,up⟩ := ranked_hop hn (Finset.subset_union_right.trans sub) (prior.join rt) (fun j hj =>
    (top j hj).fromHigh.keep rt)
  let rtf := rt.join f
  obtain ⟨out,z,down⟩ := ranked_hop hn (Finset.subset_union_right.trans need) (prior.join rtf) (by
    intro j hj; simpa only [wire_inv,Guarded,Available,Specialization.neg_neg,List.toFinset_cons,List.toFinset_nil,
      Finset.insert_comm] using (bot j hj).toLow.keep rtf)
  refine ⟨out,segment_le (rtf.join z) (by omega),fun i => ((true_guard ..).mp (lo i)).keep ((t.join f).join z),
    fun i => ((true_guard ..).mp (hi i)).keep (f.join z),fun i => Available.keep (up i) z,?_⟩
  intro i; simpa only [wire_inv] using down i

attribute [local irreducible] Available

private def splitMacro : Template := ⟨[[-3,1],[-3,-2],[-4,1],[-4,2],[-1,5],[-1,-6],[-1,-7,2],[-1,-2,7],
  [-5,8],[-11,6],[-2,-7,10],[2,-9,7]],[(4,0,-1),(5,2,-1),(6,0,-1),(7,2,-1),(10,3,-2),(11,1,2),
  (12,8,5),(13,9,-6),(14,1,2),(15,3,-2),(20,17,-7),(21,16,7)],[[-3,8],[-3,-9],[-4,10],[-4,-11]]⟩
private theorem splitMacro_ok : splitMacro.valid=true := by decide +kernel

theorem split_ranks {V : Type} [DecidableEq V] {db : Array (Clause V)} {g s l r a b m u v x y : Bit V}
    (lg : AndGate db g (neg s) l) (rg : AndGate db g s r) (ga : Link db g a) (gb : Link db g (neg b))
    (choice : EquivUnder db g m s) (au : Link db a u) (yb : Link db y b)
    (mx : Guarded db s m x) (vm : Guarded db (neg s) v m) :
    ∃ out, Segment db out 12 ∧ Link out l u ∧ Link out l (neg v) ∧ Link out r x ∧ Link out r (neg y) := by
  obtain ⟨out,run,last⟩ := usePorts splitMacro_ok [g,s,l,r,a,b,m,u,v,x,y] db (by
    intro z hz; simp only [splitMacro,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [substPorts,lit]
    · exact lg.left
    · exact lg.right
    · exact rg.left
    · exact rg.right
    · exact ga
    · exact gb
    · exact choice.1
    · exact choice.2
    · exact au
    · exact yb
    · exact mx
    · simpa only [Guarded,Specialization.neg_neg] using vm)
  refine ⟨out,run,?_,?_,?_,?_⟩
  · simpa [Link,substPorts,lit] using last [-3,8] (by decide)
  · simpa [Link,substPorts,lit] using last [-3,-9] (by decide)
  · simpa [Link,substPorts,lit] using last [-4,10] (by decide)
  · simpa [Link,substPorts,lit] using last [-4,-11] (by decide)
end
end ChainSinz.Bank
