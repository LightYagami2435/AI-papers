import ChainSinz.BookProof

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section
namespace Book
def history {n G d} (h : Book d) (g : Expr) (need : h.guards g ⊆ G) :
    History (seed n G) (wire n G g) := by
  induction h generalizing g with
  | leaf => exact .leaf _
  | fork s l r il ir =>
    exact .fork (wire n G s) (by simpa only [neg_neg] using (left_gate need).intro)
      (right_gate need).intro (il _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans need)))
      (ir _ (Finset.subset_union_right.trans need))

@[simp] theorem history_leaves {n G d} (h : Book d) (g) (need : h.guards g ⊆ G) :
    (h.history (n:=n) g need).leaves = (h.entries g).map (fun e => wire n G e.guard) := by
  induction h generalizing g with
  | leaf => rfl
  | fork s l r il ir =>
    change (l.history (g.meet s.inv) _).leaves ++ (r.history (g.meet s) _).leaves = _
    rw [il,ir,entries,List.map_append]

@[simp] theorem history_forks {n G d} (h : Book d) (g) (need : h.guards g ⊆ G) :
    (h.history (n:=n) g need).forks+1 = 2^d := by
  induction h generalizing g with
  | leaf => rfl
  | fork s l r il ir =>
    change (l.history (g.meet s.inv) _).forks + (r.history (g.meet s) _).forks + 1 + 1 = _
    rw [pow_succ]
    have a := il _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans need))
    have b := ir _ (Finset.subset_union_right.trans need); omega
end Book

def fullPrefix (a : Expr) : List Book.Entry → Expr
  | [] => a
  | e::es => fullPrefix (a.join e.guard) es

theorem prefix_links {n G} (es : List Book.Entry) (a : Expr) (need : scanKeys a es ⊆ G)
    {db} (prior : Segment (seed n G) db k) : ∃ out, Segment db out (2*es.length) ∧
    Link out (wire n G a) (wire n G (fullPrefix a es)) ∧
    ∀ e∈es, Link out (wire n G e.guard) (wire n G (fullPrefix a es)) := by
  induction es generalizing a db k with
  | nil => exact ⟨db,.stay _ _,link_self ..,by simp⟩
  | cons e es ih =>
    have ga := wire_join (n:=n) (G:=G) (a:=a) (b:=e.guard) (need (by simp [scanKeys,joinKey]))
    obtain ⟨b,r,root,tail⟩ := ih (a.join e.guard) ((Finset.subset_insert ..).trans need) prior
    obtain ⟨c,t,top⟩ := link_step b (ga.left.keep (prior.join r)) root
    obtain ⟨out,u,fr⟩ := link_step c (ga.right.keep ((prior.join r).join t)) (root.keep t)
    refine ⟨out,segment_le ((r.join t).join u) (by simp [Nat.mul_succ]),top.keep u,?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl|lt; exact fr; exact (tail _ lt).keep (t.join u)

theorem book_covered {n G d} (h : Book d) (need : h.guards Expr.bot.inv ⊆ G)
    (scan : scanKeys .bot (h.entries Expr.bot.inv) ⊆ G) {db} (prior : Segment (seed n G) db k) :
    ∃ out, Segment db out (5*2^d) ∧ Available out [wire n G (fullPrefix .bot (h.entries Expr.bot.inv))] := by
  obtain ⟨m,r,_,each⟩ := prefix_links _ _ scan prior
  let H := h.history (n:=n) _ need
  obtain ⟨out,s,root⟩ := H.fold (wire n G (fullPrefix .bot (h.entries Expr.bot.inv))) 0 m (prior.join r) (by
    intro a ha later t step
    rw [show H.leaves=_ from Book.history_leaves h _ need] at ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact ⟨later,.stay _ _,(each _ he).keep step⟩)
  have cf := h.history_forks (n:=n) _ need
  refine ⟨out,segment_le (r.join s) ?_,?_⟩
  · rw [Book.entries_size]; change H.forks+1=_ at cf; simp only [Nat.zero_mul,Nat.zero_add]; omega
  · simpa only [Link,wire_inv,wire_bot,Specialization.neg_neg,Available,List.toFinset_cons,Finset.insert_idem] using root

end
end ChainSinz.Bank
