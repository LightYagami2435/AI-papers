import ChainSinz.Plan
import ChainSinz.History

namespace ChainSinz.Bank.Book
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section
set_option maxHeartbeats 1600000
variable {n : Nat} {G : Requests}
private abbrev DB (n : Nat) (G : Requests) := Array (Clause (BankVars n G))

theorem left_gate {s g : Expr} {d} {l r : Book d} (need : (fork s l r).guards g ⊆ G) :
    AndGate (seed n G) (wire n G g) (neg (wire n G s)) (wire n G (g.meet s.inv)) := by
  rw [← wire_inv]; apply wire_meet; apply need; simp [guards]
theorem right_gate {s g : Expr} {d} {l r : Book d} (need : (fork s l r).guards g ⊆ G) :
    AndGate (seed n G) (wire n G g) (wire n G s) (wire n G (g.meet s)) := by
  apply wire_meet; apply need; simp [guards]

def Sides (n : Nat) (G : Requests) (db : DB n G) (g : Expr) : {d : Nat} → Book d → Prop
  | _, .leaf .. => True
  | _, .fork s l r =>
    (∀ e∈l.entries (g.meet s.inv), Link db (wire n G e.guard) (neg (wire n G s))) ∧
    (∀ e∈r.entries (g.meet s), Link db (wire n G e.guard) (wire n G s)) ∧
    l.Sides n G db (g.meet s.inv) ∧ r.Sides n G db (g.meet s)

theorem Sides.keep {db out : DB n G} {g : Expr} {d} {h : Book d}
    (ok : h.Sides n G db g) (run : Segment db out k) : h.Sides n G out g := by
  induction h generalizing g with
  | leaf => trivial
  | fork s l r il ir => exact ⟨fun e he => (ok.1 e he).keep run,fun e he => (ok.2.1 e he).keep run,
      il ok.2.2.1,ir ok.2.2.2⟩

theorem descend {d} (h : Book d) (g : Expr) (need : h.guards g ⊆ G)
    {db : DB n G} (prior : Segment (seed n G) db k) (target : Bit (BankVars n G))
    (root : Link db (wire n G g) target) :
    ∃ out, Segment db out (2*(2^d-1)) ∧ ∀ e∈h.entries g, Link out (wire n G e.guard) target := by
  induction h generalizing g db k with
  | leaf => exact ⟨db,.stay _ _,by intro e he; rcases List.mem_singleton.mp he with rfl; exact root⟩
  | @fork d s l r il ir =>
    obtain ⟨a,p,lo⟩ := link_step db ((left_gate need).left.keep prior) root
    obtain ⟨b,q,hi⟩ := link_step a ((right_gate need).left.keep (prior.join p)) (root.keep p)
    obtain ⟨c,t,lc⟩ := il _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans need))
      ((prior.join p).join q) (lo.keep q)
    obtain ⟨out,u,rc⟩ := ir _ (Finset.subset_union_right.trans need) (((prior.join p).join q).join t) (hi.keep t)
    refine ⟨out,segment_le (((p.join q).join t).join u) (by rw [pow_succ]; have := Nat.two_pow_pos d; omega),?_⟩
    intro e he; rcases List.mem_append.mp he with le|re; exact (lc e le).keep u; exact rc e re

theorem proveSides {d} (h : Book d) (g : Expr) (need : h.guards g ⊆ G)
    {db : DB n G} (prior : Segment (seed n G) db k) :
    ∃ out, Segment db out (2*d*2^d) ∧ h.Sides n G out g := by
  induction h generalizing g db k with
  | leaf => exact ⟨db,.stay _ _,trivial⟩
  | @fork d s l r il ir =>
    have nl := Finset.subset_union_right.trans (Finset.subset_union_left.trans need)
    have nr := Finset.subset_union_right.trans need
    obtain ⟨a,p,lo⟩ := l.descend _ nl prior _ ((left_gate need).right.keep prior)
    obtain ⟨b,q,hi⟩ := r.descend _ nr (prior.join p) _ ((right_gate need).right.keep (prior.join p))
    obtain ⟨c,t,lc⟩ := il _ nl ((prior.join p).join q)
    obtain ⟨out,u,rc⟩ := ir _ nr (((prior.join p).join q).join t)
    refine ⟨out,segment_le (((p.join q).join t).join u) ?_,fun e he => (lo e he).keep ((q.join t).join u),
      fun e he => (hi e he).keep (t.join u),lc.keep u,rc⟩
    rw [pow_succ]; have bnd := Nat.sub_le (2^d) 1; nlinarith only [bnd]

def pairs (n : Nat) (G : Requests) (f : Nat → Nat → Expr) (es : List Entry) : List (ChainSinz.Entry (BankVars n G)) :=
  es.map fun e => (wire n G e.guard,wire n G (f e.start e.live))

theorem lookup {d} (h : Book d) (f : Nat → Nat → Expr) (g : Expr) (need : (h.select f).need ⊆ G)
    {db : DB n G} (prior : Segment (seed n G) db k) (side : h.Sides n G db g) :
    Lookup db d (wire n G (h.select f).out) (pairs n G f (h.entries g)) := by
  induction h generalizing g with
  | leaf => exact .leaf .. 
  | fork s l r il ir =>
    let x := s.inv.meet (l.select f).out; let y := s.meet (r.select f).out
    have a := wire_meet (n:=n) (G:=G) (a:=s.inv) (b:=(l.select f).out) (need (by simp [select]))
    have b := wire_meet (n:=n) (G:=G) (a:=s) (b:=(r.select f).out) (need (by simp [select]))
    have c := wire_join (n:=n) (G:=G) (a:=x) (b:=y) (need (by simp [select,x,y,joinKey]))
    rw [wire_inv] at a
    rw [entries]; simp only [pairs,List.map_append]
    apply Lookup.fork (wire n G s) (wire n G x) (wire n G y)
      ⟨a.left.keep prior,a.right.keep prior,a.intro.keep prior⟩
      ⟨b.left.keep prior,b.right.keep prior,b.intro.keep prior⟩
      ⟨c.left.keep prior,c.right.keep prior,c.elim.keep prior⟩
    · intro e he; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he; exact side.1 _ hu
    · intro e he; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he; exact side.2.1 _ hu
    · exact il _ (Finset.subset_union_left.trans (Finset.subset_union_left.trans need)) side.2.2.1
    · exact ir _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans need)) side.2.2.2

theorem select_correct {d} (h : Book d) (g : Expr) (f : Nat → Nat → Expr)
    (guards : h.guards g ⊆ G) (need : (h.select f).need ⊆ G) {db : DB n G} (prior : Segment (seed n G) db k) :
    ∃ out, Segment db out ((6*d+6)*2^d) ∧ ∀ e∈h.entries g,
      EquivUnder out (wire n G e.guard) (wire n G (f e.start e.live)) (wire n G (h.select f).out) := by
  obtain ⟨m,r,sides⟩ := h.proveSides g guards prior
  obtain ⟨out,s,goals⟩ := (h.lookup f g need (prior.join r) sides).compile (Segment.stay _ 0)
  refine ⟨out,segment_le (r.join s) ?_,fun e he => goals _ (List.mem_map.mpr ⟨e,he,rfl⟩)⟩
  have b := Nat.sub_le ((4*d+6)*2^d) 6; nlinarith only [b]

end
end ChainSinz.Bank.Book
