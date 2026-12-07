import ChainSinz.RankHop
import ChainSinz.BookProof

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section
namespace Book
def Entry.left (e : Entry) (k : Nat) (s : Expr) : Entry := ⟨e.guard.meet s.inv,e.start,min e.live k⟩
def Entry.right (e : Entry) (k : Nat) (s : Expr) : Entry := ⟨e.guard.meet s,e.start+min e.live k,e.live-k⟩
def children (k : Nat) (s : Expr) (e : Entry) := [e.left k s,e.right k s]

theorem grow_entries {d} (h : Book d) (k s g) :
    (h.grow k s).entries g=(h.entries g).flatMap (children k s) := by
  induction h generalizing g with
  | leaf => rfl
  | fork b l r il ir => simp only [grow,entries,List.flatMap_append,il,ir]

theorem child_gates {n G d} (h : Book d) (k s g) (need : (h.grow k s).guards g⊆G)
    (e : Entry) (he : e∈h.entries g) :
    AndGate (seed n G) (wire n G e.guard) (neg (wire n G s)) (wire n G (e.left k s).guard) ∧
    AndGate (seed n G) (wire n G e.guard) (wire n G s) (wire n G (e.right k s).guard) := by
  induction h generalizing g with
  | leaf a t =>
    rcases List.mem_singleton.mp he with rfl; exact ⟨left_gate need,right_gate need⟩
  | fork b l r il ir =>
    rcases List.mem_append.mp he with le|re
    · exact il _ (Finset.subset_union_right.trans (Finset.subset_union_left.trans need)) le
    · exact ir _ (Finset.subset_union_right.trans need) re

end Book

def Good (n : Nat) (G : Requests) (db : Array (Clause (BankVars n G))) (u v : Vec) (e : Book.Entry) :=
  Link db (wire n G e.guard) (wire n G (ranked n u e.start)) ∧
    Link db (wire n G e.guard) (neg (wire n G (ranked n v (e.start+e.live))))

theorem Good.keep {n G db out u v e} (p : Good n G db u v e) (run : Segment db out k) :
    Good n G out u v e := ⟨p.1.keep run,p.2.keep run⟩

theorem list_gather {V α : Type} [DecidableEq V] (db : Array (Clause V)) (es : List α)
    (c : Nat) (P : α → Array (Clause V) → Prop) (keep : ∀ e {a b k}, Segment a b k → P e a → P e b)
    (one : ∀ e∈es, ∀ mid k, Segment db mid k → ∃ out, Segment mid out c ∧ P e out) :
    ∃ out, Segment db out (c*es.length) ∧ ∀ e∈es, P e out := by
  induction es generalizing db with
  | nil => exact ⟨db,.stay _ _,by simp⟩
  | cons e es ih =>
    obtain ⟨m,r,head⟩ := one e (by simp) db 0 (.stay _ _)
    obtain ⟨out,s,tail⟩ := ih m (fun x hx later _ t => one x (by simp [hx]) later _ (r.join t))
    refine ⟨out,segment_le (r.join s) (by simp [Nat.mul_succ]; omega),?_⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl|lt; exact keep _ s head; exact tail x lt

def workStep (n d : Nat) := 72*sortCount (Budget.L n)+(6*d+18)*2^d

theorem rank_step {n q G} (hn : 0<n) (v : Mat) {d} (h : Book d) (g : Expr)
    (s : Expr) (sel : s=(selector n q v h).out) (w : Mat)
    (sorts : extra n q s v w ⊆ G) (hist : h.guards g ⊆ G) (look : (selector n q v h).need ⊆ G)
    (children : (h.grow (half q) s).guards g ⊆ G)
    {db} (prior : Segment (seed n G) db t)
    (p : ∀ j<n, ∀ i≤half q, Projections db (wire n G s) (wire n G (old q v i j))
        (wire n G (old q v (half q+i) j)) (wire n G (w i j)))
    (good : ∀ e∈h.entries g, Good n G db (v 0) (v (q+1)) e) :
    ∃ out, Segment db out (workStep n d) ∧ ∀ e∈(h.grow (half q) s).entries g,
      Good n G out (w 0) (w (half q)) e := by
  let k := half q
  let f := fun a t => ranked n (v k) (a+min t k)
  obtain ⟨a,r,tr⟩ := transfers hn sorts prior p
  obtain ⟨b,t,chosen⟩ := h.select_correct g f hist look (prior.join r)
  let rt := r.join t
  let P := fun e later => Good n G later (w 0) (w k) (Book.Entry.left e k s) ∧
    Good n G later (w 0) (w k) (e.right k s)
  obtain ⟨out,z,last⟩ := list_gather b (h.entries g) 12 P
    (fun _ _ _ _ rr h => ⟨h.1.keep rr,h.2.keep rr⟩) (by
    intro e he later cost rr
    let path := (prior.join rt).join rr
    have gs := h.child_gates (n:=n) k s g children e he
    have l := gs.1; have y := gs.2
    have ga := (good e he).keep (rt.join rr)
    have cs := (chosen e he).keep rr
    change EquivUnder _ _ _ (wire n G (selector n q v h).out) at cs
    rw [← sel] at cs
    obtain ⟨o,run,ua,dm,um,dz⟩ := split_ranks
      ⟨l.left.keep path,l.right.keep path,l.intro.keep path⟩
      ⟨y.left.keep path,y.right.keep path,y.intro.keep path⟩ ga.1 ga.2 cs
      ((tr.low e.start).keep (t.join rr)) ((tr.high (e.start+e.live)).keep (t.join rr))
      (Available.keep (tr.up (e.start+min e.live k)) (t.join rr))
      (Available.keep (tr.down (e.start+min e.live k)) (t.join rr))
    have eq : e.start+min e.live k+(e.live-k)=e.start+e.live := by omega
    exact ⟨o,run,⟨ua,dm⟩,⟨um,by simpa only [Book.Entry.right,eq] using dz⟩⟩)
  refine ⟨out,segment_le (rt.join z) ?_,?_⟩
  · rw [Book.entries_size]; unfold workStep; ring_nf; omega
  · intro e he; rw [Book.grow_entries] at he
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp he
    simp only [Book.children,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl; exact (last _ hx).1; exact (last _ hx).2

end
end ChainSinz.Bank
