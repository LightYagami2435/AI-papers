import ChainSinz.Wiring
import ChainSinz.Guarded

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section
abbrev Pair := Expr × Expr
def hi (x y : Pair) : Pair := (x.1.join y.1,x.2.join y.2)
def lo (x y : Pair) : Pair := (x.1.meet y.1,x.2.meet y.2)
abbrev Ports := Finset Pair

/-- A proved routing equality is free. Parallel subcircuits may share lanes. -/
inductive Diagram : Ports → Ports → Type
  | idle (xs : Ports) : Diagram xs xs
  | compare (x y : Pair) : Diagram {x,y} {hi x y,lo x y}
  | seq {x y z} (a : Diagram x y) (b : Diagram y z) : Diagram x z
  | par {x y u v} (a : Diagram x y) (b : Diagram u v) : Diagram (x ∪ u) (y ∪ v)
  | route {x y u v} (a : Diagram x y) (hx : x=u) (hy : y=v) : Diagram u v

namespace Diagram
def count : {x y : Ports} → Diagram x y → Nat
  | _,_,.idle _ => 0
  | _,_,.compare _ _ => 1
  | _,_,.seq a b | _,_,.par a b => a.count+b.count
  | _,_,.route a _ _ => a.count

def req (g : Expr) : {x y : Ports} → Diagram x y → Requests
  | _,_,.idle _ => ∅
  | _,_,.compare x y => (cmpKeys x.1 y.1 ∪ cmpKeys x.2 y.2) ∪
      {g.meet (lo x y).1,g.meet (hi x y).2.inv}
  | _,_,.seq a b | _,_,.par a b => a.req g ∪ b.req g
  | _,_,.route a _ _ => a.req g

theorem req_size {x y} (p : Diagram x y) (g : Expr) : (p.req g).card ≤ 6*p.count := by
  induction p with
  | idle => simp [req,count]
  | compare =>
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add (Finset.card_union_le ..) Finset.card_le_two).trans
      (Nat.add_le_add_right (Nat.add_le_add Finset.card_le_two Finset.card_le_two) _))
  | seq a b ia ib | par a b ia ib =>
    simpa only [count,Nat.mul_add] using (Finset.card_union_le ..).trans (Nat.add_le_add ia ib)
  | route a _ _ ih => exact ih

def lane (n : Nat) (G : Requests) (x : Pair) : Lane (BankVars n G) := (wire n G x.1,wire n G x.2)

private theorem cmp {n G g x y} (h : ((compare x y).req g) ⊆ G) :
    Cmp (seed n G) (lane n G x) (lane n G y) (lane n G (hi x y)) (lane n G (lo x y)) :=
  ⟨wire_join (h (by simp [req,cmpKeys,joinKey])),wire_meet (h (by simp [req,cmpKeys])),
   wire_join (h (by simp [req,cmpKeys,joinKey])),wire_meet (h (by simp [req,cmpKeys]))⟩

private def helpers {n G g x y} (h : ((compare x y).req g) ⊆ G) :
    GuardHelpers (seed n G) (wire n G g) (lane n G (hi x y)) (lane n G (lo x y)) where
  low := wire n G (g.meet (lo x y).1)
  high := wire n G (g.meet (hi x y).2.inv)
  lowGate := wire_meet (h (by simp [req]))
  highGate := by
    change AndGate _ _ (neg (wire n G (hi x y).2)) _
    rw [← wire_inv n G (hi x y).2]
    apply wire_meet; exact h (by simp [req])

theorem guarded {x y} (p : Diagram x y) {n G g} (need : p.req g ⊆ G)
    {db : Array (Clause (BankVars n G))} (prior : Segment (seed n G) db t)
    (inps : ∀ a∈x, Guarded db (wire n G g) (lane n G a).1 (lane n G a).2) :
    ∃ out, Segment db out (18*p.count) ∧ ∀ a∈y, Guarded out (wire n G g) (lane n G a).1 (lane n G a).2 := by
  induction p generalizing db t with
  | idle => exact ⟨db,.stay _ _,inps⟩
  | compare x y =>
    obtain ⟨out,r,a,b⟩ := guarded_compare (cmp need) (helpers need) prior (inps x (by simp)) (inps y (by simp))
    exact ⟨out,r,by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption⟩
  | seq a b ia ib =>
    obtain ⟨m,r,hm⟩ := ia (Finset.subset_union_left.trans need) prior inps
    obtain ⟨out,s,h⟩ := ib (Finset.subset_union_right.trans need) (prior.join r) hm
    exact ⟨out,by simpa only [count,Nat.mul_add] using r.join s,h⟩
  | par a b ia ib =>
    obtain ⟨m,r,hm⟩ := ia (Finset.subset_union_left.trans need) prior (fun x hx => inps x (Finset.mem_union_left _ hx))
    obtain ⟨out,s,h⟩ := ib (Finset.subset_union_right.trans need) (prior.join r)
      (fun x hx => Available.keep (inps x (Finset.mem_union_right _ hx)) r)
    refine ⟨out,by simpa only [count,Nat.mul_add] using r.join s,?_⟩
    intro x hx; rcases Finset.mem_union.mp hx with l|r
    · exact Available.keep (hm _ l) s
    · exact h _ r
  | route a hx hy ih => subst_vars; exact ih need prior inps

theorem transport {x y} (p : Diagram x y) {n G g} (need : p.req g ⊆ G)
    {db : Array (Clause (BankVars n G))} (prior : Segment (seed n G) db t)
    (inps : ∀ a∈x, Ordered db (lane n G a)) :
    ∃ mid, Segment db mid (8*p.count) ∧ (∀ a∈y, Ordered mid (lane n G a)) ∧
      ∀ later t', Segment mid later t' → (∀ a∈y, Back later (lane n G a)) →
        ∃ out, Segment later out (10*p.count) ∧ ∀ a∈x, Back out (lane n G a) := by
  induction p generalizing db t with
  | idle => exact ⟨db,.stay _ _,inps,fun later _ _ h => ⟨later,.stay _ _,h⟩⟩
  | compare x y =>
    have c := cmp (n:=n) need
    obtain ⟨m,r,a,b⟩ := c.fwd prior (inps x (by simp)) (inps y (by simp))
    refine ⟨m,r,by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption,?_⟩
    intro later t' r' backs; let path := r.join r'
    obtain ⟨out,s,xx,yy⟩ := c.rev (prior.join path) ((inps x (by simp)).keep path) ((inps y (by simp)).keep path)
      (backs _ (by simp)) (backs _ (by simp))
    exact ⟨out,s,by intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption⟩
  | seq a b ia ib =>
    obtain ⟨m,r,h,ra⟩ := ia (Finset.subset_union_left.trans need) prior inps
    obtain ⟨o,s,done,rb⟩ := ib (Finset.subset_union_right.trans need) (prior.join r) h
    refine ⟨o,by simpa only [count,Nat.mul_add] using r.join s,done,?_⟩
    intro later _ extra bb
    obtain ⟨u,v,mid⟩ := rb later _ extra bb
    obtain ⟨enddb,w,last⟩ := ra u _ ((s.join extra).join v) mid
    exact ⟨enddb,by simpa only [count,Nat.mul_add,Nat.add_comm] using v.join w,last⟩
  | par a b ia ib =>
    obtain ⟨m,r,h,ra⟩ := ia (Finset.subset_union_left.trans need) prior
      (fun x hx => inps x (Finset.mem_union_left _ hx))
    obtain ⟨o,s,done,rb⟩ := ib (Finset.subset_union_right.trans need) (prior.join r)
      (fun x hx => (inps x (Finset.mem_union_right _ hx)).keep r)
    refine ⟨o,by simpa only [count,Nat.mul_add] using r.join s,?_,?_⟩
    · intro x hx; rcases Finset.mem_union.mp hx with l|r'; exact (h _ l).keep s; exact done _ r'
    · intro later _ extra bb
      obtain ⟨u,v,backB⟩ := rb later _ extra (fun x hx => bb x (Finset.mem_union_right _ hx))
      obtain ⟨enddb,w,backA⟩ := ra u _ ((s.join extra).join v)
        (fun x hx => (bb x (Finset.mem_union_left _ hx)).keep v)
      refine ⟨enddb,by simpa only [count,Nat.mul_add,Nat.add_comm] using v.join w,?_⟩
      intro x hx; rcases Finset.mem_union.mp hx with l|r'; exact backA _ l; exact (backB _ r').keep w
  | route a hx hy ih => subst_vars; exact ih need prior inps

end Diagram
end
end ChainSinz.Bank
