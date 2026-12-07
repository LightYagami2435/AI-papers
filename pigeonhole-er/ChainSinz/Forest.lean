import ChainSinz.World
import ChainSinz.Cover
import ChainSinz.PlanSize
namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven Book
noncomputable section
set_option maxHeartbeats 1200000
attribute [local irreducible] Available

structure Shape where
  rows : Nat → Nat
  forks : Nat → Nat
  pads : Nat → Nat

def advance (q penalty node : Nat) (x : Nat → Nat) (i : Nat) :=
  x i+(if i+half q<q+1 then x (i+half q) else penalty)+node
def Shape.next (p : Shape) (q : Nat) : Shape :=
  ⟨advance q 0 0 p.rows,advance q 0 1 p.forks,advance q 1 0 p.pads⟩
def initialShape : Shape := ⟨fun _ => 1,fun _ => 0,fun _ => 0⟩
def tally (m : Nat) (f : Nat → Nat) := ∑ i ∈ Finset.range m, f i

theorem tally_next (q p c : Nat) (f : Nat → Nat) :
    tally (half q) (advance q p c f) = tally (q+1) f +(2*half q-(q+1))*p+(half q)*c := by
  let k := half q; let m := q+1
  have bound : k≤m := by dsimp [m,k,half]; omega
  have shape : 2*k=m ∨ 2*k=m+1 := by dsimp [m,k,half]; omega
  let a := fun i => if i<m then f i else p
  have inside : ∀ i∈Finset.range k, a i=f i := by intro i hi; simp only [Finset.mem_range] at hi; simp [a,show i<m by omega]
  have allIn : tally m a = tally m f := by apply Finset.sum_congr rfl; intro i hi; simp only [Finset.mem_range] at hi; simp [a,hi]
  have entire : tally (2*k) a = tally m f+(2*k-m)*p := by
    rcases shape with eq|eq
    · rw [eq,allIn]; simp
    · rw [eq]; simp only [tally,Finset.sum_range_succ]; change tally m a + a m = _; rw [allIn]; simp [a,tally]
  have merge : tally k f + (∑ i ∈ Finset.range k, a (i+k))=tally (2*k) a := by
    change tally k f+_=_
    have eq : tally k a=tally k f := Finset.sum_congr rfl inside
    rw [← eq]
    simp only [tally,two_mul,Finset.sum_range_add,Nat.add_comm k]
  calc
    _ = (tally k f+ ∑ i ∈ Finset.range k,a (i+k))+k*c := by simp [advance,tally,k,m,a,Finset.sum_add_distrib]
    _ = _ := by rw [merge,entire]
    
structure Trees {n : Nat} {G : Requests} (db : Array (Clause (BankVars n G))) (L rejectCost : Nat)
    (final : World → Bit (BankVars n G)) (q : Nat) (v : Matrix (BankVars n G))
    {d} (h : Book d) (p : Shape) : Prop where
  make : ∀ i, i<q+1 → ∀ g trail,
    trail.length+d≤L → suffixKeys g h.choices.reverse ⊆ G →
    Follows db final h.choices →
    (∀ ω, Available db [neg (final ω)] ∨ (∃ t∈trail, Link db (final ω) (neg t)) ∨ i<(h.pick Expr.bot.inv ω).live) →
    ∃ tree : ReturnTree db n trail (wire n G g) (v i) (v (i+1)),
       tree.realLeaves≤p.rows i ∧ tree.forks≤p.forks i ∧ tree.overhead≤(L+1)*p.forks i+rejectCost*p.pads i

theorem firstTrees {n G L C f db} (hn : 0<n) (prior : Segment (seed n G) db t) :
    Trees db L C f n (physical n (build n G).gates.size) (.leaf 0 (n+1)) initialShape := by
  constructor; intro i hi g tr _ _ _ _
  exact ⟨physicalLeaf _ hn hi prior tr _,by simp [physicalLeaf,ReturnTree.realLeaves,initialShape],
    by simp [physicalLeaf,ReturnTree.forks,initialShape],by simp [physicalLeaf,ReturnTree.overhead,initialShape]⟩

def Rejector {n G} (db : Array (Clause (BankVars n G))) (C : Nat) (f : World → Bit (BankVars n G)) :=
  ∀ g tr, (∀ ω, Available db [neg (f ω)] ∨ ∃ t∈tr, Link db (f ω) (neg t)) →
    ∀ later cost, Segment db later cost → Trail later g tr → ∃ out, Segment later out C ∧ Available out [neg g]

def copyHistory {V : Type} [DecidableEq V] {src db : Array (Clause V)} (prior : Segment src db t) :
    {g : Bit V} → History src g → History db g
  | _,.leaf x => .leaf x
  | _,.fork a l r x y => .fork a (l.keep prior) (r.keep prior) (copyHistory prior x) (copyHistory prior y)

theorem copy_history_data {V : Type} [DecidableEq V] {src db : Array (Clause V)} (prior : Segment src db t)
    {g} (h : History src g) : (copyHistory prior h).leaves=h.leaves ∧ (copyHistory prior h).forks=h.forks := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | fork s a b l r il ir => simp only [copyHistory,History.leaves,History.forks,il.1,ir.1,il.2,ir.2,and_self]

theorem final_rejector {n G d} (h : Book d) (need : h.guards Expr.bot.inv ⊆ G) {db}
    (prior : Segment (seed n G) db t) :
    Rejector db (4*2^d) (fun ω => wire n G (h.pick Expr.bot.inv ω).guard) := by
  intro g tr ev later cost run held
  let H : History (seed n G) (neg ff) := h.history (n:=n) _ need
  have eq := copy_history_data prior H
  obtain ⟨out,s,ans⟩ := (copyHistory prior H).reject g tr (by
    intro a ha
    change a ∈ (copyHistory prior H).leaves at ha
    have hmem : a ∈ H.leaves := eq.1 ▸ ha
    rw [show H.leaves=_ from h.history_leaves _ need] at hmem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hmem; obtain ⟨ω,rfl⟩ := h.exists_pick _ e he
    exact ev ω) later run held
  refine ⟨out,segment_le s ?_,ans⟩
  change (copyHistory prior H).leaves.length + 3*(copyHistory prior H).forks ≤ _
  rw [eq.1,eq.2,show H.leaves=_ from h.history_leaves _ need,List.length_map,Book.entries_size]
  have b := h.history_forks (n:=n) _ need; change H.forks+1=_ at b; omega

theorem trees_next {n G L C f q v d} {h : Book d} {p : Shape} {db} (prev : Trees (n:=n) (G:=G) db L C f q v h p)
    (reject : Rejector db C f) (s : Expr) (w : Matrix (BankVars n G))
    (bounds : ∀ ω, (h.pick Expr.bot.inv ω).live≤q+1)
    (pr : ∀ j<n, ∀ i≤half q, Projections db (wire n G s) (pad q v i j) (pad q v (half q+i) j) (w i j))
    (prior : Segment (seed n G) db t) :
    Trees db L C f (q/2) w (h.grow (half q) s) (p.next q) := by
  constructor
  intro i hi g tr len need follow alive
  let k := half q; let low := g.meet s.inv
  have ik : i<k := hi
  have ks : k≤q+1 := by dsimp [k,half]; omega
  rw [Book.grow_choices,List.reverse_append] at need
  change insert low (suffixKeys low h.choices.reverse ∪ suffixKeys g h.choices.reverse) ⊆ G at need
  have gate := wire_meet (n:=n) (G:=G) (a:=g) (b:=s.inv) (need (Finset.mem_insert_self ..))
  rw [wire_inv] at gate
  have older : Follows db f h.choices := by
    intro ω j x hx; apply follow ω j x; rw [Book.grow_choices,List.getElem?_append_left]
    exact hx
    exact (List.getElem?_eq_some_iff.mp hx).choose
  have current (ω : World) : Link db (f ω) (wire n G (signed s (ω d))) := by
    apply follow ω d s
    rw [Book.grow_choices,List.getElem?_append_right (by simp)]; simp
  let Held := fun (ls : List (Bit (BankVars n G))) ω => Available db [neg (f ω)] ∨ ∃ x∈ls, Link db (f ω) (neg x)
  have pass (b : Bool) (ω : World) : Held (wire n G (signed s b)::tr) ω ∨
      (if b then k+i else i)<(h.pick Expr.bot.inv ω).live := by
    rcases alive ω with dead|conflict|ok
    · exact Or.inl (Or.inl dead)
    · obtain ⟨x,hx,lx⟩ := conflict; exact Or.inl (Or.inr ⟨x,by simp [hx],lx⟩)
    · have lg := current ω; rw [Book.pick_grow_live] at ok
      cases b <;> cases dir : ω d <;> simp only [signed,dir,Bool.false_eq_true,if_true,if_false,wire_inv] at lg ok ⊢
      · exact Or.inr (by dsimp [k] at *; omega)
      · exact Or.inl (Or.inr ⟨neg (wire n G s),by simp,by simpa only [Specialization.neg_neg] using lg⟩)
      · exact Or.inl (Or.inr ⟨wire n G s,by simp,lg⟩)
      · exact Or.inr (by dsimp [k] at *; omega)
  have ltdata (ω : World) : Available db [neg (f ω)] ∨
      (∃ x∈neg (wire n G s)::tr, Link db (f ω) (neg x)) ∨ i<(h.pick Expr.bot.inv ω).live := by
    have a := pass false ω; simp only [signed,Bool.false_eq_true,if_false,wire_inv,Held] at a; exact or_assoc.mp a
  have rtdata (ω : World) : Held (wire n G s::tr) ω ∨ k+i<(h.pick Expr.bot.inv ω).live := by
    simpa only [signed,if_true] using pass true ω
  have leftNeed := Finset.subset_union_left.trans ((Finset.subset_insert ..).trans need)
  have rightNeed := Finset.subset_union_right.trans ((Finset.subset_insert ..).trans need)
  obtain ⟨l,lc,lf,lp⟩ := prev.make i (by omega) low (neg (wire n G s)::tr) (by simp; omega) leftNeed older ltdata
  let aa := pad q v i; let bb := pad q v (i+1)
  let cc := pad q v (k+i); let ee := pad q v (k+(i+1))
  have ae : aa=v i := by funext j; simp [aa,pad,Nat.min_eq_left (show i≤q+1 by omega)]
  have be : bb=v (i+1) := by funext j; simp [bb,pad,Nat.min_eq_left (show i+1≤q+1 by omega)]
  have branch : ∃ r : ReturnTree db n (wire n G s::tr) (wire n G g) cc ee,
      r.realLeaves≤(if i+k<q+1 then p.rows (i+k) else 0) ∧
      r.forks≤(if i+k<q+1 then p.forks (i+k) else 0) ∧
      r.overhead≤(if i+k<q+1 then (L+1)*p.forks (i+k)+C*p.pads (i+k) else C) := by
    by_cases hit : i+k<q+1
    · have its (ω) := rtdata ω
      obtain ⟨r,row,fork,pad'⟩ := prev.make (i+k) hit g (wire n G s::tr) (by simp; omega) rightNeed older (by
        intro ω; have a := its ω; dsimp only [Held] at a; rw [Nat.add_comm k i] at a; exact or_assoc.mp a)
      have ce : cc=v (i+k) := by funext j; change v (min (k+i) (q+1)) j=_; rw [Nat.min_eq_left (by omega),Nat.add_comm k i]
      have fe : ee=v (i+k+1) := by funext j; change v (min (k+(i+1)) (q+1)) j=_; rw [Nat.min_eq_left (by omega),show k+(i+1)=i+k+1 by omega]
      rw [ce,fe,if_pos hit,if_pos hit,if_pos hit]; exact ⟨r,row,fork,pad'⟩
    · simp only [if_neg hit]
      refine ⟨.padding (u:=cc) (d:=ee) C (reject _ _ (fun ω => ?_)),by simp [ReturnTree.realLeaves],by simp [ReturnTree.forks],by simp [ReturnTree.overhead]⟩
      rcases rtdata ω with dead|h
      · exact dead
      · have := bounds ω; omega
  obtain ⟨r,rc,rf,rp⟩ := branch
  have leftBranch : ∃ l' : ReturnTree db n (neg (wire n G s)::tr) (wire n G low) aa bb,
      l'.realLeaves≤p.rows i ∧ l'.forks≤p.forks i ∧ l'.overhead≤(L+1)*p.forks i+C*p.pads i := by
    rw [ae,be]; exact ⟨l,lc,lf,lp⟩
  obtain ⟨left,lr,lf,lpad⟩ := leftBranch
  refine ⟨.fork (wire n G s) (wire n G low) aa bb cc ee
    ⟨gate.left.keep prior,gate.right.keep prior,gate.intro.keep prior⟩
    (fun j hj => (pr j hj i (by omega)).toLow) (fun j hj => (pr j hj (i+1) (by omega)).fromLow)
    (fun j hj => (pr j hj i (by omega)).toHigh) (fun j hj => (pr j hj (i+1) (by omega)).fromHigh) left r,?_⟩
  simp only [ReturnTree.realLeaves,ReturnTree.forks,ReturnTree.overhead,Shape.next,advance]
  dsimp only [k] at rc rf rp
  by_cases hit : i+half q<q+1 <;> simp only [hit,if_true,if_false] at rc rf rp ⊢
  all_goals constructor
  all_goals first | omega | constructor
  all_goals first | omega | (simp only [Nat.mul_add,Nat.mul_one,Nat.add_zero] at *; omega)
end
end ChainSinz.Bank
