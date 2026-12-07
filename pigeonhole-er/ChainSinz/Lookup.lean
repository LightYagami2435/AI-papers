import ChainSinz.SortCost

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1600000

private def muxStep : Template := ⟨[[4,1,-2],[5,-1,-3],[-4,-1],[-5,1],[-4,2],[-5,3],
  [-4,6],[-5,6],[-6,4,5]],[(0,6,4),(1,7,5),(8,3,5),(11,4,4),(8,2,4),(13,5,5)],
  [[1,-2,6],[1,-6,2],[-1,-3,6],[-1,-6,3]]⟩
private theorem muxStep_ok : muxStep.valid = true := by decide +kernel

def EquivUnder (db : Array (Clause V)) (g a b : Bit V) := Guarded db g a b ∧ Guarded db g b a

theorem EquivUnder.keep {db out : Array (Clause V)} {g a b : Bit V}
    (h : EquivUnder db g a b) (s : Segment db out k) : EquivUnder out g a b :=
  ⟨Available.keep h.1 s,Available.keep h.2 s⟩

theorem mux_projections {src db : Array (Clause V)} {s a b l r z : Bit V}
    (left : AndGate src (neg s) a l) (right : AndGate src s b r) (join : OrGate src l r z)
    (prior : Segment src db t) :
    ∃ out, Segment db out 6 ∧ EquivUnder out (neg s) a z ∧ EquivUnder out s b z := by
  obtain ⟨out,run,h⟩ := usePorts muxStep_ok [s,a,b,l,r,z] db (by
    intro w hw; simp only [muxStep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [neg_neg] using left.intro.keep prior
    · exact right.intro.keep prior
    · exact left.left.keep prior
    · exact right.left.keep prior
    · exact left.right.keep prior
    · exact right.right.keep prior
    · exact join.left.keep prior
    · exact join.right.keep prior
    · exact join.elim.keep prior)
  refine ⟨out,run,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa [Guarded,substPorts,lit] using h [1,-2,6] (by decide)
  · simpa [Guarded,substPorts,lit] using h [1,-6,2] (by decide)
  · simpa [Guarded,substPorts,lit] using h [-1,-3,6] (by decide)
  · simpa [Guarded,substPorts,lit] using h [-1,-6,3] (by decide)

private def lookupStep : Template := ⟨[[-1,2],[-2,-3,4],[-2,-4,3],[-1,-5,3],[-1,-3,5]],
  [(0,1,2),(5,3,-3),(0,2,2),(7,4,3)],[[-1,-5,4],[-1,-4,5]]⟩
private theorem lookupStep_ok : lookupStep.valid = true := by decide +kernel

private theorem liftLookup {db : Array (Clause V)} {g s a z x : Bit V}
    (side : Link db g s) (gate : EquivUnder db s a z) (old : EquivUnder db g x a) :
    ∃ out, Segment db out 4 ∧ EquivUnder out g x z := by
  obtain ⟨out,run,h⟩ := usePorts lookupStep_ok [g,s,a,z,x] db (by
    intro w hw; simp only [lookupStep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact side
    · exact gate.1
    · exact gate.2
    · exact old.1
    · exact old.2)
  exact ⟨out,run,by simpa [Guarded,substPorts,lit] using h [-1,-5,4] (by decide),
    by simpa [Guarded,substPorts,lit] using h [-1,-4,5] (by decide)⟩

abbrev Entry (V : Type) := Bit V × Bit V

private theorem liftAll {src db : Array (Clause V)} {s a z : Bit V}
    (xs : List (Entry V)) (r : Segment src db k) (gate : EquivUnder db s a z)
    (sides : ∀ p ∈ xs, Link src p.1 s) (old : ∀ p ∈ xs, EquivUnder db p.1 p.2 a) :
    ∃ out, Segment db out (4*xs.length) ∧ ∀ p ∈ xs, EquivUnder out p.1 p.2 z := by
  induction xs generalizing db k with
  | nil => exact ⟨db,.stay _ _,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,step,first⟩ := liftLookup ((sides p (by simp)).keep r) gate (old p (by simp))
    obtain ⟨out,rest,tail⟩ := ih (r.join step) (gate.keep step)
      (fun q hq => sides q (by simp [hq])) (fun q hq => (old q (by simp [hq])).keep step)
    refine ⟨out,by simpa [Nat.mul_succ,Nat.add_comm] using step.join rest,?_⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl|h; exact first.keep rest; exact tail q h

/-- Each leaf gives a full history guard and its own threshold. The output is
one shared selector. Definitions and historical branch commitments are supplied
by the gate bank and the history construction. -/
inductive Lookup (src : Array (Clause V)) : Nat → Bit V → List (Entry V) → Prop
  | leaf (h t : Bit V) : Lookup src 0 t [(h,t)]
  | fork {d a b z xs ys} (s l r : Bit V) (lo : AndGate src (neg s) a l) (hi : AndGate src s b r)
      (join : OrGate src l r z) (ls : ∀ p ∈ xs, Link src p.1 (neg s))
      (rs : ∀ p ∈ ys, Link src p.1 s) (ll : Lookup src d a xs) (rr : Lookup src d b ys) :
      Lookup src (d+1) z (xs++ys)

theorem Lookup.size {src : Array (Clause V)} {d z xs} (l : Lookup src d z xs) : xs.length=2^d := by
  induction l with
  | leaf => rfl
  | fork _ _ _ _ _ _ _ _ _ _ ih il => rw [List.length_append,ih,il,pow_succ]; omega

theorem Lookup.compile {src db : Array (Clause V)} {d z xs} (l : Lookup src d z xs) (prior : Segment src db k) :
    ∃ out, Segment db out ((4*d+6)*2^d-6) ∧ ∀ p ∈ xs, EquivUnder out p.1 p.2 z := by
  induction l generalizing db k with
  | leaf g a =>
    refine ⟨db,.stay _ _,?_⟩; intro p hp; rcases List.mem_singleton.mp hp with rfl
    have self : Guarded db g a a := by left; exact ⟨a,by simp,by simp⟩
    exact ⟨self,self⟩
  | @fork d a b z xs ys s l r lo hi join ls rs ll rr ihL ihR =>
    obtain ⟨m₁,r₁,pl,pr⟩ := mux_projections lo hi join prior
    obtain ⟨m₂,r₂,x⟩ := ihL (prior.join r₁)
    obtain ⟨m₃,r₃,y⟩ := ihR ((prior.join r₁).join r₂)
    let path := (r₁.join r₂).join r₃
    obtain ⟨m₄,r₄,hx⟩ := liftAll xs (prior.join path) (pl.keep (r₂.join r₃)) ls
      (fun p hp => (x p hp).keep r₃)
    obtain ⟨out,r₅,hy⟩ := liftAll ys ((prior.join path).join r₄) (pr.keep ((r₂.join r₃).join r₄)) rs
      (fun p hp => (y p hp).keep r₄)
    refine ⟨out,?_,?_⟩
    · apply OddEven.segment_le ((path.join r₄).join r₅)
      rw [ll.size,rr.size,pow_succ]
      have cl : 6 ≤ (4*d+6)*2^d := by
        have h := Nat.two_pow_pos d; nlinarith
      have id : (4*(d+1)+6)*(2^d*2) = 2*((4*d+6)*2^d)+8*2^d := by ring
      rw [id]; omega
    · intro p hp; rcases List.mem_append.mp hp with h|h
      · exact (hx p h).keep r₅
      · exact hy p h

end ChainSinz
