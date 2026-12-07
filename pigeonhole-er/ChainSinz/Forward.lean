import ChainSinz.Traversal

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1200000

structure OrGate (db : Array (Clause V)) (a b z : Bit V) : Prop where
  left : Link db a z
  right : Link db b z
  elim : Available db [neg z,a,b]

structure Projections (db : Array (Clause V)) (s a b z : Bit V) : Prop where
  fromLow : Link db a z
  toHigh : Link db z b
  toLow : Available db [neg z,a,s]
  fromHigh : Available db [neg s,neg b,z]

theorem Projections.keep {db out : Array (Clause V)} {s a b z : Bit V} {k}
    (p : Projections db s a b z) (r : Segment db out k) : Projections out s a b z :=
  ⟨p.fromLow.keep r,p.toHigh.keep r,p.toLow.keep r,p.fromHigh.keep r⟩

theorem selector_segment (db : Array (Clause V)) {s a b t z : Bit V} (ab : Link db a b)
    (andGate : AndGate db s b t) (orGate : OrGate db a t z) :
    ∃ out, Segment db out 4 ∧ Projections out s a b z := by
  obtain ⟨out,run,goals⟩ := usePorts selector_ok [a,b,s,t,z] db (by
    intro C hc; simp only [selector,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ab
    · exact andGate.left
    · exact andGate.right
    · exact andGate.intro
    · exact orGate.left
    · exact orGate.right
    · exact orGate.elim)
  refine ⟨out,run,?_⟩
  constructor
  · simpa [Link,substPorts,lit] using goals [-1,5] (by decide)
  · simpa [Link,substPorts,lit] using goals [-5,2] (by decide)
  · simpa [substPorts,lit] using goals [-5,1,3] (by decide)
  · simpa [substPorts,lit] using goals [-3,-2,5] (by decide)

theorem forward_edge (db : Array (Clause V)) {s u d a b c e : Bit V}
    (pa : Projections db s a c u) (pb : Projections db s b e d)
    (ab : Link db a b) (ce : Link db c e) : ∃ out, Segment db out 5 ∧ Link out u d := by
  obtain ⟨out,run,goals⟩ := usePorts forward_ok [u,d,s,a,b,c,e] db (by
    intro C hc; simp only [forward,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pa.toLow
    · exact ab
    · exact pb.fromLow
    · exact pa.toHigh
    · exact ce
    · exact pb.fromHigh)
  exact ⟨out,run,by simpa [Link,substPorts,lit] using goals [-1,2] (by decide)⟩

/-- Iterate a local producer while retaining all the earlier exports in the DAG. -/
theorem gather (db : Array (Clause V)) (n k : Nat) (P : Nat → Array (Clause V) → Prop)
    (keep : ∀ i {a b c}, Segment a b c → P i a → P i b)
    (one : ∀ i < n, ∀ mid cost, Segment db mid cost → ∃ out, Segment mid out k ∧ P i out) :
    ∃ out, Segment db out (k*n) ∧ ∀ i < n, P i out := by
  induction n with
  | zero => exact ⟨db,.stay _ _,by omega⟩
  | succ n ih =>
    obtain ⟨mid,prev,h⟩ := ih (fun i hi => one i (by omega))
    obtain ⟨out,step,last⟩ := one n (by omega) mid _ prev
    refine ⟨out,by simpa [Nat.mul_succ] using prev.join step,?_⟩
    intro i hi; by_cases e : i=n
    · simpa [e] using last
    · exact keep _ step (h i (by omega))

/-- One whole column at one rank-halving stage, with both endpoints included.
The two extension gates per endpoint are supplied by the gate table. -/
theorem forward_column (db : Array (Clause V)) (v w t : Boundary V) (s : Bit V) (k : Nat)
    (edges : ∀ i < 2*k, Link db (v i) (v (i+1)))
    (ands : ∀ i ≤ k, AndGate db s (v (k+i)) (t i))
    (ors : ∀ i ≤ k, OrGate db (v i) (t i) (w i)) :
    ∃ out, Segment db out (12*k+4) ∧
      (∀ i ≤ k, Projections out s (v i) (v (k+i)) (w i)) ∧
      ∀ i < k, Link out (w i) (w (i+1)) := by
  obtain ⟨m₁,r₁,aligned⟩ := align db v k edges
  obtain ⟨m₂,r₂,proj⟩ := gather m₁ (k+1) 4
    (fun i st => Projections st s (v i) (v (k+i)) (w i))
    (fun _ {_ _ _} h p => p.keep h) (by
      intro i hi mid cost extn
      have ig := ands i (by omega)
      have og := ors i (by omega)
      have h := r₁.join extn
      exact selector_segment mid ((aligned i (by omega)).keep extn)
        ⟨ig.left.keep h,ig.right.keep h,ig.intro.keep h⟩
        ⟨og.left.keep h,og.right.keep h,og.elim.keep h⟩)
  obtain ⟨out,r₃,newEdges⟩ := batch m₂ k 5 (fun i => [neg (w i),w (i+1)]) (by
    intro i hi mid cost extn
    have h := (r₁.join r₂).join extn
    exact forward_edge mid ((proj i (by omega)).keep extn) ((proj (i+1) (by omega)).keep extn)
      ((edges i (by omega)).keep h) ((edges (k+i) (by omega)).keep h))
  refine ⟨out,?_,fun i hi => (proj i (by omega)).keep r₃,newEdges⟩
  convert (r₁.join r₂).join r₃ using 1; omega

end ChainSinz
