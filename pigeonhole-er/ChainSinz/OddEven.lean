import ChainSinz.Guarded

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1200000

private def monoStep : Template := ⟨[[-5,1],[-5,2],[-1,3],[-2,4],[6,-3,-4]],
  [(0,2,1),(1,3,2),(4,5,-3),(7,6,-4)],[[-5,6]]⟩
private theorem monoStep_ok : monoStep.valid = true := by decide +kernel

theorem monoAnd {src db : Array (Clause V)} {a b c d l r : Bit V}
    (left : AndGate src a b l) (right : AndGate src c d r) (prior : Segment src db k)
    (ac : Link db a c) (bd : Link db b d) :
    ∃ out, Segment db out 4 ∧ Link out l r := by
  obtain ⟨out,trace,goal⟩ := usePorts monoStep_ok [a,b,c,d,l,r] db (by
    intro w hw; simp only [monoStep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact left.left.keep prior
    · exact left.right.keep prior
    · exact ac
    · exact bd
    · exact right.intro.keep prior)
  exact ⟨out,trace,by simpa [Link,substPorts,lit] using goal [-5,6] (by decide)⟩

theorem monoOr {src db : Array (Clause V)} {a b c d l r : Bit V}
    (left : OrGate src a b l) (right : OrGate src c d r) (prior : Segment src db k)
    (ac : Link db a c) (bd : Link db b d) :
    ∃ out, Segment db out 4 ∧ Link out l r := by
  obtain ⟨out,run,done⟩ := monoAnd (dualAnd right) (dualAnd left) prior
    (link_contra.mpr ac) (link_contra.mpr bd)
  exact ⟨out,run,link_contra.mp done⟩

def before (xs : Boundary V) : Nat → Bit V
  | 0 => neg ff
  | i+1 => xs i

/-- When the odd and even child streams each have length s+1, this is one
outer odd-even merge layer. The final even-stream lookahead is false. The
first minimum and last maximum can be aliases by constant simplification. -/
structure MergeLayer (src : Array (Clause V)) (s : Nat) (e o z : Boundary V) : Prop where
  lower : ∀ k ≤ s, AndGate src (e k) (before o k) (z (2*k))
  upper : ∀ k ≤ s, OrGate src (e (k+1)) (o k) (z (2*k+1))
  stop : e (s+1) = ff

/-- Propagate a two-position shift through the actual alternating min/max
outputs. The first input relation comes from the pointwise child comparison,
the second from the recursive shifted child comparison. -/
theorem merge_shift_layer {src db : Array (Clause V)} {s : Nat} {ex ox zx ey oy zy : Boundary V}
    (x : MergeLayer src s ex ox zx) (y : MergeLayer src s ey oy zy) (prior : Segment src db t)
    (pointwise : ∀ i≤s, Link db (ox i) (ey i))
    (shifted : ∀ i, i+2 ≤ s → Link db (ex (i+2)) (oy i)) :
    ∃ out, Segment db out (8*s) ∧ ∀ i<2*s, Link out (zx (i+2)) (zy i) := by
  have into (i : Nat) (hi : i≤s) : Link db (ex (i+1)) (before oy i) := by
    cases i with
    | zero => unfold Link Available; left; exact ⟨ff,by simp,by simp [before]⟩
    | succ j =>
      by_cases endpt : j+1=s
      · rw [endpt,x.stop]; unfold Link Available; left; exact ⟨ff,by simp,by simp⟩
      · exact shifted j (by omega)
  let P := fun i (d : Array (Clause V)) =>
    Link d (zx (2*i+2)) (zy (2*i)) ∧ Link d (zx (2*i+3)) (zy (2*i+1))
  obtain ⟨out,run,all⟩ := gather db s 8 P
    (by intro i a b c seg h; exact ⟨h.1.keep seg,h.2.keep seg⟩) (by
      intro i hi mid k step
      have one := x.lower (i+1) (by omega)
      have two := x.upper (i+1) (by omega)
      obtain ⟨m,a,lo⟩ := monoAnd (andComm one) (y.lower i (by omega)) (prior.join step)
        ((pointwise i (by omega)).keep step) ((into i (by omega)).keep step)
      have flipOr {p q z : Bit V} (h : OrGate src p q z) : OrGate src q p z :=
        ⟨h.right,h.left,reorder h.elim (by intro l; simp; tauto)⟩
      obtain ⟨d,b,up⟩ := monoOr (flipOr two) (y.upper i (by omega)) ((prior.join step).join a)
        ((pointwise (i+1) (by omega)).keep (step.join a)) ((into (i+1) (by omega)).keep (step.join a))
      exact ⟨d,a.join b,by simpa [P,Nat.mul_add] using And.intro (lo.keep b) up⟩)
  refine ⟨out,run,?_⟩
  intro i hi
  obtain ⟨ev,od⟩ := all (i/2) (by omega)
  by_cases even : i%2=0
  · have e : 2*(i/2)=i := by omega
    simpa [e] using ev
  · have e : 2*(i/2)+1=i := by omega
    simpa [show 2*(i/2)+3=i+2 by omega,e] using od

end ChainSinz
