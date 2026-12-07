import ChainSinz.Comparator
import ChainSinz.Gates

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1200000

def Guarded (db : Array (Clause V)) (g a b : Bit V) := Available db [neg g,neg a,b]

private def guardStep : Template := ⟨[[-8,6],[-8,1],[8,-1,-6],[-6,2],[-6,3],
  [-1,-2,4],[-1,-3,5],[7,-4,-5]],
  [(0,3,6),(0,4,6),(5,1,-1),(10,8,-2),(6,1,-1),(12,9,-3),(7,11,-4),(14,13,-5),(2,15,8)],
  [[-1,-6,7]]⟩
private theorem guardStep_ok : guardStep.valid = true := by decide +kernel

theorem guarded_and {src db : Array (Clause V)} {g a b c d z y h : Bit V}
    (za : AndGate src a b z) (yc : AndGate src c d y) (gate : AndGate src g z h)
    (r : Segment src db p) (ac : Guarded db g a c) (bd : Guarded db g b d) :
    ∃ out, Segment db out 9 ∧ Guarded out g z y := by
  obtain ⟨out,run,goals⟩ := usePorts guardStep_ok [g,a,b,c,d,z,y,h] db (by
    intro w hw; simp only [guardStep,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact gate.right.keep r
    · exact gate.left.keep r
    · exact gate.intro.keep r
    · exact za.left.keep r
    · exact za.right.keep r
    · exact ac
    · exact bd
    · exact yc.intro.keep r)
  exact ⟨out,run,by simpa [Guarded,substPorts,lit] using goals [-1,-6,7] (by decide)⟩

theorem dualAnd {db : Array (Clause V)} {a b z : Bit V}
    (h : OrGate db a b z) : AndGate db (neg a) (neg b) (neg z) := by
  constructor
  · simp only [neg_neg]; exact reorder h.left (by intro x; simp [or_comm])
  · simp only [neg_neg]; exact reorder h.right (by intro x; simp [or_comm])
  · simpa only [neg_neg] using h.elim

private theorem dualGuard {db : Array (Clause V)} {g a b : Bit V} :
    Guarded db g a b → Guarded db g (neg b) (neg a) := by
  intro h; unfold Guarded at *; rw [neg_neg]; exact reorder h (by intro x; simp; tauto)

/-- The two auxiliary ANDs factor the guard with the left minimum and
the complemented right maximum. This keeps every resolvent ternary. -/
structure GuardHelpers (src : Array (Clause V)) (g : Bit V) (hi lo : Lane V) where
  low : Bit V
  high : Bit V
  lowGate : AndGate src g lo.1 low
  highGate : AndGate src g (neg hi.2) high

theorem guarded_compare {src db : Array (Clause V)} {g : Bit V} {x y hi lo : Lane V}
    (c : Cmp src x y hi lo) (helpers : GuardHelpers src g hi lo)
    (r : Segment src db p) (hx : Guarded db g x.1 x.2) (hy : Guarded db g y.1 y.2) :
    ∃ out, Segment db out 18 ∧ Guarded out g hi.1 hi.2 ∧ Guarded out g lo.1 lo.2 := by
  obtain ⟨m,s,low⟩ := guarded_and c.lowLeft c.lowRight helpers.lowGate r hx hy
  obtain ⟨out,t,hi'⟩ := guarded_and (dualAnd c.highRight) (dualAnd c.highLeft) helpers.highGate
    (r.join s) (dualGuard (Available.keep hx s)) (dualGuard (Available.keep hy s))
  exact ⟨out,s.join t,by simpa only [neg_neg] using dualGuard hi',Available.keep low t⟩

/-- Guarded transport for the two aligned endpoint sorts. A helper pair
is needed only for the specific comparator outputs in this schedule. -/
inductive GuardSchedule (src : Array (Clause V)) (g : Bit V) :
    List (Lane V) → List (Lane V) → Nat → Prop
  | stop (xs) : GuardSchedule src g xs xs 0
  | route {xs ys zs k} (perm : xs.Perm ys) (rest : GuardSchedule src g ys zs k) :
      GuardSchedule src g xs zs k
  | compare {x y hi lo tail out k} (c : Cmp src x y hi lo) (w : GuardHelpers src g hi lo)
      (rest : GuardSchedule src g (hi::lo::tail) out k) : GuardSchedule src g (x::y::tail) out (k+1)

theorem GuardSchedule.transport {src db : Array (Clause V)} {g : Bit V} {xs ys : List (Lane V)} {k}
    (net : GuardSchedule src g xs ys k) (r : Segment src db p)
    (edges : ∀ x ∈ xs, Guarded db g x.1 x.2) :
    ∃ out, Segment db out (18*k) ∧ ∀ y ∈ ys, Guarded out g y.1 y.2 := by
  induction net generalizing db p with
  | stop => exact ⟨db,.stay _ _,edges⟩
  | route perm _ ih => exact ih r (fun y hy => edges _ (perm.mem_iff.mpr hy))
  | @compare x y hi lo tl dest k c w _ ih =>
    obtain ⟨mid,one,a,b⟩ := guarded_compare c w r (edges x (by simp)) (edges y (by simp))
    obtain ⟨out,rest,done⟩ := ih (r.join one) (by
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact a
      rcases List.mem_cons.mp hz with rfl|hz
      · exact b
      · exact Available.keep (edges z (by simp [hz])) one)
    exact ⟨out,by simpa [Nat.mul_succ,Nat.add_comm] using one.join rest,done⟩

end ChainSinz
