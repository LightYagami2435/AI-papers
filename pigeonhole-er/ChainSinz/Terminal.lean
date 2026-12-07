import ChainSinz.Forward

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]

def prefixStep : Template := ⟨[[-1,-2],[-3,2],[-4,1,5],[-5,-3]],
  [(0,1,-2),(2,3,5),(5,4,1)],[[-4,-3]]⟩
def returnStep : Template := ⟨[[4,2],[-2,3],[-4,1,5],[-5,3],[-1,-6]],
  [(0,1,2),(5,2,4),(6,3,5),(7,4,1)],[[1,3],[-6,3]]⟩
theorem prefixStep_ok : prefixStep.valid = true := by decide +kernel
theorem returnStep_ok : returnStep.valid = true := by decide +kernel

/-- rank r+1 has a row guard and a prefix OR of the first r+1 real row guards. -/
structure TermRanks (src : Array (Clause V)) (m : Nat) (u d g pref : Nat → Bit V) : Prop where
  prefixGate : ∀ i<m, OrGate src (pref i) (g (i+1)) (pref (i+1))
  low : ∀ i<m, Link src (g (i+1)) (u i)
  high : ∀ i<m, Link src (g (i+1)) (neg (d (i+1)))
  sortU : ∀ i<m, Link src (u (i+1)) (u i)
  sortD : ∀ i<m, Link src (d (i+1)) (d i)

private theorem prefix_scan {src db : Array (Clause V)} {m u d g pref}
    (h : TermRanks src m u d g pref) (prior : Segment src db t) (i : Nat) (hi : i≤m)
    (zero : Link db (pref 0) (neg (d 0))) :
    ∃ out, Segment db out (3*i) ∧ ∀ j≤i, Link out (pref j) (neg (d j)) := by
  induction i with
  | zero => exact ⟨db,.stay _ _,by intro j hj; have := Nat.le_zero.mp hj; simpa [this] using zero⟩
  | succ i ih =>
    have lt : i<m := by omega
    obtain ⟨mid,r,first⟩ := ih (by omega)
    let path := prior.join r
    obtain ⟨out,next,goals⟩ := usePorts prefixStep_ok
      [pref i,d i,d (i+1),pref (i+1),g (i+1)] mid (by
        intro z hz; simp only [prefixStep,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl
        · exact first i (by omega)
        · exact (h.sortD i lt).keep path
        · exact (h.prefixGate i lt).elim.keep path
        · exact (h.high i lt).keep path)
    refine ⟨out,by simpa [Nat.mul_succ] using r.join next,?_⟩
    intro j hj
    by_cases e : j=i+1
    · subst j; simpa [Link,substPorts,lit] using goals [-4,-3] (by decide)
    · exact (first j (by omega)).keep next

private theorem reverse_scan {src db : Array (Clause V)} {m u d g pref}
    (h : TermRanks src m u d g pref) (prior : Segment src db t) (i : Nat) (hi : i≤m)
    (upper : ∀ j≤i, Link db (pref j) (neg (d j)))
    (here : Available db [pref i,u i]) :
    ∃ out, Segment db out (4*i) ∧ ∀ j<i, Link out (d j) (u j) := by
  induction i generalizing db t with
  | zero => exact ⟨db,.stay _ _,by simp⟩
  | succ i ih =>
    have lt : i<m := by omega
    obtain ⟨mid,step,goals⟩ := usePorts returnStep_ok
      [pref i,u (i+1),u i,pref (i+1),g (i+1),d i] db (by
        intro z hz; simp only [returnStep,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl
        · exact here
        · exact (h.sortU i lt).keep prior
        · exact (h.prefixGate i lt).elim.keep prior
        · exact (h.low i lt).keep prior
        · exact upper i (by omega))
    have back : Link mid (d i) (u i) := by simpa [Link,substPorts,lit] using goals [-6,3] (by decide)
    obtain ⟨out,rec,all⟩ := ih (prior.join step) (by omega)
      (fun j hj => (upper j (by omega)).keep step)
      (by simpa [substPorts,lit] using goals [1,3] (by decide))
    refine ⟨out,by simpa [Nat.mul_succ,Nat.add_comm] using step.join rec,?_⟩
    intro j hj
    by_cases e : j=i
    · subst j; exact back.keep rec
    · exact all j (by omega)

/-- Once the endpoint rank bounds for each real history are available and their
prefix OR covers the assignments, both rank scans together cost at most 7m.
Taking m=n+1 yields all n nonconstant rank comparisons. -/
theorem terminal_rank_scan {src : Array (Clause V)} {m u d g pref}
    (h : TermRanks src m u d g pref) (zero : pref 0 = ff) (covered : Available src [pref m]) :
    ∃ out, Segment src out (7*m) ∧ ∀ j<m, Link out (d j) (u j) := by
  obtain ⟨mid,r,upper⟩ := prefix_scan h (Segment.stay _ 0) m (by omega) (by
    unfold Link Available; left; exact ⟨ff,by simp,by simp [zero]⟩)
  have start : Available mid [pref m,u m] :=
    ready_mono (by intro l hl; simp at hl ⊢; tauto) (covered.keep r)
  obtain ⟨out,fin,done⟩ := reverse_scan h r m (by omega) upper start
  exact ⟨out,by convert r.join fin using 1; ring,done⟩

end ChainSinz
