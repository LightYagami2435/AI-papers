import ChainSinz.Traversal

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]

private def joinBranches : Template := ⟨[[3,-1,2],[4,-1,-2],[-3,5],[-4,5]],
  [(0,2,3),(1,3,4),(4,5,2)],[[-1,5]]⟩
private theorem joinBranches_ok : joinBranches.valid = true := by decide +kernel

/-- Binary forward histories, with the two clauses used in covering the parent. -/
inductive History (src : Array (Clause V)) : Bit V → Type
  | leaf (g) : History src g
  | fork {g a b} (s : Bit V) (leftGate : Available src [a,neg g,s])
      (rightGate : Available src [b,neg g,neg s]) (left : History src a)
      (right : History src b) : History src g

namespace History
variable {src : Array (Clause V)} {g : Bit V}

def leaves : {g : Bit V} → History src g → List (Bit V)
  | _,.leaf a => [a]
  | _,.fork _ _ _ l r => l.leaves ++ r.leaves

def forks : {g : Bit V} → History src g → Nat
  | _,.leaf _ => 0
  | _,.fork _ _ _ l r => l.forks+r.forks+1

/-- The caller may charge a cost to each leaf. Every internal case split
costs at most three additional strict resolutions. -/
theorem fold (h : History src g) (target : Bit V) (c : Nat)
    (db : Array (Clause V)) (prefixRun : Segment src db p)
    (leaf : ∀ a ∈ h.leaves, ∀ later t, Segment db later t →
      ∃ out, Segment later out c ∧ Link out a target) :
    ∃ out, Segment db out (c*h.leaves.length+3*h.forks) ∧ Link out g target := by
  induction h generalizing db p with
  | leaf g => simpa [leaves,forks] using leaf g (by simp [leaves]) db 0 (.stay _ _)
  | @fork g a b s ga gb left right ihA ihB =>
    obtain ⟨m₁,r₁,doneA⟩ := ihA db prefixRun (fun x hx => leaf x (by simp [leaves,hx]))
    obtain ⟨m₂,r₂,doneB⟩ := ihB m₁ (prefixRun.join r₁) (fun x hx later t seg =>
      leaf x (by simp [leaves,hx]) later _ (r₁.join seg))
    let both := r₁.join r₂
    obtain ⟨out,last,goals⟩ := usePorts joinBranches_ok [g,s,a,b,target] m₂ (by
      intro z hz; simp only [joinBranches,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ga.keep (prefixRun.join both)
      · exact gb.keep (prefixRun.join both)
      · exact doneA.keep r₂
      · exact doneB)
    refine ⟨out,?_,by simpa [Link,substPorts,lit] using goals [-1,5] (by decide)⟩
    convert both.join last using 1
    simp only [leaves,forks,List.length_append]
    change _ = _ + 3; ring

/-- A padded interval is excluded if each full history is already refuted or
excludes a signed selector in the current suffix. The survivor guard may be
reused from its parent. All needed suffix implications are passed explicitly. -/
theorem reject (h : History src (neg ff)) (guard : Bit V) (trail : List (Bit V))
    (evidence : ∀ a ∈ h.leaves, Available src [neg a] ∨
      ∃ s ∈ trail, Link src a (neg s))
    (db : Array (Clause V)) (prior : Segment src db p) (held : Trail db guard trail) :
    ∃ out, Segment db out (h.leaves.length+3*h.forks) ∧ Available out [neg guard] := by
  obtain ⟨out,run,ans⟩ := h.fold (neg guard) 1 db prior (by
    intro a ha later t step
    rcases evidence a ha with dead|⟨s,hs,incompatible⟩
    · refine ⟨later,.stay _ _,?_⟩
      exact ready_mono (by intro l hl; simp at hl ⊢; tauto)
        (dead.keep (prior.join step))
    · have contra := link_contra.mpr ((held s hs).keep step)
      exact link_step later (incompatible.keep (prior.join step)) contra)
  refine ⟨out,by simpa using run,?_⟩
  unfold Link Available at ans
  simpa [Available,neg_neg,Finset.insert_comm] using ans

end History
end ChainSinz
