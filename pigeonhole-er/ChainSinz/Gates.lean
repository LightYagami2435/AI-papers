import ChainSinz.InputBridge

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization
set_option maxHeartbeats 1200000
variable {V : Type} [DecidableEq V]

private theorem literal_clause {db : Array (Clause V)} {ls : List (Literal V)}
    (h : ls.toFinset ∈ db) : Available db (ls.map real) := by
  right; refine ⟨_,h,?_⟩; intro l hl
  exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hl,rfl⟩))

private theorem fresh_axioms {k : Nat} (t : Table V k) (input : List (Clause V)) (i : Fin k)
    {c : Clause (ExtVar V k)} (h : c ∈ [ {(.inr i,false),t.left i},
      {(.inr i,false),t.right i}, {(.inr i,true),neg (t.left i),neg (t.right i)} ]) :
    c ∈ axiomsFor input t := by
  simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_flatMap]
  exact Or.inr ⟨i,by simp,h⟩

/-- Every gate in the chosen topological table supplies the three physical
axioms required by the phase theorems, at zero resolution cost. -/
theorem tableAnd {k : Nat} (t : Table V k) (input : List (Clause V)) (i : Fin k) :
    AndGate (axiomsFor input t) (real (t.left i)) (real (t.right i)) (real (.inr i,true)) := by
  let x : ExtVar V k := .inr i
  have one := fresh_axioms t input i (c:={(x,false),t.left i}) (by simp [x])
  have two := fresh_axioms t input i (c:={(x,false),t.right i}) (by simp [x])
  have three := fresh_axioms t input i (c:={(x,true),neg (t.left i),neg (t.right i)}) (by simp [x])
  constructor
  · apply literal_clause (ls:=[(x,false),t.left i]); simpa using one
  · apply literal_clause (ls:=[(x,false),t.right i]); simpa using two
  · apply literal_clause (ls:=[(x,true),neg (t.left i),neg (t.right i)]); simpa using three

theorem reorder {db : Array (Clause V)} {as bs : List (Bit V)}
    (h : Available db as) (sub : ∀ l ∈ as, l ∈ bs) : Available db bs := by
  apply ready_mono _ h
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl|hh
  · exact Finset.mem_insert_self .. 
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (sub l (List.mem_toFinset.mp hh)))

theorem asOr {db : Array (Clause V)} {a b z : Bit V} (h : AndGate db (neg a) (neg b) (neg z)) :
    OrGate db a b z := by
  have l := h.left; have r := h.right; have all := h.intro
  simp only [neg_neg] at l r all
  constructor
  · exact reorder l (by intro x; simp [or_comm])
  · exact reorder r (by intro x; simp [or_comm])
  · exact all

private theorem taut {db : Array (Clause V)} {xs : List (Bit V)} (x : Bit V)
    (has : x = ff ∨ x ∈ xs) (other : neg x = ff ∨ neg x ∈ xs) : Available db xs := by
  left; exact ⟨x,by simpa using has,by simpa using other⟩

/-- All four simplifications allocate no gates and emit no resolutions. -/
theorem andFalse (db : Array (Clause V)) (b : Bit V) : AndGate db ff b ff :=
  ⟨link_self ..,taut ff (by simp) (by simp),taut ff (by simp) (by simp)⟩
theorem andTrue (db : Array (Clause V)) (b : Bit V) : AndGate db (neg ff) b b :=
  ⟨taut ff (by simp) (by simp),link_self ..,taut b (by simp) (by simp)⟩
theorem andSame (db : Array (Clause V)) (a : Bit V) : AndGate db a a a :=
  ⟨link_self ..,link_self ..,taut a (by simp) (by simp)⟩
theorem andOpposite (db : Array (Clause V)) (a : Bit V) : AndGate db a (neg a) ff :=
  ⟨taut ff (by simp) (by simp),taut ff (by simp) (by simp),
   taut a (by simp) (by simp)⟩

theorem andComm {db : Array (Clause V)} {a b z : Bit V} (h : AndGate db a b z) : AndGate db b a z := by
  exact ⟨h.right,h.left,reorder h.intro (by intro x; simp; tauto)⟩

end ChainSinz
