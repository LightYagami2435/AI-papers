import Mathlib
set_option linter.all false

/-!
# PHPER completed uniform resolution-count theorem — 28 November 2026

Joint Lean 4.29.0-rc6 verification with Mathlib succeeded, including the final
unconditional theorem PHPER.Finish.pairwisePHP_optimal_leading_coefficient.
Its only axiom dependencies are propext, Classical.choice, and Quot.sound.
This combined source includes the two final clause-ordering repairs.
Historical comments below describe earlier stages, not outstanding obligations.
The theorem counts exact binary resolutions, not the number of extension gates.
-/


/-! Module: Logic -/

/-!
# Clause semantics and exact binary resolution

Clauses are finite *sets* of signed literals. Removing the pivot and taking a
set union is the only resolution operation: no weakening, RUP, RAT, or hidden
multi-pivot inference is included. All clause-size conventions therefore agree
with the paper's set-of-literals convention.
-/

namespace PHPER

structure Lit where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev Clause := Finset Lit
abbrev CNF := List Clause
abbrev Valuation := Nat → Prop

def pos (v : Nat) : Lit := ⟨v, true⟩
def neg (v : Nat) : Lit := ⟨v, false⟩
def Lit.flip (l : Lit) : Lit := ⟨l.var, !l.positive⟩
def Lit.Holds (σ : Valuation) (l : Lit) : Prop :=
  if l.positive then σ l.var else ¬ σ l.var

def Clause.Sat (σ : Valuation) (C : Clause) : Prop :=
  ∃ l ∈ C, l.Holds σ

def CNF.Sat (σ : Valuation) (F : CNF) : Prop :=
  ∀ C ∈ F, C.Sat σ

def Unsat (F : CNF) : Prop := ¬ ∃ σ, F.Sat σ

def VarBound (F : CNF) (b : Nat) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.var < b

@[simp] theorem holds_pos (σ : Valuation) (v : Nat) :
    (pos v).Holds σ ↔ σ v := Iff.rfl
@[simp] theorem holds_neg (σ : Valuation) (v : Nat) :
    (neg v).Holds σ ↔ ¬ σ v := Iff.rfl
@[simp] theorem holds_flip (σ : Valuation) (l : Lit) :
    l.flip.Holds σ ↔ ¬ l.Holds σ := by
  classical
  rcases l with ⟨v, s⟩
  cases s <;> simp [Lit.Holds, Lit.flip]

@[simp] theorem pos_inj (u v : Nat) : pos u = pos v ↔ u = v := by
  simp [pos]
@[simp] theorem neg_inj (u v : Nat) : neg u = neg v ↔ u = v := by
  simp [neg]
@[simp] theorem pos_ne_neg (u v : Nat) : pos u ≠ neg v := by
  simp [pos, neg]
@[simp] theorem neg_ne_pos (u v : Nat) : neg u ≠ pos v := by
  simp [pos, neg]

@[simp] theorem sat_empty (σ : Valuation) :
    ¬ (∅ : Clause).Sat σ := by simp [Clause.Sat]
@[simp] theorem sat_insert (σ : Valuation) (l : Lit) (C : Clause) :
    (insert l C).Sat σ ↔ l.Holds σ ∨ C.Sat σ := by
  simp [Clause.Sat]
@[simp] theorem sat_singleton (σ : Valuation) (l : Lit) :
    ({l} : Clause).Sat σ ↔ l.Holds σ := by simp [Clause.Sat]
@[simp] theorem sat_union (σ : Valuation) (A B : Clause) :
    (A ∪ B).Sat σ ↔ A.Sat σ ∨ B.Sat σ := by
  simp [Clause.Sat, or_and_right, exists_or]
@[simp] theorem sat_nil (σ : Valuation) : CNF.Sat σ [] := by
  simp [CNF.Sat]
@[simp] theorem sat_cons (σ : Valuation) (C : Clause) (F : CNF) :
    CNF.Sat σ (C :: F) ↔ C.Sat σ ∧ F.Sat σ := by simp [CNF.Sat]
@[simp] theorem sat_append (σ : Valuation) (F G : CNF) :
    CNF.Sat σ (F ++ G) ↔ F.Sat σ ∧ G.Sat σ := by
  simp [CNF.Sat, or_imp, forall_and]

def resolvent (p : Nat) (A B : Clause) : Clause :=
  A.erase (pos p) ∪ B.erase (neg p)

def PivotOK (p : Nat) (A B : Clause) : Prop :=
  pos p ∈ A ∧ neg p ∈ B

/-- Soundness of the oriented exact binary resolvent. -/
theorem resolution_sound {σ : Valuation} {p : Nat} {A B : Clause}
    (hA : A.Sat σ) (hB : B.Sat σ) :
    (resolvent p A B).Sat σ := by
  classical
  by_cases hp : σ p
  · obtain ⟨l, hl, hv⟩ := hB
    have hn : l ≠ neg p := by
      intro he
      subst l
      exact hv hp
    exact ⟨l, Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hn, hl⟩)), hv⟩
  · obtain ⟨l, hl, hv⟩ := hA
    have hn : l ≠ pos p := by
      intro he
      subst l
      exact hp hv
    exact ⟨l, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hn, hl⟩)), hv⟩

/-- Exact resolution retains every nonpivot literal of either parent. -/
theorem left_nonpivot_survives {p : Nat} {A B : Clause} {l : Lit}
    (hl : l ∈ A) (hne : l ≠ pos p) : l ∈ resolvent p A B := by
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hl⟩))

/-- A clause's truth depends only on its occurring variables. -/
theorem clause_sat_congr {σ τ : Valuation} {C : Clause}
    (h : ∀ l ∈ C, σ l.var ↔ τ l.var) : C.Sat σ ↔ C.Sat τ := by
  classical
  have hh : ∀ l ∈ C, l.Holds σ ↔ l.Holds τ := by
    intro l hl
    have hv := h l hl
    rcases l with ⟨v, s⟩
    cases s <;> simp_all [Lit.Holds]
  constructor
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, (hh l hl).mp hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, (hh l hl).mpr hv⟩

/-- Updating one variable leaves all other variable values unchanged. -/
def update (σ : Valuation) (v : Nat) (b : Prop) : Valuation :=
  fun u => if u = v then b else σ u

@[simp] theorem update_self (σ : Valuation) (v : Nat) (b : Prop) :
    update σ v b v ↔ b := by simp [update]
@[simp] theorem update_other (σ : Valuation) (v u : Nat) (b : Prop)
    (h : u ≠ v) : update σ v b u ↔ σ u := by simp [update, h]

/-- Assignment preservation below a fresh variable. -/
theorem sat_update_of_bound {F : CNF} {σ : Valuation} {v b : Nat} {P : Prop}
    (hF : VarBound F b) (hb : b ≤ v) (hs : F.Sat σ) :
    F.Sat (update σ v P) := by
  intro C hC
  apply (clause_sat_congr (C := C) (σ := σ) (τ := update σ v P) ?_).mp (hs C hC)
  intro l hl
  have hne : l.var ≠ v := by have := hF C hC l hl; omega
  simp [update, hne]

end PHPER


/-! Module: Extension -/

/-! Fresh acyclic binary extensions and their conservativity. -/
namespace PHPER

inductive Op where
  | disj
  | conj
  deriving DecidableEq, Repr

structure Gate where
  op : Op
  out : Nat
  a : Lit
  b : Lit
  deriving DecidableEq, Repr

def Gate.meaning (g : Gate) (σ : Valuation) : Prop :=
  match g.op with
  | .disj => g.a.Holds σ ∨ g.b.Holds σ
  | .conj => g.a.Holds σ ∧ g.b.Holds σ

def Gate.clauses (g : Gate) : CNF :=
  match g.op with
  | .disj =>
      [ {g.a.flip, pos g.out}, {g.b.flip, pos g.out}, {g.a, g.b, neg g.out} ]
  | .conj =>
      [ {g.a, neg g.out}, {g.b, neg g.out}, {g.a.flip, g.b.flip, pos g.out} ]

/-- `next` is strictly above all previously available variables. -/
def Gate.FreshAt (g : Gate) (next : Nat) : Prop :=
  next ≤ g.out ∧ g.a.var < next ∧ g.b.var < next

def GatesWF : Nat → List Gate → Prop
  | _, [] => True
  | next, g :: gs => g.FreshAt next ∧ GatesWF (g.out + 1) gs

def allDefs (gs : List Gate) : CNF := gs.flatMap Gate.clauses

/-- The three clauses characterize the binary definition, including signed inputs. -/
theorem gate_clauses_iff (g : Gate) (σ : Valuation) :
    g.clauses.Sat σ ↔ (σ g.out ↔ g.meaning σ) := by
  classical
  cases h : g.op <;> simp [Gate.clauses, Gate.meaning, h] <;> tauto

/-- Satisfy a new gate by changing only its fresh output variable. -/
theorem gate_assignment_sat (g : Gate) (σ : Valuation) (next : Nat)
    (hf : g.FreshAt next) :
    g.clauses.Sat (update σ g.out (g.meaning σ)) := by
  classical
  rcases hf with ⟨hnext, ha, hb⟩
  have hna : g.a.var ≠ g.out := by omega
  have hnb : g.b.var ≠ g.out := by omega
  let τ := update σ g.out (g.meaning σ)
  apply (gate_clauses_iff g τ).mpr
  have hea : g.a.Holds τ ↔ g.a.Holds σ := by
    cases h : g.a.positive <;> simp [τ, Lit.Holds, h, hna]
  have heb : g.b.Holds τ ↔ g.b.Holds σ := by
    cases h : g.b.positive <;> simp [τ, Lit.Holds, h, hnb]
  have hout : τ g.out ↔ g.meaning σ := by simp [τ]
  rw [hout]
  cases h : g.op <;> simp only [Gate.meaning, h, hea, heb]

/-- All variables in a fresh gate's defining clauses are below its output plus one. -/
theorem gate_var_bound (g : Gate) (next : Nat) (hf : g.FreshAt next) :
    VarBound g.clauses (g.out + 1) := by
  rcases hf with ⟨ho, ha, hb⟩
  have ha' : g.a.var ≤ g.out := by omega
  have hb' : g.b.var ≤ g.out := by omega
  cases h : g.op <;>
    simp [VarBound, Gate.clauses, h, Lit.flip, pos, neg, ha', hb']

/-- Conservativity: definitional extensions cannot refute a satisfiable input. -/
theorem extension_conservative {gs : List Gate} {next : Nat} {F : CNF}
    (hf : VarBound F next) (hw : GatesWF next gs)
    (hs : ∃ σ, F.Sat σ) :
    ∃ τ, CNF.Sat τ (F ++ allDefs gs) := by
  classical
  induction gs generalizing next F with
  | nil => simpa [allDefs] using hs
  | cons g gs ih =>
      obtain ⟨σ, hσ⟩ := hs
      rcases hw with ⟨hg, hgs⟩
      let τ := update σ g.out (g.meaning σ)
      have hτF : F.Sat τ := sat_update_of_bound hf hg.1 hσ
      have hτg : g.clauses.Sat τ := gate_assignment_sat g σ next hg
      have hbound : VarBound (F ++ g.clauses) (g.out + 1) := by
        intro C hC l hl
        rcases List.mem_append.mp hC with hC | hC
        · have hv := hf C hC l hl
          have ho := hg.1
          omega
        · exact gate_var_bound g next hg C hC l hl
      obtain ⟨υ, hυ⟩ := ih hbound hgs ⟨τ, (sat_append _ _ _).mpr ⟨hτF, hτg⟩⟩
      exact ⟨υ, by simpa [allDefs, List.flatMap_cons, List.append_assoc] using hυ⟩

end PHPER


/-! Module: Trace -/

/-!
# Exact-resolution programs and an executable ER checker

Parents are stored as explicit clauses, not integer references. This makes the
semantic proof short and gives a simple independently checkable interchange
format. The importer dereferences the Python trace's IDs. Availability is still
checked against *earlier* clauses. Every conclusion is computed as an exact
resolvent; there is no field where an arbitrary conclusion can be asserted.

All fresh definitions are hoisted before the resolution program. This preserves
acyclic strict ER and the exact number of resolutions, but is not intended to
preserve extension-introduction time or peak clause space.
-/
namespace PHPER

structure Step where
  left : Clause
  right : Clause
  pivot : Nat
  deriving DecidableEq

def Step.conclusion (s : Step) : Clause := resolvent s.pivot s.left s.right

def Step.Valid (D : CNF) (s : Step) : Prop :=
  s.left ∈ D ∧ s.right ∈ D ∧ PivotOK s.pivot s.left s.right

inductive ValidSteps : CNF → List Step → Prop where
  | nil (D : CNF) : ValidSteps D []
  | cons {D : CNF} {s : Step} {ss : List Step}
      (head : s.Valid D) (tail : ValidSteps (s.conclusion :: D) ss) :
      ValidSteps D (s :: ss)

def run : CNF → List Step → CNF
  | D, [] => D
  | D, s :: ss => run (s.conclusion :: D) ss

/-- A resolution step is sound when both parents are available. -/
theorem step_sound {D : CNF} {s : Step} {σ : Valuation}
    (h : s.Valid D) (hs : D.Sat σ) : s.conclusion.Sat σ :=
  resolution_sound (hs s.left h.1) (hs s.right h.2.1)

theorem run_sound {D : CNF} {ss : List Step} {σ : Valuation}
    (h : ValidSteps D ss) (hs : D.Sat σ) : CNF.Sat σ (run D ss) := by
  induction h with
  | nil => exact hs
  | @cons D s ss hhead htail ih =>
      exact ih ((sat_cons _ _ _).mpr ⟨step_sound hhead hs, hs⟩)

theorem mem_run_of_mem {D : CNF} {ss : List Step} {C : Clause}
    (h : C ∈ D) : C ∈ run D ss := by
  induction ss generalizing D with
  | nil => exact h
  | cons s ss ih => exact ih (List.mem_cons_of_mem _ h)

@[simp] theorem run_append (D : CNF) (p q : List Step) :
    run D (p ++ q) = run (run D p) q := by
  induction p generalizing D with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem ValidSteps.append {D : CNF} {p q : List Step}
    (hp : ValidSteps D p) (hq : ValidSteps (run D p) q) :
    ValidSteps D (p ++ q) := by
  induction hp with
  | nil => exact hq
  | cons hhead htail ih => exact .cons hhead (ih hq)

/-- A proof-carrying ER refutation, with its exact resolution count exposed. -/
structure Refutation (F : CNF) where
  next : Nat
  gates : List Gate
  steps : List Step
  bounded : VarBound F next
  fresh : GatesWF next gates
  valid : ValidSteps (F ++ allDefs gates) steps
  empty : (∅ : Clause) ∈ run (F ++ allDefs gates) steps

def Refutation.resolutionCount {F : CNF} (π : Refutation F) : Nat := π.steps.length

def HasERWithin (F : CNF) (r : Nat) : Prop :=
  ∃ π : Refutation F, π.resolutionCount ≤ r

/-- The abstract ER proof system is semantically sound. -/
theorem Refutation.sound {F : CNF} (π : Refutation F) : Unsat F := by
  intro hs
  obtain ⟨σ, hσ⟩ := extension_conservative π.bounded π.fresh hs
  exact sat_empty σ (run_sound π.valid hσ ∅ π.empty)

/-- Fully executable syntactic checks; no truth-table SAT oracle is used. -/
def checkStep (D : CNF) (s : Step) : Bool :=
  decide (s.left ∈ D ∧ s.right ∈ D ∧ pos s.pivot ∈ s.left ∧ neg s.pivot ∈ s.right)

def checkSteps : CNF → List Step → Bool
  | _, [] => true
  | D, s :: ss => checkStep D s && checkSteps (s.conclusion :: D) ss

def checkBound (F : CNF) (next : Nat) : Bool :=
  F.all (fun C => decide (∀ l ∈ C, l.var < next))

def checkGates : Nat → List Gate → Bool
  | _, [] => true
  | next, g :: gs =>
      decide (next ≤ g.out ∧ g.a.var < next ∧ g.b.var < next) &&
      checkGates (g.out + 1) gs

def checkER (F : CNF) (next : Nat) (gs : List Gate) (ss : List Step) : Bool :=
  checkBound F next && checkGates next gs &&
  checkSteps (F ++ allDefs gs) ss &&
  decide ((∅ : Clause) ∈ run (F ++ allDefs gs) ss)

theorem checkStep_iff (D : CNF) (s : Step) :
    checkStep D s = true ↔ s.Valid D := by
  simp [checkStep, Step.Valid, PivotOK]

theorem checkSteps_sound {D : CNF} {ss : List Step}
    (h : checkSteps D ss = true) : ValidSteps D ss := by
  induction ss generalizing D with
  | nil => exact .nil D
  | cons s ss ih =>
      simp only [checkSteps, Bool.and_eq_true] at h
      exact .cons ((checkStep_iff D s).mp h.1) (ih h.2)

theorem checkBound_iff (F : CNF) (next : Nat) :
    checkBound F next = true ↔ VarBound F next := by
  simp [checkBound, VarBound, List.all_eq_true]

theorem checkGates_sound {next : Nat} {gs : List Gate}
    (h : checkGates next gs = true) : GatesWF next gs := by
  induction gs generalizing next with
  | nil => trivial
  | cons g gs ih =>
      simp only [checkGates, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, ih h.2⟩

/-- Accepted finite certificates produce actual proof objects, not just UNSAT. -/
theorem checkER_has_refutation {F : CNF} {next : Nat} {gs : List Gate}
    {ss : List Step} (h : checkER F next gs ss = true) :
    ∃ π : Refutation F, π.steps = ss ∧ π.gates = gs := by
  simp only [checkER, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb : checkBound F next = true := by tauto
  have hg : checkGates next gs = true := by tauto
  have hs : checkSteps (F ++ allDefs gs) ss = true := by tauto
  have he : (∅ : Clause) ∈ run (F ++ allDefs gs) ss := by tauto
  exact ⟨⟨next, gs, ss, (checkBound_iff F next).mp hb,
    checkGates_sound hg, checkSteps_sound hs, he⟩, rfl, rfl⟩

theorem checkER_sound {F : CNF} {next : Nat} {gs : List Gate}
    {ss : List Step} (h : checkER F next gs ss = true) : Unsat F := by
  obtain ⟨π, _, _⟩ := checkER_has_refutation h
  exact π.sound

theorem checkER_resolution_bound {F : CNF} {next : Nat} {gs : List Gate}
    {ss : List Step} (h : checkER F next gs ss = true) :
    HasERWithin F ss.length := by
  obtain ⟨π, hs, _⟩ := checkER_has_refutation h
  exact ⟨π, by simp [Refutation.resolutionCount, hs]⟩

end PHPER

namespace PHPER
theorem Step.Valid.mono {D E : CNF} {s : Step}
    (h : s.Valid D) (hm : ∀ C ∈ D, C ∈ E) : s.Valid E :=
  ⟨hm _ h.1, hm _ h.2.1, h.2.2⟩

/-- A list of individually available inferences is a valid sequential program. -/
theorem validSteps_of_initial_parents {D : CNF} {ss : List Step}
    (h : ∀ s ∈ ss, s.Valid D) : ValidSteps D ss := by
  induction ss generalizing D with
  | nil => exact .nil D
  | cons s ss ih =>
      apply ValidSteps.cons (h s (by simp))
      apply ih
      intro t ht
      exact (h t (by simp [ht])).mono (by intro C hC; exact List.mem_cons_of_mem _ hC)

theorem run_mono {D E : CNF} {ss : List Step}
    (h : ∀ C ∈ D, C ∈ E) : ∀ C ∈ run D ss, C ∈ run E ss := by
  induction ss generalizing D E with
  | nil => exact h
  | cons s ss ih =>
      apply ih
      intro C hC
      simp only [List.mem_cons] at hC ⊢
      exact hC.elim Or.inl (fun hc => Or.inr (h C hc))

theorem ValidSteps.mono {D E : CNF} {ss : List Step}
    (hp : ValidSteps D ss) (h : ∀ C ∈ D, C ∈ E) : ValidSteps E ss := by
  induction hp generalizing E with
  | nil => exact .nil E
  | @cons D s ss hs ht ih =>
      apply ValidSteps.cons (hs.mono h)
      apply ih
      intro C hC
      simp only [List.mem_cons] at hC ⊢
      exact hC.elim Or.inl (fun hc => Or.inr (h C hc))

theorem length_flatMap_constant {α β : Type} (xs : List α)
    (f : α → List β) (k : Nat) (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]
      ring

end PHPER


/-! Module: Support -/

/-!
# Uniform exact-resolution support macros

There are two genuine syntactic programs here, not semantic entailment oracles:
1. extend a reusable OR support in one resolution per new original variable;
2. consume a support with one resolution per collision clause.

Their lengths are exact. A caller can share the supports because the programs
are sequential DAG-style traces, rather than trees with duplicated subproofs.
-/
namespace PHPER

/-- Positive `xs` literals and a set of fixed negative literals. -/
def mixed (xs : List Nat) (N : Finset Nat) : Clause :=
  xs.toFinset.image pos ∪ N.image neg

@[simp] theorem pos_mem_mixed (v : Nat) (xs : List Nat) (N : Finset Nat) :
    pos v ∈ mixed xs N ↔ v ∈ xs := by
  simp [mixed, Finset.mem_image]
@[simp] theorem neg_mem_mixed (v : Nat) (xs : List Nat) (N : Finset Nat) :
    neg v ∈ mixed xs N ↔ v ∈ N := by
  simp [mixed, Finset.mem_image]

/-- One hole-collision input axiom. -/
def collision (p q : Nat) : Clause := {neg p, neg q}

/-- The next draining inference uses precisely one collision clause. -/
def drainStep (x : Nat) (xs : List Nat) (N : Finset Nat) (q : Nat) : Step :=
  ⟨mixed (x :: xs) N, collision x q, x⟩

theorem drainStep_conclusion {x q : Nat} {xs : List Nat} {N : Finset Nat}
    (hx : x ∉ xs) (hq : x ≠ q) :
    (drainStep x xs N q).conclusion = mixed xs (insert q N) := by
  ext l
  rcases l with ⟨v, s⟩
  cases s <;>
    simp [drainStep, Step.conclusion, resolvent, mixed, collision, pos, neg,
      Finset.mem_image] <;> aesop

def drainSteps : List Nat → Finset Nat → Nat → List Step
  | [], _, _ => []
  | x :: xs, N, q =>
      drainStep x xs N q :: drainSteps xs (insert q N) q

@[simp] theorem drainSteps_length (xs : List Nat) (N : Finset Nat) (q : Nat) :
    (drainSteps xs N q).length = xs.length := by
  induction xs generalizing N with
  | nil => rfl
  | cons x xs ih => simp [drainSteps, ih]

/-- A support of length `xs.length` is drained in exactly that many resolutions. -/
theorem drainSteps_valid {xs : List Nat} {N : Finset Nat} {q : Nat} {D : CNF}
    (hn : xs.Nodup) (hq : q ∉ xs) (hs : mixed xs N ∈ D)
    (hc : ∀ x ∈ xs, collision x q ∈ D) :
    ValidSteps D (drainSteps xs N q) := by
  induction xs generalizing N D with
  | nil => exact .nil D
  | cons x xs ih =>
      rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
      have hxq : x ≠ q := by intro he; subst x; exact hq (by simp)
      have hqxs : q ∉ xs := by intro h; exact hq (by simp [h])
      have hr := drainStep_conclusion (N := N) hx hxq
      apply ValidSteps.cons
      · refine ⟨hs, hc x (by simp), ?_, ?_⟩
        · simp [drainStep]
        · simp [drainStep, collision]
      · apply ih hxs hqxs
        · rw [← hr]
          exact List.mem_cons_self
        · intro z hz
          exact List.mem_cons_of_mem _ (hc z (by simp [hz]))

/-- The actual binary no-reuse conclusion, for nonempty supports. -/
theorem drainSteps_result {xs : List Nat} {N : Finset Nat} {q : Nat} {D : CNF}
    (hn : xs.Nodup) (hq : q ∉ xs) (hne : xs ≠ []) :
    mixed [] (insert q N) ∈ run D (drainSteps xs N q) := by
  induction xs generalizing N D with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
      have hxq : x ≠ q := by intro he; subst x; exact hq (by simp)
      have hqxs : q ∉ xs := by intro h; exact hq (by simp [h])
      have hr := drainStep_conclusion (N := N) hx hxq
      cases xs with
      | nil => simp [drainSteps, run, hr]
      | cons y ys =>
          have h := ih hxs hqxs (by simp) (N := insert q N)
            (D := (drainStep x (y :: ys) N q).conclusion :: D)
          simpa [drainSteps, run] using h

/-- A support's compact negative head names the OR of its positive leaves. -/
def supportClause (A : Finset Nat) (o : Nat) : Clause := A.image pos ∪ {neg o}

def reverseOR (old x fresh : Nat) : Clause := {pos old, pos x, neg fresh}

def supportStep (A : Finset Nat) (old x fresh : Nat) : Step :=
  ⟨reverseOR old x fresh, supportClause A old, old⟩

theorem supportStep_conclusion {A : Finset Nat} {old x fresh : Nat}
    (hx : x ≠ old) :
    (supportStep A old x fresh).conclusion = supportClause (insert x A) fresh := by
  ext l
  rcases l with ⟨v, s⟩
  cases s <;>
    simp [supportStep, Step.conclusion, resolvent, supportClause, reverseOR,
      Finset.mem_image, pos, neg] <;> aesop

/-- Each update contains `(new original variable, new OR-output variable)`. -/
def supportSteps : Finset Nat → Nat → List (Nat × Nat) → List Step
  | _, _, [] => []
  | A, old, (x, fresh) :: more =>
      supportStep A old x fresh :: supportSteps (insert x A) fresh more

def supportAxioms : Nat → List (Nat × Nat) → CNF
  | _, [] => []
  | old, (x, fresh) :: more => reverseOR old x fresh :: supportAxioms fresh more

def SupportSeparated : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | old, (x, fresh) :: more => x ≠ old ∧ SupportSeparated fresh more

/-- All generated supports, including the initial one. -/
def supportOutputs : Finset Nat → Nat → List (Nat × Nat) → CNF
  | A, old, [] => [supportClause A old]
  | A, old, (x, fresh) :: more =>
      supportClause A old :: supportOutputs (insert x A) fresh more

@[simp] theorem supportSteps_length (A : Finset Nat) (old : Nat)
    (updates : List (Nat × Nat)) :
    (supportSteps A old updates).length = updates.length := by
  induction updates generalizing A old with
  | nil => rfl
  | cons u us ih => rcases u with ⟨x, fresh⟩; simp [supportSteps, ih]

theorem supportSteps_valid {A : Finset Nat} {old : Nat}
    {updates : List (Nat × Nat)} {D : CNF}
    (hsep : SupportSeparated old updates)
    (hs : supportClause A old ∈ D)
    (ha : ∀ C ∈ supportAxioms old updates, C ∈ D) :
    ValidSteps D (supportSteps A old updates) := by
  induction updates generalizing A old D with
  | nil => exact .nil D
  | cons u us ih =>
      rcases u with ⟨x, fresh⟩
      rcases hsep with ⟨hx, hrest⟩
      have hr := supportStep_conclusion (A := A) (fresh := fresh) hx
      apply ValidSteps.cons
      · refine ⟨ha _ (by simp [supportAxioms, supportStep]), hs, ?_, ?_⟩
        · simp [supportStep, reverseOR]
        · simp [supportStep, supportClause]
      · apply ih hrest
        · rw [← hr]
          exact List.mem_cons_self
        · intro C hC
          exact List.mem_cons_of_mem _ (ha C (by simp [supportAxioms, hC]))

/-- The intermediate supports really remain available for later reuse. -/
theorem supportOutputs_available {A : Finset Nat} {old : Nat}
    {updates : List (Nat × Nat)} {D : CNF}
    (hsep : SupportSeparated old updates) (hs : supportClause A old ∈ D) :
    ∀ C ∈ supportOutputs A old updates, C ∈ run D (supportSteps A old updates) := by
  induction updates generalizing A old D with
  | nil => simpa [supportOutputs, supportSteps, run] using hs
  | cons u us ih =>
      rcases u with ⟨x, fresh⟩
      rcases hsep with ⟨hx, hrest⟩
      have hr := supportStep_conclusion (A := A) (fresh := fresh) hx
      intro C hC
      simp only [supportOutputs, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact mem_run_of_mem hs
      · apply ih hrest ?_ C hC
        rw [← hr]
        exact List.mem_cons_self

end PHPER


/-! Module: Arithmetic -/

/-!
# Arithmetic metatheorems used to justify local clausal entailments

These theorems are *not* treated as ER inference rules. To obtain the claimed
proof-complexity bound, their particular bounded-width circuit CNFs must still
be connected to a verified, costed resolution compiler. This module isolates
the numerical part, including the otherwise easy-to-miss overflow term.
-/
namespace PHPER

/-- Integer value of a Boolean wire. -/
def bit (b : Bool) : Nat := if b then 1 else 0

def halfAdder (a b : Bool) : Bool × Bool :=
  let q := a || b
  let p := a && b
  (q && !p, p)

def fullAdder (a b c : Bool) : Bool × Bool :=
  let u := halfAdder a b
  let v := halfAdder u.1 c
  (v.1, u.2 || v.2)

theorem halfAdder_value (a b : Bool) :
    bit a + bit b = bit (halfAdder a b).1 + 2 * bit (halfAdder a b).2 := by
  cases a <;> cases b <;> decide

theorem fullAdder_value (a b c : Bool) :
    bit a + bit b + bit c = bit (fullAdder a b c).1 + 2 * bit (fullAdder a b c).2 := by
  cases a <;> cases b <;> cases c <;> decide

def value : List Bool → Nat
  | [] => 0
  | a :: as => bit a + 2 * value as

def increment : List Bool → Bool → List Bool × Bool
  | [], e => ([], e)
  | a :: as, e =>
      let hc := halfAdder a e
      let tail := increment as hc.2
      (hc.1 :: tail.1, tail.2)

@[simp] theorem increment_length (as : List Bool) (e : Bool) :
    (increment as e).1.length = as.length := by
  induction as generalizing e with
  | nil => rfl
  | cons a as ih => simp [increment, ih]

/-- Exact unsigned increment semantics, retaining the final carry. -/
theorem increment_value (as : List Bool) (e : Bool) :
    value as + bit e =
      value (increment as e).1 + 2 ^ as.length * bit (increment as e).2 := by
  induction as generalizing e with
  | nil => simp [increment, value]
  | cons a as ih =>
      have hh := halfAdder_value a e
      have ht := ih (halfAdder a e).2
      simp only [increment, value, List.length_cons, pow_succ]
      nlinarith

/-- Fixed-width ripple addition; the list pairs are aligned bit positions. -/
def addPairs : List (Bool × Bool) → Bool → List Bool × Bool
  | [], c => ([], c)
  | (a, b) :: ps, c =>
      let sc := fullAdder a b c
      let tail := addPairs ps sc.2
      (sc.1 :: tail.1, tail.2)

@[simp] theorem addPairs_length (ps : List (Bool × Bool)) (c : Bool) :
    (addPairs ps c).1.length = ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a, b⟩; simp [addPairs, ih]

theorem addPairs_value (ps : List (Bool × Bool)) (c : Bool) :
    value (ps.map Prod.fst) + value (ps.map Prod.snd) + bit c =
      value (addPairs ps c).1 + 2 ^ ps.length * bit (addPairs ps c).2 := by
  induction ps generalizing c with
  | nil => simp [value, addPairs]
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      have hh := fullAdder_value a b c
      have ht := ih (fullAdder a b c).2
      simp only [List.map_cons, value, addPairs, List.length_cons, pow_succ]
      nlinarith

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem value_lt_pow (as : List Bool) : value as < 2 ^ as.length := by
  induction as with
  | nil => simp [value]
  | cons a as ih =>
      have hb := bit_le_one a
      simp only [value, List.length_cons, pow_succ]
      nlinarith

/-- Equal-length binary words with equal values have equal bits. -/
theorem value_injective {as bs : List Bool} (hlen : as.length = bs.length)
    (hv : value as = value bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
      have : bs = [] := by cases bs <;> simp_all
      exact this.symm
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
          have ht : as.length = bs.length := by simpa using hlen
          have hab : a = b := by
            cases a <;> cases b <;> simp [value, bit] at hv ⊢ <;> omega
          subst b
          have hv' : value as = value bs := by simp only [value] at hv; omega
          exact congrArg (List.cons a) (ih ht hv')

/-- The two child flags of a selector are disjoint and sum to their parent. -/
theorem selector_value (parent leftNonempty : Bool) :
    bit parent = bit (parent && leftNonempty) + bit (parent && !leftNonempty) := by
  cases parent <;> cases leftNonempty <;> decide

/-- The overflow-aware interface actually implies equality of natural numbers. -/
theorem increment_interface_exact {old new : List Bool} {e : Bool}
    (hbits : new = (increment old e).1)
    (hoverflow : (increment old e).2 = false) :
    value new = value old + bit e := by
  have h := increment_value old e
  rw [hoverflow] at h
  simpa [bit, hbits] using h.symm

/-- Internal-node numerical induction. No modular arithmetic is used. -/
theorem parent_transition
    (oldL oldR newL newR oldParent newParent flagL flagR flagParent : Nat)
    (hOld : oldParent = oldL + oldR)
    (hNew : newParent = newL + newR)
    (hL : newL = oldL + flagL)
    (hR : newR = oldR + flagR)
    (hFlags : flagParent = flagL + flagR) :
    newParent = oldParent + flagParent := by omega

theorem capacity_step (a b ma mb : Nat) (ha : a ≤ ma) (hb : b ≤ mb) :
    a + b ≤ ma + mb := by omega

theorem final_count_contradiction (n count : Nat)
    (hcount : count = n + 1) (hcapacity : count ≤ n) : False := by omega

end PHPER


/-! Module: BalancedCost -/

/-!
# The quadratic summation for a padded perfect tree

The Python generator uses recursively halved trees. For a first uniform Lean
proof it is simpler to pad n holes to 2^h leaves, with n ≤ 2^h < 2n, setting
extra leaves to false. This only changes a universal quadratic constant.
A node of height j has width j+1 and work weight (j+2)^2.
-/
namespace PHPER

def perfectWork : Nat → Nat
  | 0 => 4
  | h + 1 => 2 * perfectWork h + (h + 3) ^ 2

/-- Exact closed form, written without truncated subtraction. -/
theorem perfectWork_exact (h : Nat) :
    perfectWork h + h ^ 2 + 8 * h + 18 = 22 * 2 ^ h := by
  induction h with
  | zero => norm_num [perfectWork]
  | succ h ih =>
      simp only [perfectWork, pow_succ]
      nlinarith

theorem perfectWork_bound (h : Nat) : perfectWork h ≤ 22 * 2 ^ h := by
  have he := perfectWork_exact h
  omega

private theorem linear_le_power (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      nlinarith

/-- A power-of-two padding with less than a factor-two increase. -/
theorem exists_power_padding (n : Nat) (hn : 1 ≤ n) :
    ∃ h : Nat, n ≤ 2 ^ h ∧ 2 ^ h < 2 * n := by
  classical
  have hex : ∃ h : Nat, n ≤ 2 ^ h := ⟨n, by have := linear_le_power n; omega⟩
  let h := Nat.find hex
  have hu : n ≤ 2 ^ h := Nat.find_spec hex
  refine ⟨h, hu, ?_⟩
  cases he : h with
  | zero => simp only [he, pow_zero]; omega
  | succ k =>
      have hk : 2 ^ k < n := by
        by_contra hnot
        have hnk : n ≤ 2 ^ k := by omega
        have hmin : h ≤ k := Nat.find_min' hex hnk
        omega
      rw [pow_succ]
      nlinarith

/-- A fully explicit replacement for the paper's 40n unpadded-tree estimate. -/
theorem padded_tree_work_bound (n : Nat) (hn : 1 ≤ n) :
    ∃ h : Nat, n ≤ 2 ^ h ∧ perfectWork h ≤ 44 * n := by
  obtain ⟨h, hlo, hhi⟩ := exists_power_padding n hn
  refine ⟨h, hlo, ?_⟩
  have hw := perfectWork_bound h
  nlinarith

/-- If a nodewise compiler costs at most A times the square-width weight,
then n+1 stages cost at most 88 A n² resolutions. The clausal compiler must
separately establish the hypothesis represented by this numeric budget. -/
theorem padded_all_stages_budget (n A work : Nat)
    (hn : 1 ≤ n) (hw : work ≤ 44 * n) :
    (n + 1) * (A * work) ≤ 88 * A * n ^ 2 := by
  have hmul := Nat.mul_le_mul_left ((n + 1) * A) hw
  have hn' : n + 1 ≤ 2 * n := by omega
  have hmul' := Nat.mul_le_mul_right (44 * A * n) hn'
  nlinarith

end PHPER


/-! Module: CompilerGoals -/

/-!
# Explicit missing uniform compiler statement

This module defines the main unfinished obligation without asserting it as an
axiom. A proof of this statement, plus concrete decomposition witnesses and the
circuit-CNF semantic linkage, is required for the uniform O(n²) core.
-/
namespace PHPER

/-- A variable-path decomposition: clauses fit in bags and each variable's bags
form an interval. This is the primal-graph convention relevant to elimination. -/
structure StripWitness (F : CNF) (bagBound positions : Nat) where
  bags : Fin positions → Finset Nat
  size : ∀ i, (bags i).card ≤ bagBound
  covers : ∀ C ∈ F, ∃ i, ∀ l ∈ C, l.var ∈ bags i
  interval : ∀ (v : Nat) (i j k : Fin positions),
    i ≤ j → j ≤ k → v ∈ bags i → v ∈ bags k → v ∈ bags j

def NonTautological (C : Clause) : Prop := ∀ l ∈ C, l.flip ∉ C

def Entails (F : CNF) (C : Clause) : Prop := ∀ σ, F.Sat σ → C.Sat σ

structure ResolutionDerivation (F : CNF) (C : Clause) where
  steps : List Step
  valid : ValidSteps F steps
  output : C ∈ run F steps

/-- The required result returns a *subclause*, not a weakening of a consequence.
It requires an actual sequence of exact resolution inferences and counts them. -/
def BoundedStripCompiler : Prop :=
  ∀ b : Nat, ∃ K : Nat,
    ∀ (F : CNF) (target : Clause) (w : Nat),
      NonTautological target → target.card ≤ 2 →
      StripWitness F b w → Entails F target →
      ∃ C : Clause, C ⊆ target ∧
        ∃ π : ResolutionDerivation F C, π.steps.length ≤ K * (w + 1)

end PHPER


/-! Module: CompilerPrimitives -/

/-!
# Finite-set Davis--Putnam elimination with an explicit resolution program

Source proof scripts: NOT kernel checked in the authoring environment.
The active search database is a finite set; the proof database is the existing
append-only list. Deleting tautologies and deduplicating the SEARCH database
never introduces a proof inference. All newly asserted clauses are exact
binary resolvents of two clauses already in the proof database.
-/
namespace PHPER
namespace StripCompiler

noncomputable section
open scoped Classical

abbrev DB := Finset Clause

def vars (C : Clause) : Finset Nat := C.image Lit.var

def supported (C : Clause) (V : Finset Nat) : Prop := vars C ⊆ V

def Normal (A : DB) : Prop := ∀ C ∈ A, NonTautological C

def Sat (A : DB) (σ : Valuation) : Prop := ∀ C ∈ A, C.Sat σ

def EntailsDB (A : DB) (C : Clause) : Prop := ∀ σ, Sat A σ → C.Sat σ

def Available (A : DB) (D : CNF) : Prop := ∀ C ∈ A, C ∈ D

@[simp] theorem mem_vars {C : Clause} {v : Nat} :
    v ∈ vars C ↔ ∃ l ∈ C, l.var = v := by
  simp [vars]

@[simp] theorem flip_pos (v : Nat) : (pos v).flip = neg v := rfl
@[simp] theorem flip_neg (v : Nat) : (neg v).flip = pos v := rfl
@[simp] theorem flip_flip (l : Lit) : l.flip.flip = l := by
  cases l with | mk v s => cases s <;> rfl

 theorem lit_of_var {l : Lit} {v : Nat} (h : l.var = v) :
    l = pos v ∨ l = neg v := by
  rcases l with ⟨u, s⟩
  dsimp at h
  subst u
  cases s <;> simp [pos, neg]

 theorem same_var {l k : Lit} (h : l.var = k.var) :
    l = k ∨ l = k.flip := by
  rcases l with ⟨u, a⟩
  rcases k with ⟨v, b⟩
  dsimp at h
  subst u
  cases a <;> cases b <;> simp [Lit.flip]

 theorem tautology_sat {C : Clause} (h : ¬ NonTautological C)
    (σ : Valuation) : C.Sat σ := by
  classical
  simp only [NonTautological, not_forall, Classical.not_imp, not_not] at h
  obtain ⟨l, hl, hf⟩ := h
  by_cases hv : l.Holds σ
  · exact ⟨l, hl, hv⟩
  · exact ⟨l.flip, hf, (holds_flip σ l).mpr hv⟩

 theorem sat_of_subset {C D : Clause} {σ : Valuation}
    (h : C ⊆ D) (hs : C.Sat σ) : D.Sat σ := by
  obtain ⟨l, hl, hv⟩ := hs
  exact ⟨l, h hl, hv⟩

 theorem normal_subset {C D : Clause} (hD : NonTautological D)
    (hCD : C ⊆ D) : NonTautological C := by
  intro l hl hf
  exact hD l (hCD hl) (hCD hf)

 theorem normal_no_opposite {C : Clause} {p : Nat}
    (h : NonTautological C) :
    (pos p ∈ C → neg p ∉ C) ∧ (neg p ∈ C → pos p ∉ C) := by
  constructor
  · intro hp; simpa using h (pos p) hp
  · intro hn; simpa using h (neg p) hn

 theorem erase_pos_free {C : Clause} {p : Nat}
    (hn : NonTautological C) (hp : pos p ∈ C) :
    p ∉ vars (C.erase (pos p)) := by
  intro hv0
  obtain ⟨l, hl, hv⟩ := mem_vars.mp hv0
  rcases lit_of_var hv with rfl | rfl
  · exact (Finset.mem_erase.mp hl).1 rfl
  · exact (normal_no_opposite hn).1 hp (Finset.mem_erase.mp hl).2

 theorem erase_neg_free {C : Clause} {p : Nat}
    (hn : NonTautological C) (hp : neg p ∈ C) :
    p ∉ vars (C.erase (neg p)) := by
  intro hv0
  obtain ⟨l, hl, hv⟩ := mem_vars.mp hv0
  rcases lit_of_var hv with rfl | rfl
  · exact (normal_no_opposite hn).2 hp (Finset.mem_erase.mp hl).2
  · exact (Finset.mem_erase.mp hl).1 rfl

 theorem sat_update_free {C : Clause} {p : Nat} (h : p ∉ vars C)
    (σ : Valuation) (b : Prop) :
    C.Sat (update σ p b) ↔ C.Sat σ := by
  apply clause_sat_congr
  intro l hl
  have hne : l.var ≠ p := by
    intro he
    exact h (mem_vars.mpr ⟨l, hl, he⟩)
  simp [update, hne]

 def clean (F : CNF) : DB := F.toFinset.filter NonTautological

 theorem clean_normal (F : CNF) : Normal (clean F) := by
  intro C hC
  exact (Finset.mem_filter.mp hC).2

 theorem clean_available (F : CNF) : Available (clean F) F := by
  intro C hC
  exact List.mem_toFinset.mp (Finset.mem_filter.mp hC).1

 theorem clean_sat (F : CNF) (σ : Valuation) :
    Sat (clean F) σ ↔ F.Sat σ := by
  classical
  constructor
  · intro h C hC
    by_cases hn : NonTautological C
    · exact h C (by simp [clean, hC, hn])
    · exact tautology_sat hn σ
  · intro h C hC
    exact h C (clean_available F C hC)

 def positive (A : DB) (p : Nat) : DB := A.filter (fun C => pos p ∈ C)
 def negative (A : DB) (p : Nat) : DB := A.filter (fun C => neg p ∈ C)
 def neutral (A : DB) (p : Nat) : DB :=
    A.filter (fun C => pos p ∉ C ∧ neg p ∉ C)

 def pairs (A : DB) (p : Nat) : Finset (Clause × Clause) :=
    ((positive A p).product (negative A p)).filter
      (fun z => NonTautological (resolvent p z.1 z.2))

 def emit (A : DB) (p : Nat) : List Step :=
    (pairs A p).toList.map (fun z => ⟨z.1, z.2, p⟩)

 def eliminate (A : DB) (p : Nat) : DB :=
    neutral A p ∪ (pairs A p).image (fun z => resolvent p z.1 z.2)

 theorem pair_parents {A : DB} {p : Nat} {z : Clause × Clause}
    (hz : z ∈ pairs A p) :
    z.1 ∈ A ∧ z.2 ∈ A ∧ PivotOK p z.1 z.2 ∧
      NonTautological (resolvent p z.1 z.2) := by
  have h := Finset.mem_filter.mp hz
  have hp := Finset.mem_product.mp h.1
  have h1 := Finset.mem_filter.mp hp.1
  have h2 := Finset.mem_filter.mp hp.2
  exact ⟨h1.1, h2.1, ⟨h1.2, h2.2⟩, h.2⟩

 theorem emit_valid {A : DB} {D : CNF} {p : Nat}
    (h : Available A D) : ValidSteps D (emit A p) := by
  apply validSteps_of_initial_parents
  intro s hs
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
  have hp := pair_parents (Finset.mem_toList.mp hz)
  exact ⟨h _ hp.1, h _ hp.2.1, hp.2.2.1⟩

 theorem conclusion_mem_run {D : CNF} {ss : List Step} {s : Step}
    (hs : s ∈ ss) : s.conclusion ∈ run D ss := by
  induction ss generalizing D with
  | nil => simp at hs
  | cons t ts ih =>
      rcases List.mem_cons.mp hs with he | ht
      · subst s
        exact mem_run_of_mem (D := t.conclusion :: D) (ss := ts) (by simp)
      · exact ih ht

 theorem eliminate_available {A : DB} {D : CNF} {p : Nat}
    (h : Available A D) : Available (eliminate A p) (run D (emit A p)) := by
  intro C hC
  rcases Finset.mem_union.mp hC with hC | hC
  · exact mem_run_of_mem (h C (Finset.mem_filter.mp hC).1)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC
    exact conclusion_mem_run (s := ⟨z.1, z.2, p⟩) (ss := emit A p) (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩)

 theorem eliminate_normal {A : DB} {p : Nat} (h : Normal A) :
    Normal (eliminate A p) := by
  intro C hC
  rcases Finset.mem_union.mp hC with hC | hC
  · exact h C (Finset.mem_filter.mp hC).1
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC
    exact (pair_parents hz).2.2.2

 theorem resolvent_free {A B : Clause} {p : Nat}
    (hA : NonTautological A) (hB : NonTautological B)
    (hp : PivotOK p A B) : p ∉ vars (resolvent p A B) := by
  intro hv
  obtain ⟨l, hl, he⟩ := mem_vars.mp hv
  rcases Finset.mem_union.mp hl with hl | hl
  · exact erase_pos_free hA hp.1 (mem_vars.mpr ⟨l, hl, he⟩)
  · exact erase_neg_free hB hp.2 (mem_vars.mpr ⟨l, hl, he⟩)

 theorem eliminate_free {A : DB} {p : Nat} (h : Normal A) :
    ∀ C ∈ eliminate A p, p ∉ vars C := by
  intro C hC
  rcases Finset.mem_union.mp hC with hC | hC
  · rcases Finset.mem_filter.mp hC with ⟨_, hp, hn⟩
    intro hv0
    obtain ⟨l, hl, hv⟩ := mem_vars.mp hv0
    rcases lit_of_var hv with rfl | rfl
    · exact hp hl
    · exact hn hl
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC
    have hp := pair_parents hz
    exact resolvent_free (h _ hp.1) (h _ hp.2.1) hp.2.2.1

 theorem resolvent_supported {A B : Clause} {p : Nat} {V : Finset Nat}
    (hA : supported A V) (hB : supported B V) :
    supported (resolvent p A B) V := by
  intro v hv
  obtain ⟨l, hl, rfl⟩ := mem_vars.mp hv
  rcases Finset.mem_union.mp hl with hl | hl
  · exact hA (mem_vars.mpr ⟨l, (Finset.mem_erase.mp hl).2, rfl⟩)
  · exact hB (mem_vars.mpr ⟨l, (Finset.mem_erase.mp hl).2, rfl⟩)

/-- The projection direction needed for completeness. All tails are pivot-free.
Tautological resolvents are harmless: they are satisfied by every assignment. -/
 theorem lift_model {A : DB} {p : Nat} (hn : Normal A)
    (σ : Valuation) (hs : Sat (eliminate A p) σ) :
    ∃ b : Prop, Sat A (update σ p b) := by
  classical
  have hres : ∀ C ∈ positive A p, ∀ D ∈ negative A p,
      (resolvent p C D).Sat σ := by
    intro C hC D hD
    by_cases ht : NonTautological (resolvent p C D)
    · apply hs
      apply Finset.mem_union.mpr; right
      apply Finset.mem_image.mpr
      refine ⟨(C,D), ?_, rfl⟩
      simp [pairs, hC, hD, ht]
    · exact tautology_sat ht σ
  have hneutral : ∀ C ∈ neutral A p, C.Sat σ := by
    intro C hC
    exact hs C (Finset.mem_union.mpr (Or.inl hC))
  by_cases hall : ∀ C ∈ positive A p, Clause.Sat σ (C.erase (pos p))
  · refine ⟨False, ?_⟩
    intro C hC
    by_cases hp : pos p ∈ C
    · have htail := hall C (by simp [positive, hC, hp])
      have hfree := erase_pos_free (hn C hC) hp
      exact sat_of_subset (Finset.erase_subset _ _)
        ((sat_update_free hfree σ False).mpr htail)
    · by_cases hm : neg p ∈ C
      · exact ⟨neg p, hm, by simp [Lit.Holds, neg, update]⟩
      · have hfree : p ∉ vars C := by
          intro hv0
          obtain ⟨l, hl, hv⟩ := mem_vars.mp hv0
          rcases lit_of_var hv with rfl | rfl
          · exact hp hl
          · exact hm hl
        exact (sat_update_free hfree σ False).mpr
          (hneutral C (by simp [neutral, hC, hp, hm]))
  · have hnall : ∀ D ∈ negative A p, Clause.Sat σ (D.erase (neg p)) := by
      intro D hD
      by_contra hd
      apply hall
      intro C hC
      exact ((sat_union _ _ _).mp (hres C hC D hD)).resolve_right hd
    refine ⟨True, ?_⟩
    intro C hC
    by_cases hp : pos p ∈ C
    · exact ⟨pos p, hp, by simp [Lit.Holds, pos, update]⟩
    · by_cases hm : neg p ∈ C
      · have htail := hnall C (by simp [negative, hC, hm])
        have hfree := erase_neg_free (hn C hC) hm
        exact sat_of_subset (Finset.erase_subset _ _)
          ((sat_update_free hfree σ True).mpr htail)
      · have hfree : p ∉ vars C := by
          intro hv0
          obtain ⟨l, hl, hv⟩ := mem_vars.mp hv0
          rcases lit_of_var hv with rfl | rfl
          · exact hp hl
          · exact hm hl
        exact (sat_update_free hfree σ True).mpr
          (hneutral C (by simp [neutral, hC, hp, hm]))

 theorem eliminate_entails {A : DB} {p : Nat} {T : Clause}
    (hn : Normal A) (hf : p ∉ vars T) (he : EntailsDB A T) :
    EntailsDB (eliminate A p) T := by
  intro σ hσ
  obtain ⟨b, hb⟩ := lift_model hn σ hσ
  exact (sat_update_free hf σ b).mp (he _ hb)

/-- A model falsifying every literal of a non-tautological target. -/
 theorem falsifying_valuation {T : Clause} (hT : NonTautological T) :
    ∃ σ : Valuation, ∀ l ∈ T, ¬ l.Holds σ := by
  classical
  refine ⟨fun v => neg v ∈ T, ?_⟩
  intro l hl
  rcases l with ⟨v, s⟩
  cases s with
  | false =>
      change ¬ ¬ (neg v ∈ T)
      exact not_not.mpr hl
  | true =>
      change neg v ∉ T
      exact (normal_no_opposite hT).1 hl

/-- Completeness terminates in a subclause, never a weakening. -/
 theorem extract_subclause {A : DB} {T : Clause}
    (hT : NonTautological T) (hs : ∀ C ∈ A, supported C (vars T))
    (he : EntailsDB A T) : ∃ C ∈ A, C ⊆ T := by
  classical
  obtain ⟨σ, hf⟩ := falsifying_valuation hT
  have hnot : ¬ Sat A σ := by
    intro ha
    obtain ⟨l, hl, hv⟩ := he σ ha
    exact hf l hl hv
  obtain ⟨C, hC, hc⟩ : ∃ C ∈ A, ¬ C.Sat σ := by
    by_contra h
    apply hnot
    intro C hC
    by_contra hc
    exact h ⟨C,hC,hc⟩
  refine ⟨C, hC, ?_⟩
  intro l hl
  have hvar := hs C hC (mem_vars.mpr ⟨l, hl, rfl⟩)
  obtain ⟨k, hk, heq⟩ := mem_vars.mp hvar
  rcases same_var heq.symm with hsame | hflip
  · simpa [hsame] using hk
  · exfalso
    apply hc
    refine ⟨l, hl, ?_⟩
    simpa [hflip] using (holds_flip σ k).mpr (hf k hk)

 def literals (V : Finset Nat) : Finset Lit := V.image pos ∪ V.image neg

 theorem supported_iff_subset {C : Clause} {V : Finset Nat} :
    supported C V ↔ C ⊆ literals V := by
  constructor
  · intro h l hl
    have hv := h (mem_vars.mpr ⟨l, hl, rfl⟩)
    rcases lit_of_var (rfl : l.var = l.var) with he | he
    · apply Finset.mem_union.mpr; left
      exact Finset.mem_image.mpr ⟨l.var, hv, he.symm⟩
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_image.mpr ⟨l.var, hv, he.symm⟩
  · intro h v hv
    obtain ⟨l, hl, rfl⟩ := mem_vars.mp hv
    rcases Finset.mem_union.mp (h hl) with hp | hn
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact hu
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      exact hu

/-- Deliberately use 4^b rather than the sharper 3^b to simplify the formal
count. This only changes a universal constant in the final O(w) bound. -/
 theorem db_card_bound {A : DB} {V : Finset Nat} {b : Nat}
    (hs : ∀ C ∈ A, supported C V) (hv : V.card ≤ b) :
    A.card ≤ 2 ^ (2 * b) := by
  have hsub : A ⊆ (literals V).powerset := by
    intro C hC
    exact Finset.mem_powerset.mpr (supported_iff_subset.mp (hs C hC))
  have hcard : (literals V).card ≤ 2 * b := by
    calc
      (literals V).card ≤ (V.image pos).card + (V.image neg).card :=
        Finset.card_union_le _ _
      _ ≤ V.card + V.card := Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
      _ ≤ 2 * b := by omega
  calc
    A.card ≤ ((literals V).powerset).card := Finset.card_le_card hsub
    _ = 2 ^ (literals V).card := Finset.card_powerset _
    _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) hcard

 theorem emit_bound {A : DB} {p b : Nat} {V : Finset Nat}
    (hp : ∀ C ∈ positive A p, supported C V)
    (hn : ∀ C ∈ negative A p, supported C V)
    (hv : V.card ≤ b) : (emit A p).length ≤ 2 ^ (4 * b) := by
  have hpos := db_card_bound hp hv
  have hneg := db_card_bound hn hv
  have hpair : (pairs A p).card ≤ (positive A p).card * (negative A p).card := by
    calc
      (pairs A p).card ≤ ((positive A p).product (negative A p)).card :=
        Finset.card_filter_le _ _
      _ = _ := Finset.card_product _ _
  calc
    (emit A p).length = (pairs A p).card := by simp [emit]
    _ ≤ (positive A p).card * (negative A p).card := hpair
    _ ≤ 2 ^ (2 * b) * 2 ^ (2 * b) := Nat.mul_le_mul hpos hneg
    _ = 2 ^ (4 * b) := by rw [← pow_add]; congr 1 <;> omega

end
end StripCompiler
end PHPER


/-! Module: StripCompiler -/

/-!
# A costed bounded-strip compiler

This file replaces the former bare proposition `BoundedStripCompiler` by a
complete proof SCRIPT. It is uncompiled in the authoring environment. No
compiler-completeness or width theorem is assumed as a parameter of the final
`boundedStripCompiler` theorem.

The deliberately loose bound is b * 2^(4*(b+2)) * (w+1). Keeping all clauses
(including syntactically possible tautologies) in the counting bagUnion avoids
an unnecessary ternary-encoding argument. Search databases themselves are
normalized and deduplicated.
-/
namespace PHPER
namespace StripCompiler
noncomputable section
open scoped Classical BigOperators

 def bagUnion {w : Nat} (bags : Fin w → Finset Nat) : Finset Nat :=
    Finset.univ.biUnion bags

 def Covered {w : Nat} (bags : Fin w → Finset Nat) (K : Finset Nat) (A : DB) : Prop :=
    ∀ C ∈ A, ∃ j, supported C (bags j ∪ K)

 def Remaining (R K : Finset Nat) (A : DB) : Prop :=
    ∀ C ∈ A, supported C (R ∪ K)

 structure LastData {w : Nat} (bags : Fin w → Finset Nat) where
   last : Nat → Fin w
   mem : ∀ v ∈ bagUnion bags, v ∈ bags (last v)
   latest : ∀ v ∈ bagUnion bags, ∀ j, v ∈ bags j → j ≤ last v

 theorem exists_last {w : Nat} (hw : 0 < w) (bags : Fin w → Finset Nat) :
    Nonempty (LastData bags) := by
  classical
  have hex : ∀ v : Nat, ∃ j : Fin w,
      (v ∈ bagUnion bags → v ∈ bags j) ∧
      (∀ k : Fin w, v ∈ bags k → k ≤ j) := by
    intro v
    let I : Finset (Fin w) := Finset.univ.filter (fun j => v ∈ bags j)
    by_cases hi : I.Nonempty
    · refine ⟨I.max' hi, ?_, ?_⟩
      · intro _
        exact (Finset.mem_filter.mp (Finset.max'_mem I hi)).2
      · intro k hk
        exact Finset.le_max' I k (by simp [I, hk])
    · refine ⟨⟨0, hw⟩, ?_, ?_⟩
      · intro hv
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
        exact False.elim (hi ⟨j, by simp [I, hj]⟩)
      · intro k hk
        exact False.elim (hi ⟨k, by simp [I, hk]⟩)
  choose last hlast using hex
  exact ⟨⟨last, fun v hv => (hlast v).1 hv,
    fun v _ j hj => (hlast v).2 j hj⟩⟩

 theorem universe_card {b w : Nat} (bags : Fin w → Finset Nat)
    (hb : ∀ j, (bags j).card ≤ b) : (bagUnion bags).card ≤ w * b := by
  calc
    (bagUnion bags).card ≤ ∑ j : Fin w, (bags j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin w, b := Finset.sum_le_sum (fun j _ => hb j)
    _ = w * b := by simp

/-- Choosing a remaining variable with earliest LAST occurrence controls fill-in.
The two endpoints in the interval argument are the clause's covering bag and
the other variable's last bag. Retained target variables are excepted. -/
 theorem bucket_fits {w : Nat} {bags : Fin w → Finset Nat}
    (hd : LastData bags)
    (hi : ∀ (v : Nat) (i j k : Fin w), i ≤ j → j ≤ k →
      v ∈ bags i → v ∈ bags k → v ∈ bags j)
    {R K : Finset Nat} {A : DB} {p : Nat}
    (hR : R ⊆ bagUnion bags) (hp : p ∈ R) (hnot : p ∉ K)
    (hmin : ∀ v ∈ R, hd.last p ≤ hd.last v)
    (hc : Covered bags K A) (hr : Remaining R K A) :
    ∀ C ∈ A, p ∈ vars C → supported C (bags (hd.last p) ∪ K) := by
  intro C hC hpC v hv
  obtain ⟨j, hj⟩ := hc C hC
  have hpj : p ∈ bags j := (Finset.mem_union.mp (hj hpC)).resolve_right hnot
  have hjp : j ≤ hd.last p := hd.latest p (hR hp) j hpj
  by_cases hvK : v ∈ K
  · exact Finset.mem_union.mpr (Or.inr hvK)
  · have hvR : v ∈ R := (Finset.mem_union.mp (hr C hC hv)).resolve_right hvK
    have hvj : v ∈ bags j := (Finset.mem_union.mp (hj hv)).resolve_right hvK
    have hvlast : v ∈ bags (hd.last v) := hd.mem v (hR hvR)
    exact Finset.mem_union.mpr (Or.inl (hi v j (hd.last p) (hd.last v)
      hjp (hmin v hvR) hvj hvlast))

 theorem eliminate_covered {w : Nat} {bags : Fin w → Finset Nat}
    {K : Finset Nat} {A : DB} {p : Nat} {j : Fin w}
    (hc : Covered bags K A)
    (hb : ∀ C ∈ A, p ∈ vars C → supported C (bags j ∪ K)) :
    Covered bags K (eliminate A p) := by
  intro C hC
  rcases Finset.mem_union.mp hC with hn | hm
  · exact hc C (Finset.mem_filter.mp hn).1
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    have hp := pair_parents hz
    refine ⟨j, resolvent_supported ?_ ?_⟩
    · exact hb z.1 hp.1 (mem_vars.mpr ⟨pos p, hp.2.2.1.1, rfl⟩)
    · exact hb z.2 hp.2.1 (mem_vars.mpr ⟨neg p, hp.2.2.1.2, rfl⟩)

 theorem eliminate_remaining {R K : Finset Nat} {A : DB} {p : Nat}
    (hn : Normal A) (hr : Remaining R K A) :
    Remaining (R.erase p) K (eliminate A p) := by
  intro C hC
  have hsup : supported C (R ∪ K) := by
    rcases Finset.mem_union.mp hC with hm | hm
    · exact hr C (Finset.mem_filter.mp hm).1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
      have hp := pair_parents hz
      exact resolvent_supported (hr _ hp.1) (hr _ hp.2.1)
  have hfree := eliminate_free hn C hC
  intro v hv
  rcases Finset.mem_union.mp (hsup hv) with hR | hK
  · have hne : v ≠ p := by intro he; subst v; exact hfree hv
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hR⟩))
  · exact Finset.mem_union.mpr (Or.inr hK)

/-- Actual recursive completeness, proof availability, and the additive count.
No derivation tree is expanded when a previously derived clause is reused. -/
 theorem compile_cover {b w : Nat} {bags : Fin w → Finset Nat}
    (hsize : ∀ j, (bags j).card ≤ b) (hd : LastData bags)
    (hi : ∀ (v : Nat) (i j k : Fin w), i ≤ j → j ≤ k →
      v ∈ bags i → v ∈ bags k → v ∈ bags j)
    (T : Clause) (hT : NonTautological T) :
    ∀ R : Finset Nat, R ⊆ bagUnion bags →
      (∀ p ∈ R, p ∉ vars T) →
      ∀ (A : DB) (D : CNF), Normal A → Covered bags (vars T) A →
      Remaining R (vars T) A → Available A D → EntailsDB A T →
      ∃ C : Clause, C ⊆ T ∧ ∃ ss : List Step,
        ValidSteps D ss ∧ C ∈ run D ss ∧
        ss.length ≤ R.card * 2 ^ (4 * (b + (vars T).card)) := by
  classical
  intro R
  refine Finset.strongInductionOn R ?_
  intro R ih hR hdis A D hn hc hr ha he
  by_cases hz : R = ∅
  · subst R
    have hsup : ∀ C ∈ A, supported C (vars T) := by
      intro C hC
      simpa [supported] using hr C hC
    obtain ⟨C, hC, hsub⟩ := extract_subclause hT hsup he
    exact ⟨C, hsub, [], .nil D, ha C hC, by simp⟩
  · have hnon : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hz
    obtain ⟨p, hp, hmin⟩ := R.exists_min_image hd.last hnon
    have hnot : p ∉ vars T := hdis p hp
    have hbuck := bucket_fits hd hi hR hp hnot hmin hc hr
    let V := bags (hd.last p) ∪ vars T
    have hv : V.card ≤ b + (vars T).card := by
      calc
        V.card ≤ (bags (hd.last p)).card + (vars T).card := Finset.card_union_le _ _
        _ ≤ b + (vars T).card := Nat.add_le_add_right (hsize _) _
    have hpos : ∀ C ∈ positive A p, supported C V := by
      intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hC, hpC⟩
      exact hbuck C hC (mem_vars.mpr ⟨pos p, hpC, rfl⟩)
    have hneg : ∀ C ∈ negative A p, supported C V := by
      intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hC, hpC⟩
      exact hbuck C hC (mem_vars.mpr ⟨neg p, hpC, rfl⟩)
    have hcost := emit_bound hpos hneg hv
    have hn' := eliminate_normal (p := p) hn
    have hc' := eliminate_covered hc hbuck
    have hr' := eliminate_remaining (p := p) hn hr
    have ha' := eliminate_available (p := p) ha
    have he' := eliminate_entails hn hnot he
    have hR' : R.erase p ⊆ bagUnion bags := fun _ hu => hR (Finset.mem_erase.mp hu).2
    have hdis' : ∀ q ∈ R.erase p, q ∉ vars T := by
      intro q hq; exact hdis q (Finset.mem_erase.mp hq).2
    obtain ⟨C, hCT, ss, hs, hout, hlen⟩ :=
      ih (R.erase p) (Finset.erase_ssubset hp) hR' hdis'
        (eliminate A p) (run D (emit A p)) hn' hc' hr' ha' he'
    refine ⟨C, hCT, emit A p ++ ss,
      (emit_valid ha).append hs, ?_, ?_⟩
    · simpa only [run_append] using hout
    · rw [List.length_append]
      have hcard : (R.erase p).card + 1 = R.card := Finset.card_erase_add_one hp
      calc
        (emit A p).length + ss.length ≤
            2 ^ (4 * (b + (vars T).card)) +
              (R.erase p).card * 2 ^ (4 * (b + (vars T).card)) :=
          Nat.add_le_add hcost hlen
        _ = R.card * 2 ^ (4 * (b + (vars T).card)) := by rw [← hcard]; ring

end
end StripCompiler

/-- The former compiler goal now has a complete proposed proof script.
It remains UNCOMPILED here; this declaration is not a kernel-certification claim. -/
theorem boundedStripCompiler_explicit (b : Nat) (F : CNF) (T : Clause) (w : Nat)
    (hT : NonTautological T) (ht : T.card ≤ 2)
    (hw : StripWitness F b w) (hent : Entails F T) :
    ∃ C : Clause, C ⊆ T ∧ ∃ π : ResolutionDerivation F C,
      π.steps.length ≤ (b * 2 ^ (4 * (b + 2))) * (w + 1) := by
  classical
  by_cases hw0 : w = 0
  · subst w
    obtain ⟨σ, hf⟩ := StripCompiler.falsifying_valuation hT
    have hsat : F.Sat σ := by
      intro C hC
      obtain ⟨j, _⟩ := hw.covers C hC
      exact Fin.elim0 j
    obtain ⟨l, hl, hv⟩ := hent σ hsat
    exact False.elim (hf l hl hv)
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
    obtain ⟨hd⟩ := StripCompiler.exists_last hwpos hw.bags
    let K := StripCompiler.vars T
    let S := StripCompiler.bagUnion hw.bags
    let R := S \ K
    let A := StripCompiler.clean F
    have hRS : R ⊆ S := Finset.sdiff_subset
    have hdis : ∀ p ∈ R, p ∉ K := by
      intro p hp; exact (Finset.mem_sdiff.mp hp).2
    have hc : StripCompiler.Covered hw.bags K A := by
      intro C hC
      obtain ⟨j, hj⟩ := hw.covers C (StripCompiler.clean_available F C hC)
      refine ⟨j, ?_⟩
      intro v hv
      obtain ⟨l, hl, rfl⟩ := StripCompiler.mem_vars.mp hv
      exact Finset.mem_union.mpr (Or.inl (hj l hl))
    have hr : StripCompiler.Remaining R K A := by
      intro C hC v hv
      obtain ⟨j, hj⟩ := hw.covers C (StripCompiler.clean_available F C hC)
      obtain ⟨l, hl, rfl⟩ := StripCompiler.mem_vars.mp hv
      have hvS : l.var ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj l hl⟩
      by_cases hvK : l.var ∈ K
      · exact Finset.mem_union.mpr (Or.inr hvK)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hvS, hvK⟩))
    have he : StripCompiler.EntailsDB A T := by
      intro σ hσ
      exact hent σ ((StripCompiler.clean_sat F σ).mp hσ)
    obtain ⟨C, hCT, ss, hs, hout, hlen⟩ :=
      StripCompiler.compile_cover hw.size hd hw.interval T hT R hRS hdis
        A F (StripCompiler.clean_normal F) hc hr
        (StripCompiler.clean_available F) he
    have hK : K.card ≤ 2 :=
      (Finset.card_image_le).trans ht
    have hRcard : R.card ≤ b * w := by
      calc
        R.card ≤ S.card := Finset.card_le_card hRS
        _ ≤ w * b := StripCompiler.universe_card hw.bags hw.size
        _ = b * w := Nat.mul_comm _ _
    refine ⟨C, hCT, ⟨ss, hs, hout⟩, ?_⟩
    change ss.length ≤ (b * 2 ^ (4 * (b + 2))) * (w + 1)
    calc
      ss.length ≤ R.card * 2 ^ (4 * (b + K.card)) := hlen
      _ ≤ (b * w) * 2 ^ (4 * (b + 2)) :=
        Nat.mul_le_mul hRcard (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ (b * 2 ^ (4 * (b + 2))) * (w + 1) := by
        calc
          (b * w) * 2 ^ (4 * (b + 2)) = (b * 2 ^ (4 * (b + 2))) * w := by ring
          _ ≤ (b * 2 ^ (4 * (b + 2))) * (w + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ w)

/-- Source-level solution of the original compiler proposition. -/
theorem boundedStripCompiler : BoundedStripCompiler := by
  intro b
  exact ⟨b * 2 ^ (4 * (b + 2)), boundedStripCompiler_explicit b⟩

end PHPER


/-! Module: CircuitPrimitives -/

/-! Gate-CNF semantics and exact, overflow-aware ripple identities.
All declarations in this update are UNCOMPILED proof scripts. -/
namespace PHPER
namespace Ripple
noncomputable section
open scoped Classical BigOperators

 def wireBit (σ : Valuation) (v : Nat) : Nat := if σ v then 1 else 0

 theorem wireBit_le (σ : Valuation) (v : Nat) : wireBit σ v ≤ 1 := by
  by_cases h : σ v <;> simp [wireBit, h]

 theorem wireBit_eq_iff (σ : Valuation) (a b : Nat) :
    wireBit σ a = wireBit σ b ↔ (σ a ↔ σ b) := by
  by_cases ha : σ a <;> by_cases hb : σ b <;> simp [wireBit, ha, hb]

 def halfCNF (a b q p s : Nat) : CNF := allDefs [
   ⟨.disj, q, pos a, pos b⟩,
   ⟨.conj, p, pos a, pos b⟩,
   ⟨.conj, s, pos q, neg p⟩]

 theorem half_truth {σ : Valuation} {a b q p s : Nat}
    (h : (halfCNF a b q p s).Sat σ) :
    (σ s ↔ (σ a ∨ σ b) ∧ ¬ (σ a ∧ σ b)) ∧ (σ p ↔ σ a ∧ σ b) := by
  simp [halfCNF, allDefs, gate_clauses_iff, Gate.meaning] at h
  tauto

 theorem half_value {σ : Valuation} {a b q p s : Nat}
    (h : (halfCNF a b q p s).Sat σ) :
    wireBit σ a + wireBit σ b = wireBit σ s + 2 * wireBit σ p := by
  have ht := half_truth h
  by_cases ha : σ a <;> by_cases hb : σ b <;> simp_all [wireBit]

 def fullCNF (a b c q1 p1 t q2 p2 s r : Nat) : CNF :=
    (halfCNF a b q1 p1 t ++ halfCNF t c q2 p2 s) ++
      (Gate.mk .disj r (pos p1) (pos p2)).clauses

 theorem full_value {σ : Valuation} {a b c q1 p1 t q2 p2 s r : Nat}
    (h : (fullCNF a b c q1 p1 t q2 p2 s r).Sat σ) :
    wireBit σ a + wireBit σ b + wireBit σ c =
      wireBit σ s + 2 * wireBit σ r := by
  have h1 : (halfCNF a b q1 p1 t).Sat σ := by
    exact ((sat_append _ _ _).mp (((sat_append _ _ _).mp h).1)).1
  have h2 : (halfCNF t c q2 p2 s).Sat σ := by
    exact ((sat_append _ _ _).mp (((sat_append _ _ _).mp h).1)).2
  have h3 : (Gate.mk .disj r (pos p1) (pos p2)).clauses.Sat σ :=
    ((sat_append _ _ _).mp h).2
  have ht1 := half_truth h1
  have ht2 := half_truth h2
  have hr : σ r ↔ σ p1 ∨ σ p2 := by
    simpa [Gate.meaning] using (gate_clauses_iff _ σ).mp h3
  by_cases ha : σ a <;> by_cases hb : σ b <;> by_cases hc : σ c <;>
    simp_all [wireBit]

 def wordVal (σ : Valuation) (f : Nat → Nat) (w : Nat) : Nat :=
    ∑ k ∈ Finset.range w, 2 ^ k * wireBit σ (f k)

 @[simp] theorem wordVal_zero (σ : Valuation) (f : Nat → Nat) : wordVal σ f 0 = 0 := by
  simp [wordVal]

 theorem wordVal_succ (σ : Valuation) (f : Nat → Nat) (w : Nat) :
    wordVal σ f (w+1) = wordVal σ f w + 2 ^ w * wireBit σ (f w) := by
  simp [wordVal, Finset.sum_range_succ]

 theorem wordVal_ext {σ : Valuation} {f g : Nat → Nat} {w : Nat}
    (h : ∀ k < w, σ (f k) ↔ σ (g k)) : wordVal σ f w = wordVal σ g w := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [(wireBit_eq_iff σ (f k) (g k)).mpr (h k (Finset.mem_range.mp hk))]

 theorem wordVal_lt (σ : Valuation) (f : Nat → Nat) (w : Nat) :
    wordVal σ f w < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [wordVal_succ, pow_succ]
      have hb := wireBit_le σ (f w)
      have hmul := Nat.mul_le_mul_left (2 ^ w) hb
      nlinarith

 theorem wordVal_bits {σ : Valuation} {f g : Nat → Nat} {w : Nat}
    (he : wordVal σ f w = wordVal σ g w) :
    ∀ k < w, σ (f k) ↔ σ (g k) := by
  revert he
  induction w with
  | zero => intro _ k hk; omega
  | succ w ih =>
      intro he
      have hf := wordVal_lt σ f w
      have hg := wordVal_lt σ g w
      have he' := he
      rw [wordVal_succ, wordVal_succ] at he'
      have htop : wireBit σ (f w) = wireBit σ (g w) := by
        by_cases ha : σ (f w) <;> by_cases hb : σ (g w) <;>
          simp [wireBit, ha, hb] at he' ⊢ <;> omega
      have hlow : wordVal σ f w = wordVal σ g w := by
        rw [htop] at he'; omega
      intro k hk
      by_cases hkw : k = w
      · subst k; exact (wireBit_eq_iff σ _ _).mp htop
      · exact ih hlow k (by omega)

/-- Weighted conservation along an exact ripple adder. Carry is retained. -/
 theorem ripple_add {σ : Valuation} {a b s c : Nat → Nat} {w : Nat}
    (h : ∀ k < w, wireBit σ (a k) + wireBit σ (b k) + wireBit σ (c k) =
      wireBit σ (s k) + 2 * wireBit σ (c (k+1))) :
    wordVal σ a w + wordVal σ b w + wireBit σ (c 0) =
      wordVal σ s w + 2 ^ w * wireBit σ (c w) := by
  revert h
  induction w with
  | zero => intro _; simp
  | succ w ih =>
      intro h
      have hp := ih (fun k hk => h k (by omega))
      have hb := congrArg (fun t : Nat => 2 ^ w * t) (h w (by omega))
      rw [wordVal_succ, wordVal_succ, wordVal_succ, pow_succ]
      nlinarith

 theorem ripple_inc {σ : Valuation} {a s c : Nat → Nat} {w : Nat}
    (h : ∀ k < w, wireBit σ (a k) + wireBit σ (c k) =
      wireBit σ (s k) + 2 * wireBit σ (c (k+1))) :
    wordVal σ a w + wireBit σ (c 0) =
      wordVal σ s w + 2 ^ w * wireBit σ (c w) := by
  revert h
  induction w with
  | zero => intro _; simp
  | succ w ih =>
      intro h
      have hp := ih (fun k hk => h k (by omega))
      have hb := congrArg (fun t : Nat => 2 ^ w * t) (h w (by omega))
      rw [wordVal_succ, wordVal_succ, pow_succ]
      nlinarith

/-- Equality to a w-bit count forces the increment's extra carry to vanish. -/
 theorem no_overflow {σ : Valuation} {a s : Nat → Nat} {c w : Nat}
    (h : wordVal σ a w = wordVal σ s w + 2 ^ w * wireBit σ c) :
    ¬ σ c ∧ wordVal σ a w = wordVal σ s w := by
  have hb := wordVal_lt σ a w
  by_cases hc : σ c
  · simp [wireBit, hc] at h
    omega
  · exact ⟨hc, by simpa [wireBit, hc] using h⟩

 def eqCNF (a b : Nat) : CNF := [{neg a, pos b}, {pos a, neg b}]

 theorem eqCNF_sat (σ : Valuation) (a b : Nat) :
    (eqCNF a b).Sat σ ↔ (σ a ↔ σ b) := by
  simp [eqCNF]
  tauto

 def splitCNF (p a b : Nat) : CNF := [
    {neg a, pos p}, {neg b, pos p}, {neg p, pos a, pos b}, {neg a, neg b}]

 theorem split_value {σ : Valuation} {p a b : Nat}
    (h : (splitCNF p a b).Sat σ) :
    wireBit σ p = wireBit σ a + wireBit σ b := by
  simp [splitCNF] at h
  by_cases hp : σ p <;> by_cases ha : σ a <;> by_cases hb : σ b <;>
    simp_all [wireBit]

 theorem sat_of_subcnf {F G : CNF} {σ : Valuation}
    (h : ∀ C ∈ G, C ∈ F) (hs : F.Sat σ) : G.Sat σ := by
  intro C hC; exact hs C (h C hC)

end
end Ripple
end PHPER


/-! Module: FiveRipple -/

/-!
# An explicit unsimplified five-ripple transition CNF

Four global wires: 0 = false, 1/2 = child flags, 3 = parent flag.
Each slice reserves 32 numeric names. Slots 0..3 are old/new child inputs;
4..17 implement two full adders; 18..26 implement three incrementers.
The final slice implements only the parent incrementer. This construction
avoids all aliasing and constant-folding issues in the Python reference.

Theorems here have source proof scripts, not an executed Lean build.
-/
namespace PHPER
namespace Ripple
noncomputable section
open scoped Classical BigOperators

 def addr (k s : Nat) : Nat := 4 + 32*k + s
 def carry (s flag k : Nat) : Nat := if k = 0 then flag else addr (k-1) s
 def parentWord (q sumSlot carrySlot k : Nat) : Nat :=
   if k < q then addr k sumSlot else carry carrySlot 0 q

 def oldAdder (k : Nat) : CNF :=
   fullCNF (addr k 0) (addr k 1) (carry 10 0 k)
     (addr k 4) (addr k 5) (addr k 6) (addr k 7) (addr k 8) (addr k 9) (addr k 10)
 def newAdder (k : Nat) : CNF :=
   fullCNF (addr k 2) (addr k 3) (carry 17 0 k)
     (addr k 11) (addr k 12) (addr k 13) (addr k 14) (addr k 15) (addr k 16) (addr k 17)
 def leftInc (k : Nat) : CNF :=
   halfCNF (addr k 0) (carry 19 1 k) (addr k 18) (addr k 19) (addr k 20)
 def rightInc (k : Nat) : CNF :=
   halfCNF (addr k 1) (carry 22 2 k) (addr k 21) (addr k 22) (addr k 23)
 def parentInc (q k : Nat) : CNF :=
   halfCNF (parentWord q 9 10 k) (carry 25 3 k) (addr k 24) (addr k 25) (addr k 26)

 def childSlice (k : Nat) : CNF :=
   oldAdder k ++ newAdder k ++ leftInc k ++ rightInc k ++
     eqCNF (addr k 2) (addr k 20) ++ eqCNF (addr k 3) (addr k 23)

 def fiveSlice (q k : Nat) : CNF :=
   (if k < q then childSlice k else []) ++ parentInc q k

 def fiveHeader : CNF := [{neg 0}] ++ splitCNF 3 1 2
 def fiveFooter (q : Nat) : CNF := [{neg (carry 19 1 q)}, {neg (carry 22 2 q)}]
 def fiveCNF (q : Nat) : CNF :=
   (fiveHeader ++ (List.range (q+1)).flatMap (fiveSlice q)) ++ fiveFooter q

 theorem slice_sat {q k : Nat} {σ : Valuation} (hk : k < q+1)
    (h : (fiveCNF q).Sat σ) : (fiveSlice q k).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC
  have hm : C ∈ (List.range (q+1)).flatMap (fiveSlice q) :=
    List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hC⟩
  simp [fiveCNF, hm]

 theorem child_slice_sat {q k : Nat} {σ : Valuation} (hk : k < q)
    (h : (fiveCNF q).Sat σ) : (childSlice k).Sat σ := by
  have hs := slice_sat (by omega : k < q+1) h
  simpa [fiveSlice, hk] using ((sat_append _ _ _).mp hs).1

 theorem parent_inc_sat {q k : Nat} {σ : Valuation} (hk : k < q+1)
    (h : (fiveCNF q).Sat σ) : (parentInc q k).Sat σ :=
  ((sat_append _ _ _).mp (slice_sat hk h)).2

 theorem header_sat {q : Nat} {σ : Valuation} (h : (fiveCNF q).Sat σ) :
    fiveHeader.Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [fiveCNF, hC]

 theorem footer_sat {q : Nat} {σ : Valuation} (h : (fiveCNF q).Sat σ) :
    (fiveFooter q).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [fiveCNF, hC]

 theorem child_old_sat {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    (oldAdder k).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]
 theorem child_new_sat {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    (newAdder k).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]
 theorem child_left_sat {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    (leftInc k).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]
 theorem child_right_sat {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    (rightInc k).Sat σ := by
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]
 theorem child_eq_left {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    σ (addr k 2) ↔ σ (addr k 20) := by
  apply (eqCNF_sat σ _ _).mp
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]
 theorem child_eq_right {k : Nat} {σ : Valuation} (h : (childSlice k).Sat σ) :
    σ (addr k 3) ↔ σ (addr k 23) := by
  apply (eqCNF_sat σ _ _).mp
  apply sat_of_subcnf ?_ h
  intro C hC; simp [childSlice, hC]

 theorem parentWord_value (σ : Valuation) (q s c : Nat) :
    wordVal σ (parentWord q s c) (q+1) =
      wordVal σ (fun k => addr k s) q + 2 ^ q * wireBit σ (carry c 0 q) := by
  rw [wordVal_succ]
  have he : wordVal σ (parentWord q s c) q = wordVal σ (fun k => addr k s) q := by
    apply wordVal_ext
    intro k hk; simp [parentWord, hk]
  rw [he]
  simp [parentWord]

/-- The actual five-ripple gate CNF entails the interface, including zero overflow.
This is a semantic theorem used only as input to the exact-resolution compiler. -/
 theorem five_semantic (q : Nat) (σ : Valuation) (h : (fiveCNF q).Sat σ) :
    (¬ σ (carry 25 3 (q+1))) ∧
      ∀ k < q+1, σ (parentWord q 16 17 k) ↔ σ (addr k 26) := by
  have hh := header_sat h
  have hz : ¬ σ 0 := by simpa [fiveHeader] using ((sat_append _ _ _).mp hh).1
  have hf := split_value (((sat_append _ _ _).mp hh).2)
  have hfoot : (¬ σ (carry 19 1 q)) ∧ (¬ σ (carry 22 2 q)) := by
    simpa [fiveFooter] using footer_sat h
  have hlzero := hfoot.1
  have hrzero := hfoot.2
  have ho : wordVal σ (fun k => addr k 0) q + wordVal σ (fun k => addr k 1) q =
      wordVal σ (parentWord q 9 10) (q+1) := by
    have he := ripple_add (a := fun k => addr k 0) (b := fun k => addr k 1)
      (s := fun k => addr k 9) (c := carry 10 0) (w := q) (σ := σ) (by
        intro k hk
        have hv := full_value (child_old_sat (child_slice_sat hk h))
        simpa [oldAdder, carry] using hv)
    rw [parentWord_value]
    simpa [carry, wireBit, hz] using he
  have hn : wordVal σ (fun k => addr k 2) q + wordVal σ (fun k => addr k 3) q =
      wordVal σ (parentWord q 16 17) (q+1) := by
    have he := ripple_add (a := fun k => addr k 2) (b := fun k => addr k 3)
      (s := fun k => addr k 16) (c := carry 17 0) (w := q) (σ := σ) (by
        intro k hk
        have hv := full_value (child_new_sat (child_slice_sat hk h))
        simpa [newAdder, carry] using hv)
    rw [parentWord_value]
    simpa [carry, wireBit, hz] using he
  have hl : wordVal σ (fun k => addr k 0) q + wireBit σ 1 =
      wordVal σ (fun k => addr k 2) q := by
    have he := ripple_inc (a := fun k => addr k 0) (s := fun k => addr k 20)
      (c := carry 19 1) (w := q) (σ := σ) (by
        intro k hk
        have hv := half_value (child_left_sat (child_slice_sat hk h))
        simpa [leftInc, carry] using hv)
    have hw := wordVal_ext (fun k hk => child_eq_left (child_slice_sat hk h))
    rw [hw]
    have hzero : wireBit σ (carry 19 1 q) = 0 := by simp [wireBit, hlzero]
    rw [hzero, Nat.mul_zero, Nat.add_zero] at he
    simpa [carry] using he
  have hr : wordVal σ (fun k => addr k 1) q + wireBit σ 2 =
      wordVal σ (fun k => addr k 3) q := by
    have he := ripple_inc (a := fun k => addr k 1) (s := fun k => addr k 23)
      (c := carry 22 2) (w := q) (σ := σ) (by
        intro k hk
        have hv := half_value (child_right_sat (child_slice_sat hk h))
        simpa [rightInc, carry] using hv)
    have hw := wordVal_ext (fun k hk => child_eq_right (child_slice_sat hk h))
    rw [hw]
    have hzero : wireBit σ (carry 22 2 q) = 0 := by simp [wireBit, hrzero]
    rw [hzero, Nat.mul_zero, Nat.add_zero] at he
    simpa [carry] using he
  have hp := ripple_inc (a := parentWord q 9 10) (s := fun k => addr k 26)
    (c := carry 25 3) (w := q+1) (σ := σ) (by
      intro k hk
      have hv := half_value (parent_inc_sat hk h)
      simpa [parentInc, carry] using hv)
  have hid : wordVal σ (parentWord q 16 17) (q+1) =
      wordVal σ (parentWord q 9 10) (q+1) + wireBit σ 3 := by omega
  have hj : wordVal σ (parentWord q 16 17) (q+1) =
      wordVal σ (fun k => addr k 26) (q+1) +
        2 ^ (q+1) * wireBit σ (carry 25 3 (q+1)) := by
    simpa [carry] using hid.trans hp
  obtain ⟨hcarry, hbits⟩ := no_overflow hj
  exact ⟨hcarry, wordVal_bits hbits⟩

/-! The uniform, concrete path-decomposition witness. -/
 def atSlice (k v : Nat) : Prop :=
   v < 4 ∨ (4 + 32*(k-1) ≤ v ∧ v < 4 + 32*(k+1))
 def sliceBag (k : Nat) : Finset Nat :=
   Finset.range 4 ∪ Finset.Ico (4 + 32*(k-1)) (4 + 32*(k+1))
 def Fits (k : Nat) (F : CNF) : Prop := ∀ C ∈ F, ∀ l ∈ C, atSlice k l.var

 @[simp] theorem mem_sliceBag (k v : Nat) : v ∈ sliceBag k ↔ atSlice k v := by
  simp [sliceBag, atSlice]

 theorem sliceBag_card (k : Nat) : (sliceBag k).card ≤ 68 := by
  have h := Finset.card_union_le (Finset.range 4)
    (Finset.Ico (4 + 32*(k-1)) (4 + 32*(k+1)))
  simp only [Finset.card_range, Nat.card_Ico] at h
  dsimp [sliceBag]
  omega

 theorem at_global (k v : Nat) (h : v < 4) : atSlice k v := Or.inl h
 theorem at_here (k s : Nat) (hs : s < 32) : atSlice k (addr k s) := by
  right; dsimp [addr]; omega
 theorem at_carry (k s flag : Nat) (hs : s < 32) (hf : flag < 4) :
    atSlice k (carry s flag k) := by
  by_cases hk : k = 0
  · simp [carry, hk]; exact at_global _ _ hf
  · simp only [carry, hk, if_false]
    right; dsimp [addr]; omega
 theorem at_parent (q k s c : Nat) (hk : k ≤ q) (hs : s < 32) (hc : c < 32) :
    atSlice k (parentWord q s c k) := by
  by_cases hlt : k < q
  · simp only [parentWord, hlt, if_true]; exact at_here _ _ hs
  · have : k = q := by omega
    subst k
    simpa [parentWord] using at_carry q c 0 hc (by decide)

 theorem fits_append {k : Nat} {F G : CNF} (hF : Fits k F) (hG : Fits k G) :
    Fits k (F ++ G) := by
  intro C hC l hl
  rcases List.mem_append.mp hC with hC | hC
  · exact hF C hC l hl
  · exact hG C hC l hl

 theorem fits_half {k a b q p s : Nat}
    (ha : atSlice k a) (hb : atSlice k b) (hq : atSlice k q)
    (hp : atSlice k p) (hs : atSlice k s) : Fits k (halfCNF a b q p s) := by
  simp [Fits, halfCNF, allDefs, Gate.clauses, Lit.flip, pos, neg, ha, hb, hq, hp, hs]

 theorem fits_full {k a b c q1 p1 t q2 p2 s r : Nat}
    (ha : atSlice k a) (hb : atSlice k b) (hc : atSlice k c)
    (hq1 : atSlice k q1) (hp1 : atSlice k p1) (ht : atSlice k t)
    (hq2 : atSlice k q2) (hp2 : atSlice k p2) (hs : atSlice k s)
    (hr : atSlice k r) : Fits k (fullCNF a b c q1 p1 t q2 p2 s r) := by
  simp [Fits, fullCNF, halfCNF, allDefs, Gate.clauses, Lit.flip, pos, neg,
    ha, hb, hc, hq1, hp1, ht, hq2, hp2, hs, hr]

 theorem fits_child (k : Nat) : Fits k (childSlice k) := by
  have hh : ∀ s < 32, atSlice k (addr k s) := fun s hs => at_here k s hs
  have hc0 := at_carry k 10 0 (by decide) (by decide)
  have hc1 := at_carry k 17 0 (by decide) (by decide)
  have hc2 := at_carry k 19 1 (by decide) (by decide)
  have hc3 := at_carry k 22 2 (by decide) (by decide)
  have ho : Fits k (oldAdder k) := fits_full (hh 0 (by decide)) (hh 1 (by decide)) hc0
    (hh 4 (by decide)) (hh 5 (by decide)) (hh 6 (by decide)) (hh 7 (by decide))
    (hh 8 (by decide)) (hh 9 (by decide)) (hh 10 (by decide))
  have hn : Fits k (newAdder k) := fits_full (hh 2 (by decide)) (hh 3 (by decide)) hc1
    (hh 11 (by decide)) (hh 12 (by decide)) (hh 13 (by decide)) (hh 14 (by decide))
    (hh 15 (by decide)) (hh 16 (by decide)) (hh 17 (by decide))
  have hl : Fits k (leftInc k) := fits_half (hh 0 (by decide)) hc2
    (hh 18 (by decide)) (hh 19 (by decide)) (hh 20 (by decide))
  have hr : Fits k (rightInc k) := fits_half (hh 1 (by decide)) hc3
    (hh 21 (by decide)) (hh 22 (by decide)) (hh 23 (by decide))
  have he : Fits k (eqCNF (addr k 2) (addr k 20)) := by
    simp [Fits, eqCNF, pos, neg, hh 2 (by decide), hh 20 (by decide)]
  have hf : Fits k (eqCNF (addr k 3) (addr k 23)) := by
    simp [Fits, eqCNF, pos, neg, hh 3 (by decide), hh 23 (by decide)]
  simpa [childSlice, List.append_assoc] using
    fits_append ho (fits_append hn (fits_append hl (fits_append hr (fits_append he hf))))

 theorem fits_slice (q k : Nat) (hk : k ≤ q) : Fits k (fiveSlice q k) := by
  have hp : Fits k (parentInc q k) :=
    fits_half (at_parent q k 9 10 hk (by decide) (by decide))
      (at_carry k 25 3 (by decide) (by decide))
      (at_here k 24 (by decide)) (at_here k 25 (by decide)) (at_here k 26 (by decide))
  by_cases hlt : k < q
  · simpa [fiveSlice, hlt] using fits_append (fits_child k) hp
  · simpa [fiveSlice, hlt] using hp

 theorem five_covers (q : Nat) :
    ∀ C ∈ fiveCNF q, ∃ k : Nat, k ≤ q ∧ ∀ l ∈ C, atSlice k l.var := by
  intro C hC
  have hheader : Fits 0 fiveHeader := by
    simp [Fits, fiveHeader, splitCNF, pos, neg, atSlice]
  have hfooter : Fits q (fiveFooter q) := by
    simp [Fits, fiveFooter, pos, neg,
      at_carry q 19 1 (by decide) (by decide), at_carry q 22 2 (by decide) (by decide)]
  simp only [fiveCNF, List.mem_append] at hC
  rcases hC with (hh | hb) | hf
  · exact ⟨0, by omega, hheader C hh⟩
  · obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp hb
    have hk' : k ≤ q := by have := List.mem_range.mp hk; omega
    exact ⟨k, hk', fits_slice q k hk' C hmem⟩
  · exact ⟨q, le_rfl, hfooter C hf⟩

 def fiveStrip (q : Nat) : StripWitness (fiveCNF q) 68 (q+1) where
   bags := fun i => sliceBag i.val
   size := fun i => sliceBag_card i.val
   covers := by
     intro C hC
     obtain ⟨k, hk, hfit⟩ := five_covers q C hC
     exact ⟨⟨k, by omega⟩, fun l hl => (mem_sliceBag k l.var).mpr (hfit l hl)⟩
   interval := by
     intro v i j k hij hjk hvi hvk
     simp only [mem_sliceBag, atSlice] at hvi hvk ⊢
     rcases hvi with hv | ⟨hloi, hhii⟩
     · exact Or.inl hv
     rcases hvk with hv | ⟨hlok, hhik⟩
     · exact Or.inl hv
     right
     have hi' : i.val ≤ j.val := hij
     have hk' : j.val ≤ k.val := hjk
     constructor <;> omega

/-- Every requested bit clause has an actual linear-length exact-resolution
proof (possibly of a stronger subclause). No arithmetic step is left in it. -/
theorem five_bit_compiled (q k : Nat) (hk : k < q+1) (direction : Bool) :
    let T : Clause := if direction then
      {neg (parentWord q 16 17 k), pos (addr k 26)} else
      {pos (parentWord q 16 17 k), neg (addr k 26)}
    ∃ C : Clause, C ⊆ T ∧ ∃ π : ResolutionDerivation (fiveCNF q) C,
      π.steps.length ≤ (68 * 2 ^ 280) * (q+2) := by
  dsimp
  let T : Clause := if direction then
      {neg (parentWord q 16 17 k), pos (addr k 26)} else
      {pos (parentWord q 16 17 k), neg (addr k 26)}
  have hne : parentWord q 16 17 k ≠ addr k 26 := by
    by_cases h : k < q
    · simp only [parentWord, if_pos h, addr]
      omega
    · have hq : k = q := by omega
      subst k
      by_cases hz : q = 0
      · subst q
        decide
      · simp only [parentWord, lt_irrefl, if_false, carry, hz, addr]
        omega
  have ht : NonTautological T := by
    cases direction <;> simp [T, NonTautological, Lit.flip, pos, neg, hne, Ne.symm hne]
  have hw : T.card ≤ 2 := by cases direction <;> simp [T]
  have he : Entails (fiveCNF q) T := by
    intro σ hσ
    have hi := (five_semantic q σ hσ).2 k hk
    cases direction <;> simp [T] <;> tauto
  -- Use the explicit constant of the proof, rather than an unspecified witness.
  exact boundedStripCompiler_explicit 68 (fiveCNF q) T (q+1) ht hw (fiveStrip q) he

 theorem five_overflow_compiled (q : Nat) :
    ∃ C : Clause, C ⊆ ({neg (carry 25 3 (q+1))} : Clause) ∧
      ∃ π : ResolutionDerivation (fiveCNF q) C,
        π.steps.length ≤ (68 * 2 ^ 280) * (q+2) := by
  apply boundedStripCompiler_explicit 68 (fiveCNF q) _ (q+1)
  · simp [NonTautological, Lit.flip, pos, neg]
  · simp
  · exact fiveStrip q
  · intro σ hσ
    simpa using (five_semantic q σ hσ).1

end
end Ripple
end PHPER


/-! Module: CapacityRipple -/

/-! An explicit adder/three-comparator capacity CNF.
The only numeric parameter constraint is that the three CONSTANT bounds add.
All gate semantics and clausal entailment are proved in the source below.
This source has not been compiled in the authoring environment. -/
namespace PHPER
namespace Ripple
noncomputable section
open scoped Classical BigOperators

 def constVal (b : Nat → Bool) (w : Nat) : Nat :=
   ∑ k ∈ Finset.range w, 2 ^ k * bit (b k)
 @[simp] theorem constVal_zero (b : Nat → Bool) : constVal b 0 = 0 := by simp [constVal]
 theorem constVal_succ (b : Nat → Bool) (w : Nat) :
   constVal b (w+1) = constVal b w + 2 ^ w * bit (b w) := by
   simp [constVal, Finset.sum_range_succ]
 theorem constVal_lt (b : Nat → Bool) (w : Nat) : constVal b w < 2 ^ w := by
   induction w with
   | zero => simp
   | succ w ih =>
       rw [constVal_succ, pow_succ]
       have h := Nat.mul_le_mul_left (2 ^ w) (bit_le_one (b w))
       nlinarith

/-- Correctness of the LSB-first strict-greater-than comparator recurrence. -/
 theorem comparator_semantic {σ : Valuation} {input g : Nat → Nat}
    {bound : Nat → Bool} {w : Nat} (hz : ¬ σ (g 0))
    (hs : ∀ k < w, σ (g (k+1)) ↔
      if bound k then σ (input k) ∧ σ (g k) else σ (input k) ∨ σ (g k)) :
    σ (g w) ↔ constVal bound w < wordVal σ input w := by
   revert hs
   induction w with
   | zero => intro _; simp [hz]
   | succ w ih =>
       intro hs
       have hp := ih (fun k hk => hs k (by omega))
       have he := hs w (by omega)
       have hx := wordVal_lt σ input w
       have hb := constVal_lt bound w
       rw [constVal_succ, wordVal_succ]
       cases hbit : bound w <;> by_cases hinput : σ (input w)
       · simp [hbit,hinput] at he
         simp [he,hbit,hinput,wireBit,bit] <;> omega
       · simp [hbit,hinput] at he
         rw [he, hp]
         simp [hbit,hinput,wireBit,bit]
       · simp [hbit,hinput] at he
         rw [he, hp]
         simp [hbit,hinput,wireBit,bit]
       · simp [hbit,hinput] at he
         simp [he,hbit,hinput,wireBit,bit] <;> omega

 def cmpGate (input previous output : Nat) (boundBit : Bool) : Gate :=
   ⟨if boundBit then .conj else .disj, output, pos input, pos previous⟩

 theorem cmpGate_semantic {σ : Valuation} {a p g : Nat} {b : Bool}
    (h : (cmpGate a p g b).clauses.Sat σ) :
    σ g ↔ if b then σ a ∧ σ p else σ a ∨ σ p := by
   have he := (gate_clauses_iff _ σ).mp h
   cases b <;> simpa [cmpGate, Gate.meaning] using he

 def capAdder (k : Nat) : CNF :=
   fullCNF (addr k 0) (addr k 1) (carry 8 0 k)
     (addr k 2) (addr k 3) (addr k 4) (addr k 5) (addr k 6) (addr k 7) (addr k 8)
 def capLeft (A : Nat → Bool) (k : Nat) : CNF :=
   (cmpGate (addr k 0) (carry 9 0 k) (addr k 9) (A k)).clauses
 def capRight (B : Nat → Bool) (k : Nat) : CNF :=
   (cmpGate (addr k 1) (carry 10 0 k) (addr k 10) (B k)).clauses
 def capParent (q : Nat) (P : Nat → Bool) (k : Nat) : CNF :=
   (cmpGate (parentWord q 7 8 k) (carry 11 0 k) (addr k 11) (P k)).clauses
 def capSlice (q : Nat) (A B P : Nat → Bool) (k : Nat) : CNF :=
   (if k < q then capAdder k ++ capLeft A k ++ capRight B k else []) ++ capParent q P k
 def capacityCNF (q : Nat) (A B P : Nat → Bool) : CNF :=
   ([{neg 0}] ++ (List.range (q+1)).flatMap (capSlice q A B P)) ++
     [{neg (carry 9 0 q)}, {neg (carry 10 0 q)}]

 theorem cap_slice_sat {q k : Nat} {A B P : Nat → Bool} {σ : Valuation}
    (hk : k < q+1) (h : (capacityCNF q A B P).Sat σ) :
    (capSlice q A B P k).Sat σ := by
   apply sat_of_subcnf ?_ h
   intro C hC
   have hm : C ∈ (List.range (q+1)).flatMap (capSlice q A B P) :=
     List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hC⟩
   simp [capacityCNF, hm]

 theorem cap_adder_sat {q k : Nat} {A B P : Nat → Bool} {σ : Valuation}
    (hk : k < q) (h : (capacityCNF q A B P).Sat σ) : (capAdder k).Sat σ := by
   apply sat_of_subcnf ?_ (cap_slice_sat (k := k) (by omega) h)
   intro C hC; simp [capSlice, hk, hC]
 theorem cap_left_sat {q k : Nat} {A B P : Nat → Bool} {σ : Valuation}
    (hk : k < q) (h : (capacityCNF q A B P).Sat σ) : (capLeft A k).Sat σ := by
   apply sat_of_subcnf ?_ (cap_slice_sat (k := k) (by omega) h)
   intro C hC; simp [capSlice, hk, hC]
 theorem cap_right_sat {q k : Nat} {A B P : Nat → Bool} {σ : Valuation}
    (hk : k < q) (h : (capacityCNF q A B P).Sat σ) : (capRight B k).Sat σ := by
   apply sat_of_subcnf ?_ (cap_slice_sat (k := k) (by omega) h)
   intro C hC; simp [capSlice, hk, hC]
 theorem cap_parent_sat {q k : Nat} {A B P : Nat → Bool} {σ : Valuation}
    (hk : k < q+1) (h : (capacityCNF q A B P).Sat σ) : (capParent q P k).Sat σ :=
   ((sat_append _ _ _).mp (cap_slice_sat hk h)).2

 theorem capacity_semantic (q : Nat) (A B P : Nat → Bool)
    (hconstant : constVal P (q+1) = constVal A q + constVal B q)
    (σ : Valuation) (h : (capacityCNF q A B P).Sat σ) :
    ¬ σ (carry 11 0 (q+1)) := by
   have hz : ¬ σ 0 := by
     have hs : ({neg 0} : Clause).Sat σ := h _ (by simp [capacityCNF])
     simpa using hs
   have hL : ¬ σ (carry 9 0 q) := by
     have hs : ({neg (carry 9 0 q)} : Clause).Sat σ := h _ (by simp [capacityCNF])
     simpa using hs
   have hR : ¬ σ (carry 10 0 q) := by
     have hs : ({neg (carry 10 0 q)} : Clause).Sat σ := h _ (by simp [capacityCNF])
     simpa using hs
   have cL := comparator_semantic (input := fun k => addr k 0) (g := carry 9 0)
     (bound := A) (w := q) (σ := σ) (by simpa [carry] using hz) (by
       intro k hk
       have he := cmpGate_semantic (cap_left_sat hk h)
       simpa [capLeft, carry] using he)
   have cR := comparator_semantic (input := fun k => addr k 1) (g := carry 10 0)
     (bound := B) (w := q) (σ := σ) (by simpa [carry] using hz) (by
       intro k hk
       have he := cmpGate_semantic (cap_right_sat hk h)
       simpa [capRight, carry] using he)
   have cP := comparator_semantic (input := parentWord q 7 8) (g := carry 11 0)
     (bound := P) (w := q+1) (σ := σ) (by simpa [carry] using hz) (by
       intro k hk
       have he := cmpGate_semantic (cap_parent_sat hk h)
       simpa [capParent, carry] using he)
   have hadd := ripple_add (a := fun k => addr k 0) (b := fun k => addr k 1)
     (s := fun k => addr k 7) (c := carry 8 0) (w := q) (σ := σ) (by
       intro k hk
       have he := full_value (cap_adder_sat hk h)
       simpa [capAdder, carry] using he)
   have hsum : wordVal σ (parentWord q 7 8) (q+1) =
       wordVal σ (fun k => addr k 0) q + wordVal σ (fun k => addr k 1) q := by
     rw [parentWord_value]
     simpa [carry, wireBit, hz] using hadd.symm
   intro hp
   have hc := cP.mp hp
   have hl : wordVal σ (fun k => addr k 0) q ≤ constVal A q := by
     by_contra hx; apply hL; exact cL.mpr (by omega)
   have hr : wordVal σ (fun k => addr k 1) q ≤ constVal B q := by
     by_contra hx; apply hR; exact cR.mpr (by omega)
   omega

 theorem fits_cmp {k a p g : Nat} {b : Bool}
    (ha : atSlice k a) (hp : atSlice k p) (hg : atSlice k g) :
    Fits k (cmpGate a p g b).clauses := by
   cases b <;> simp [Fits, cmpGate, Gate.clauses, pos, neg, Lit.flip, ha, hp, hg]

 theorem fits_cap_slice (q k : Nat) (A B P : Nat → Bool) (hk : k ≤ q) :
    Fits k (capSlice q A B P k) := by
   have hh : ∀ s < 32, atSlice k (addr k s) := fun s hs => at_here k s hs
   have hc : ∀ s < 32, atSlice k (carry s 0 k) :=
     fun s hs => at_carry k s 0 hs (by decide)
   have hp : Fits k (capParent q P k) := fits_cmp
     (at_parent q k 7 8 hk (by decide) (by decide)) (hc 11 (by decide)) (hh 11 (by decide))
   by_cases hlt : k < q
   · have ha : Fits k (capAdder k) := fits_full
       (hh 0 (by decide)) (hh 1 (by decide)) (hc 8 (by decide))
       (hh 2 (by decide)) (hh 3 (by decide)) (hh 4 (by decide)) (hh 5 (by decide))
       (hh 6 (by decide)) (hh 7 (by decide)) (hh 8 (by decide))
     have hL : Fits k (capLeft A k) := fits_cmp (hh 0 (by decide)) (hc 9 (by decide)) (hh 9 (by decide))
     have hR : Fits k (capRight B k) := fits_cmp (hh 1 (by decide)) (hc 10 (by decide)) (hh 10 (by decide))
     simpa [capSlice, hlt, List.append_assoc] using
       fits_append (fits_append ha (fits_append hL hR)) hp
   · simpa [capSlice, hlt] using hp

 def capacityStrip (q : Nat) (A B P : Nat → Bool) :
    StripWitness (capacityCNF q A B P) 68 (q+1) where
   bags := fun i => sliceBag i.val
   size := fun i => sliceBag_card i.val
   covers := by
     intro C hC
     simp only [capacityCNF, List.mem_append] at hC
     rcases hC with (hzero | hbody) | hlast
     · have he : C = {neg 0} := by simpa using hzero
       subst C
       refine ⟨⟨0, by omega⟩, ?_⟩
       intro l hl
       have he : l = neg 0 := by simpa using hl
       subst l; simp [sliceBag, neg]
     · obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp hbody
       have hk' : k ≤ q := by have := List.mem_range.mp hk; omega
       refine ⟨⟨k, by omega⟩, ?_⟩
       intro l hl
       exact (mem_sliceBag _ _).mpr (fits_cap_slice q k A B P hk' C hmem l hl)
     · refine ⟨⟨q, by omega⟩, ?_⟩
       intro l hl
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
       rcases hlast with rfl | rfl
       · have he : l = neg (carry 9 0 q) := by simpa using hl
         subst l
         exact (mem_sliceBag _ _).mpr (at_carry q 9 0 (by decide) (by decide))
       · have he : l = neg (carry 10 0 q) := by simpa using hl
         subst l
         exact (mem_sliceBag _ _).mpr (at_carry q 10 0 (by decide) (by decide))
   interval := (fiveStrip q).interval

 theorem capacity_compiled (q : Nat) (A B P : Nat → Bool)
    (hconstant : constVal P (q+1) = constVal A q + constVal B q) :
    ∃ C : Clause, C ⊆ ({neg (carry 11 0 (q+1))} : Clause) ∧
      ∃ π : ResolutionDerivation (capacityCNF q A B P) C,
        π.steps.length ≤ (68 * 2 ^ 280) * (q+2) := by
   apply boundedStripCompiler_explicit 68 (capacityCNF q A B P) _ (q+1)
   · simp [NonTautological, Lit.flip, pos, neg]
   · simp
   · exact capacityStrip q A B P
   · intro σ hσ
     simpa using capacity_semantic q A B P hconstant σ hσ

end
end Ripple
end PHPER


/-! Module: LocalComposition -/

/-!
# Strengthened interfaces and DAG-style batching

The strip compiler returns subclauses. Theorems below explain how subsequent
local calls use those stronger clauses without inserting weakening steps, and
how separately compiled targets are concatenated at additive resolution cost.
UNCOMPILED source draft.
-/
namespace PHPER
noncomputable section

/-- G substitutes available subclauses for the clauses of F, and contains no
unaccounted extra clauses. The two directions serve different purposes:
`covers` transports the layout; `supplies` transports semantic entailment. -/
structure Strengthens (G F : CNF) : Prop where
  covers : ∀ D ∈ G, ∃ C ∈ F, D ⊆ C
  supplies : ∀ C ∈ F, ∃ D ∈ G, D ⊆ C

 theorem Strengthens.sat {F G : CNF} (h : Strengthens G F)
    {σ : Valuation} (hs : G.Sat σ) : F.Sat σ := by
  intro C hC
  obtain ⟨D, hD, hDC⟩ := h.supplies C hC
  exact StripCompiler.sat_of_subset hDC (hs D hD)

 def StripWitness.strengthen {F G : CNF} {b w : Nat}
    (hw : StripWitness F b w) (h : Strengthens G F) : StripWitness G b w where
  bags := hw.bags
  size := hw.size
  interval := hw.interval
  covers := by
    intro D hD
    obtain ⟨C, hC, hDC⟩ := h.covers D hD
    obtain ⟨i, hi⟩ := hw.covers C hC
    exact ⟨i, fun l hl => hi l (hDC hl)⟩

 theorem strengthened_strip_compilation {F G : CNF} {b w : Nat}
    (hw : StripWitness F b w) (hG : Strengthens G F)
    (T : Clause) (hn : NonTautological T) (ht : T.card ≤ 2)
    (he : Entails F T) :
    ∃ C : Clause, C ⊆ T ∧ ∃ π : ResolutionDerivation G C,
      π.steps.length ≤ (b * 2 ^ (4 * (b+2))) * (w+1) := by
  apply boundedStripCompiler_explicit b G T w hn ht (hw.strengthen hG)
  intro σ hσ
  exact he σ (hG.sat hσ)

/-- Compile a finite list of targets against a common available database.
Every earlier proof and every earlier output remains available. No proof-tree
unrolling occurs, and stronger outputs are retained as such. -/
theorem batch_derivations (F : CNF) (targets : List Clause) (budget : Nat)
    (h : ∀ T ∈ targets, ∃ C : Clause, C ⊆ T ∧
      ∃ π : ResolutionDerivation F C, π.steps.length ≤ budget) :
    ∃ ss : List Step, ValidSteps F ss ∧ ss.length ≤ budget * targets.length ∧
      ∀ T ∈ targets, ∃ C : Clause, C ⊆ T ∧ C ∈ run F ss := by
  revert h
  induction targets with
  | nil => intro _; exact ⟨[], .nil F, by simp, by simp⟩
  | cons T ts ih =>
      intro h
      obtain ⟨C, hCT, π, hπ⟩ := h T (by simp)
      obtain ⟨qs, hqs, hqcost, hqout⟩ := ih (fun U hU => h U (by simp [hU]))
      have hF : ∀ D ∈ F, D ∈ run F π.steps := fun D hD => mem_run_of_mem hD
      have hqs' : ValidSteps (run F π.steps) qs := hqs.mono hF
      refine ⟨π.steps ++ qs, π.valid.append hqs', ?_, ?_⟩
      · rw [List.length_append, List.length_cons]
        nlinarith
      · intro U hU
        rcases List.mem_cons.mp hU with he | hU
        · subst U
          refine ⟨C, hCT, ?_⟩
          rw [run_append]
          exact mem_run_of_mem π.output
        · obtain ⟨D, hDU, hD⟩ := hqout U hU
          refine ⟨D, hDU, ?_⟩
          rw [run_append]
          exact run_mono hF D hD

namespace Ripple

 def fiveTargets (q : Nat) : List Clause :=
   ((List.range (q+1)).flatMap (fun k =>
     [{neg (parentWord q 16 17 k), pos (addr k 26)},
      {pos (parentWord q 16 17 k), neg (addr k 26)}])) ++
     [{neg (carry 25 3 (q+1))}]

 theorem fiveTargets_length (q : Nat) : (fiveTargets q).length = 2*q+3 := by
  have hflat : ((List.range (q+1)).flatMap (fun k =>
     [({neg (parentWord q 16 17 k), pos (addr k 26)} : Clause),
      {pos (parentWord q 16 17 k), neg (addr k 26)}])).length = (q+1)*2 := by
    have he := length_flatMap_constant (List.range (q+1)) (fun k =>
      [({neg (parentWord q 16 17 k), pos (addr k 26)} : Clause),
       {pos (parentWord q 16 17 k), neg (addr k 26)}]) 2 (by
        intro k hk; rfl)
    simpa only [List.length_range] using he
  simp only [fiveTargets, List.length_append, List.length_singleton]
  rw [hflat]
  omega

 theorem five_targets_compilable (q : Nat) :
    ∀ T ∈ fiveTargets q, ∃ C : Clause, C ⊆ T ∧
      ∃ π : ResolutionDerivation (fiveCNF q) C,
        π.steps.length ≤ (68 * 2 ^ 280) * (q+2) := by
  intro T hT
  rcases List.mem_append.mp hT with hb | ho
  · obtain ⟨k, hk, hmem⟩ := List.mem_flatMap.mp hb
    have hk' := List.mem_range.mp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact five_bit_compiled q k hk' true
    · exact five_bit_compiled q k hk' false
  · have he : T = {neg (carry 25 3 (q+1))} := by simpa using ho
    subst T
    exact five_overflow_compiled q

/-- A full local interface has a quadratic-in-bit-width exact resolution budget. -/
theorem five_interface_compiled (q : Nat) :
    ∃ ss : List Step, ValidSteps (fiveCNF q) ss ∧
      ss.length ≤ (3 * (68 * 2 ^ 280)) * (q+2)^2 ∧
      ∀ T ∈ fiveTargets q, ∃ C : Clause, C ⊆ T ∧ C ∈ run (fiveCNF q) ss := by
  obtain ⟨ss, hs, hcost, hout⟩ := batch_derivations (fiveCNF q) (fiveTargets q)
    ((68 * 2 ^ 280)*(q+2)) (five_targets_compilable q)
  refine ⟨ss, hs, ?_, hout⟩
  rw [fiveTargets_length] at hcost
  have hineq : 2*q+3 ≤ 3*(q+2) := by omega
  have hmul := Nat.mul_le_mul_left ((68 * 2 ^ 280)*(q+2)) hineq
  calc
    ss.length ≤ (68 * 2 ^ 280)*(q+2)*(3*(q+2)) := hcost.trans hmul
    _ = _ := by rw [pow_two]; ac_rfl

/-- The existing perfect-tree summation now has a concrete local coefficient.
This is a COST corollary, not a construction of the entire PHP refutation. -/
theorem transition_tree_budget (n : Nat) (hn : 1 ≤ n) :
    ∃ h : Nat, n ≤ 2 ^ h ∧
      (n+1) * ((3 * (68 * 2 ^ 280)) * perfectWork h) ≤
        (264 * (68 * 2 ^ 280)) * n^2 := by
  obtain ⟨h, hpad, hwork⟩ := padded_tree_work_bound n hn
  refine ⟨h, hpad, ?_⟩
  have hc := padded_all_stages_budget n (3 * (68 * 2 ^ 280)) (perfectWork h) hn hwork
  nlinarith

end Ripple
end
end PHPER


/-! Module: Renaming -/

/-!
# Injective local-to-global renaming and installation

This transports compiled local resolution programs without changing their
length. It does NOT allocate a global ER circuit or prove extension freshness.
The fresh global allocation and availability of local premises are separate
obligations in the unfinished full PHP generator. UNCOMPILED proof scripts.
-/
namespace PHPER

 def renameLit (f : Nat → Nat) (l : Lit) : Lit := ⟨f l.var, l.positive⟩
 def renameClause (f : Nat → Nat) (C : Clause) : Clause := C.image (renameLit f)
 def renameCNF (f : Nat → Nat) (F : CNF) : CNF := F.map (renameClause f)
 def renameStep (f : Nat → Nat) (s : Step) : Step :=
    ⟨renameClause f s.left, renameClause f s.right, f s.pivot⟩

 @[simp] theorem renameLit_pos (f : Nat → Nat) (p : Nat) :
    renameLit f (pos p) = pos (f p) := rfl
 @[simp] theorem renameLit_neg (f : Nat → Nat) (p : Nat) :
    renameLit f (neg p) = neg (f p) := rfl

 theorem renameLit_injective {f : Nat → Nat} (hf : Function.Injective f) :
    Function.Injective (renameLit f) := by
  intro l k h
  cases l with
  | mk v a =>
    cases k with
    | mk u b =>
      have hv : f v = f u := congrArg Lit.var h
      have hab : a = b := congrArg Lit.positive h
      have hvu := hf hv
      subst u
      subst b
      rfl

 theorem renameClause_erase {f : Nat → Nat} (hf : Function.Injective f)
    (C : Clause) (l : Lit) :
    renameClause f (C.erase l) = (renameClause f C).erase (renameLit f l) := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨a, ha, hak⟩ := Finset.mem_image.mp hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_image.mpr ⟨a, (Finset.mem_erase.mp ha).2, hak⟩⟩
    intro he
    apply (Finset.mem_erase.mp ha).1
    exact renameLit_injective hf (hak.trans he)
  · intro hk
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
    obtain ⟨a, ha, hak⟩ := Finset.mem_image.mp hm
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_erase.mpr ⟨?_, ha⟩, hak⟩
    intro he
    subst a
    exact hne hak.symm

 theorem rename_resolvent {f : Nat → Nat} (hf : Function.Injective f)
    (p : Nat) (A B : Clause) :
    renameClause f (resolvent p A B) =
      resolvent (f p) (renameClause f A) (renameClause f B) := by
  unfold resolvent
  calc
    renameClause f (A.erase (pos p) ∪ B.erase (neg p)) =
        renameClause f (A.erase (pos p)) ∪ renameClause f (B.erase (neg p)) := by
      simp only [renameClause, Finset.image_union]
    _ = _ := by
      rw [renameClause_erase hf, renameClause_erase hf, renameLit_pos, renameLit_neg]

 theorem renameStep_conclusion {f : Nat → Nat} (hf : Function.Injective f)
    (s : Step) :
    (renameStep f s).conclusion = renameClause f s.conclusion :=
  (rename_resolvent hf s.pivot s.left s.right).symm

 theorem rename_valid_step {f : Nat → Nat} {D : CNF} {s : Step}
    (h : s.Valid D) : (renameStep f s).Valid (renameCNF f D) := by
  refine ⟨List.mem_map.mpr ⟨s.left, h.1, rfl⟩,
    List.mem_map.mpr ⟨s.right, h.2.1, rfl⟩, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨pos s.pivot, h.2.2.1, rfl⟩
  · exact Finset.mem_image.mpr ⟨neg s.pivot, h.2.2.2, rfl⟩

 theorem rename_valid {f : Nat → Nat} (hf : Function.Injective f)
    {D : CNF} {ss : List Step} (h : ValidSteps D ss) :
    ValidSteps (renameCNF f D) (ss.map (renameStep f)) := by
  induction h with
  | nil => exact .nil _
  | @cons D s ss hh ht ih =>
      apply ValidSteps.cons (rename_valid_step hh)
      simpa only [renameCNF, List.map_cons, renameStep_conclusion hf] using ih

 theorem rename_run {f : Nat → Nat} (hf : Function.Injective f)
    (D : CNF) (ss : List Step) :
    run (renameCNF f D) (ss.map (renameStep f)) = renameCNF f (run D ss) := by
  induction ss generalizing D with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, run, renameStep_conclusion hf]
      exact ih (s.conclusion :: D)

/-- Installation needs available renamed premises, not duplicated proofs of
those premises. It preserves exact resolution count. -/
 theorem install_local {F : CNF} {C : Clause} (pi : ResolutionDerivation F C)
    (f : Nat → Nat) (hf : Function.Injective f) (D : CNF)
    (ha : ∀ A ∈ renameCNF f F, A ∈ D) :
    ∃ qs : List Step, ValidSteps D qs ∧ qs.length = pi.steps.length ∧
      renameClause f C ∈ run D qs := by
  let qs := pi.steps.map (renameStep f)
  have hv : ValidSteps D qs := (rename_valid hf pi.valid).mono ha
  have ho : renameClause f C ∈
      run (renameCNF f F) (pi.steps.map (renameStep f)) := by
    rw [rename_run hf]
    exact List.mem_map.mpr ⟨C, pi.output, rfl⟩
  exact ⟨qs, hv, by simp [qs], run_mono ha _ ho⟩

end PHPER


/-! Module: SourceLowerBound -/

/-! Backwards extraction of small source sets, without an ancestor graph. -/
namespace PHPER

theorem derivation_support {D : CNF} {ss : List Step} {C : Clause}
    (h : ValidSteps D ss) (hc : C ∈ run D ss) :
    ∃ A : Finset Clause, (∀ a ∈ A, a ∈ D) ∧ A.card ≤ ss.length + 1 ∧
      (∀ σ : Valuation, (∀ a ∈ A, a.Sat σ) → C.Sat σ) := by
  classical
  induction h with
  | nil D =>
      refine ⟨{C}, ?_, by simp, ?_⟩
      · intro a ha
        have he : a = C := Finset.mem_singleton.mp ha
        subst a
        exact hc
      · intro σ hs
        exact hs C (by simp)
  | @cons D s ss hh ht ih =>
      obtain ⟨A, hA, hcard, hsem⟩ := ih hc
      by_cases hm : s.conclusion ∈ A
      · let B := insert s.left (insert s.right (A.erase s.conclusion))
        refine ⟨B, ?_, ?_, ?_⟩
        · intro a ha
          simp only [B, Finset.mem_insert, Finset.mem_erase] at ha
          rcases ha with rfl | rfl | ⟨hne,ha⟩
          · exact hh.1
          · exact hh.2.1
          · exact (List.mem_cons.mp (hA a ha)).resolve_left hne
        · have he := Finset.card_erase_add_one hm
          have hi := Finset.card_insert_le s.left (insert s.right (A.erase s.conclusion))
          have hj := Finset.card_insert_le s.right (A.erase s.conclusion)
          simp only [List.length_cons]
          change (insert s.left (insert s.right (A.erase s.conclusion))).card ≤ ss.length + 1 + 1
          omega
        · intro σ hs
          have hl : s.left.Sat σ := hs _ (by simp [B])
          have hr : s.right.Sat σ := hs _ (by simp [B])
          have hconc : s.conclusion.Sat σ := resolution_sound hl hr
          apply hsem σ
          intro a ha
          by_cases he : a = s.conclusion
          · simpa [he] using hconc
          · exact hs a (by simp [B,he,ha])
      · refine ⟨A, ?_, ?_, hsem⟩
        · intro a ha
          apply (List.mem_cons.mp (hA a ha)).resolve_left
          intro he
          exact hm (he ▸ ha)
        · simp only [List.length_cons]
          omega

def Essential (F : CNF) : Prop :=
  ∀ C ∈ F, ∃ σ : Valuation, ∀ D ∈ F, D ≠ C → D.Sat σ

theorem essential_source_bound {F : CNF} (hess : Essential F) (π : Refutation F) :
    F.toFinset.card ≤ π.resolutionCount + 1 := by
  classical
  obtain ⟨A,hA,hcount,hsat⟩ := derivation_support π.valid π.empty
  have hsub : F.toFinset ⊆ A := by
    intro C hC
    have hCF : C ∈ F := List.mem_toFinset.mp hC
    by_contra hCA
    obtain ⟨σ,hσ⟩ := hess C hCF
    let G : CNF := F.filter (fun D => decide (D ≠ C))
    have hG : G.Sat σ := by
      intro D hD
      have hh : D ∈ F ∧ D ≠ C := by simpa [G] using hD
      exact hσ D hh.1 hh.2
    have hbound : VarBound G π.next := by
      intro D hD l hl
      exact π.bounded D (List.mem_filter.mp hD).1 l hl
    obtain ⟨τ,hτ⟩ := extension_conservative hbound π.fresh ⟨σ,hG⟩
    apply sat_empty τ
    apply hsat τ
    intro D hD
    rcases List.mem_append.mp (hA D hD) with hf | he
    · have hne : D ≠ C := by intro he; subst D; exact hCA hD
      exact hτ D (List.mem_append.mpr (Or.inl (by simp [G,hf,hne])))
    · exact hτ D (List.mem_append.mpr (Or.inr he))
  exact (Finset.card_le_card hsub).trans hcount

theorem essential_nodup_bound {F : CNF} (hess : Essential F) (hnd : F.Nodup)
    (π : Refutation F) : F.length - 1 ≤ π.resolutionCount := by
  have h := essential_source_bound hess π
  rw [List.toFinset_card_of_nodup hnd] at h
  omega

end PHPER


/-! Re-run the axiom audit; sorryAx is not an acceptable dependency. -/
#print axioms PHPER.resolution_sound
#print axioms PHPER.extension_conservative
#print axioms PHPER.Refutation.sound
#print axioms PHPER.checkER_sound
#print axioms PHPER.checkER_resolution_bound
#print axioms PHPER.supportSteps_valid
#print axioms PHPER.drainSteps_valid
#print axioms PHPER.drainSteps_result
#print axioms PHPER.padded_tree_work_bound
#print axioms PHPER.boundedStripCompiler_explicit
#print axioms PHPER.boundedStripCompiler
#print axioms PHPER.StripCompiler.compile_cover
#print axioms PHPER.StripCompiler.lift_model
#print axioms PHPER.Ripple.five_semantic
#print axioms PHPER.Ripple.five_bit_compiled
#print axioms PHPER.Ripple.five_overflow_compiled
#print axioms PHPER.Ripple.capacity_compiled
#print axioms PHPER.Ripple.five_interface_compiled
#print axioms PHPER.Ripple.transition_tree_budget
#print axioms PHPER.install_local
#print axioms PHPER.derivation_support
#print axioms PHPER.essential_source_bound
#print axioms PHPER.essential_nodup_bound


namespace PHPER
def xVar (n i h : Nat) : Nat := i * n + h + 1
def rowClause (n i : Nat) : Clause :=
  ((List.range n).map (fun h => pos (xVar n i h))).toFinset
def holeBlock (n q : Nat) : CNF :=
  (List.range q).flatMap (fun p =>
    (List.range n).map (fun h => collision (xVar n p h) (xVar n q h)))
def holesUpTo (n : Nat) : Nat → CNF
  | 0 => []
  | q + 1 => holesUpTo n q ++ holeBlock n (q + 1)
def pairwisePHP (n : Nat) : CNF :=
  (List.range (n + 1)).map (rowClause n) ++ holesUpTo n n
def triangular : Nat → Nat
  | 0 => 0
  | n + 1 => triangular n + (n + 1)
theorem two_mul_triangular (n : Nat) : 2 * triangular n = n * (n + 1) := by
  induction n with
  | zero => simp [triangular]
  | succ n ih => simp only [triangular]; nlinarith
@[simp] theorem holeBlock_length (n q : Nat) :
    (holeBlock n q).length = q * n := by
  unfold holeBlock
  rw [length_flatMap_constant (k := n)]
  · simp
  · intro p hp
    simp
@[simp] theorem holesUpTo_length (n q : Nat) :
    (holesUpTo n q).length = n * triangular q := by
  induction q with
  | zero => simp [holesUpTo, triangular]
  | succ q ih => simp [holesUpTo, triangular, ih, Nat.mul_add, Nat.mul_comm]
theorem pairwisePHP_clause_count (n : Nat) :
    (pairwisePHP n).length = (n + 1) + n * triangular n := by
  simp [pairwisePHP]
theorem input_count_doubled (n : Nat) :
    2 * (pairwisePHP n).length = n ^ 3 + n ^ 2 + 2 * n + 2 := by
  rw [pairwisePHP_clause_count]
  have ht := congrArg (fun t : Nat => n * t) (two_mul_triangular n)
  nlinarith

theorem xVar_inj {n i j h k : Nat} (hh : h < n) (hk : k < n)
    (he : xVar n i h = xVar n j k) : i = j ∧ h = k := by
  have hij : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · have hm := Nat.mul_le_mul_right n (show i+1 ≤ j by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hm
      unfold xVar at he
      omega
    · have hm := Nat.mul_le_mul_right n (show j+1 ≤ i by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hm
      unfold xVar at he
      omega
  subst j
  exact ⟨rfl, by unfold xVar at he; omega⟩
theorem mem_row_iff {n i : Nat} {l : Lit} :
    l ∈ rowClause n i ↔ ∃ h < n, pos (xVar n i h) = l := by
  simp [rowClause, List.mem_map]
theorem holeBlock_mem {n q : Nat} {C : Clause} :
    C ∈ holeBlock n q ↔ ∃ p < q, ∃ h < n, C = collision (xVar n p h) (xVar n q h) := by
  simp [holeBlock, List.mem_flatMap, List.mem_map, eq_comm]
theorem holesUpTo_mem {n m : Nat} {C : Clause} :
    C ∈ holesUpTo n m ↔
      ∃ p q h : Nat, p < q ∧ q ≤ m ∧ h < n ∧ C = collision (xVar n p h) (xVar n q h) := by
  induction m with
  | zero => simp [holesUpTo]
  | succ m ih =>
    rw [holesUpTo, List.mem_append, ih, holeBlock_mem]
    constructor
    · rintro (⟨p,q,h,hpq,hqm,hh,rfl⟩ | ⟨p,hp,h,hh,rfl⟩)
      · exact ⟨p,q,h,hpq,by omega,hh,rfl⟩
      · exact ⟨p,m+1,h,hp,by omega,hh,rfl⟩
    · rintro ⟨p,q,h,hpq,hqm,hh,rfl⟩
      by_cases hq : q ≤ m
      · exact Or.inl ⟨p,q,h,hpq,hq,hh,rfl⟩
      · have : q = m+1 := by omega
        subst q
        exact Or.inr ⟨p,hpq,h,hh,rfl⟩
theorem row_mem {n i : Nat} (hi : i ≤ n) : rowClause n i ∈ pairwisePHP n := by
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
theorem collision_mem {n p q h : Nat} (hpq : p < q) (hq : q ≤ n) (hh : h < n) :
    collision (xVar n p h) (xVar n q h) ∈ pairwisePHP n :=
  List.mem_append.mpr (Or.inr (holesUpTo_mem.mpr ⟨p,q,h,hpq,hq,hh,rfl⟩))
theorem row_inj {n i j : Nat} (hn : 0 < n)
    (he : rowClause n i = rowClause n j) : i = j := by
  have hm : pos (xVar n i 0) ∈ rowClause n i := mem_row_iff.mpr ⟨0,hn,rfl⟩
  rw [he] at hm
  obtain ⟨h,hh,he'⟩ := mem_row_iff.mp hm
  exact (xVar_inj hh hn ((pos_inj _ _).mp he')).1.symm
theorem row_ne_collision {n i p q h : Nat} (hn : 0 < n) :
    rowClause n i ≠ collision (xVar n p h) (xVar n q h) := by
  intro he
  have hm : pos (xVar n i 0) ∈ rowClause n i := mem_row_iff.mpr ⟨0,hn,rfl⟩
  rw [he] at hm
  simp [collision] at hm
theorem collision_inj {n p q h a b k : Nat}
    (hpq : p < q) (hab : a < b) (hh : h < n) (hk : k < n)
    (he : collision (xVar n p h) (xVar n q h) =
          collision (xVar n a k) (xVar n b k)) :
    p = a ∧ q = b ∧ h = k := by
  have h1 : neg (xVar n p h) ∈ collision (xVar n a k) (xVar n b k) := by
    rw [← he]; simp [collision]
  have h2 : neg (xVar n q h) ∈ collision (xVar n a k) (xVar n b k) := by
    rw [← he]; simp [collision]
  simp only [collision, Finset.mem_insert, Finset.mem_singleton, neg_inj] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  all_goals have ha := xVar_inj hh hk h1; have hb := xVar_inj hh hk h2; omega

theorem pairwisePHP_nodup (n : Nat) (hn : 0 < n) : (pairwisePHP n).Nodup := by
  have hblocks : ∀ q, (holeBlock n q).Nodup := by
    intro q
    apply List.nodup_flatMap.mpr
    constructor
    · intro p hp
      apply List.Nodup.map_on _ List.nodup_range
      intro h hh k hk he
      exact (collision_inj (List.mem_range.mp hp) (List.mem_range.mp hp)
        (List.mem_range.mp hh) (List.mem_range.mp hk) he).2.2
    · apply (List.nodup_range (n := q)).imp_of_mem
      intro p a hp ha hne
      apply List.disjoint_left.mpr
      intro C hC hD
      obtain ⟨h,hh,he⟩ := List.mem_map.mp hC
      obtain ⟨k,hk,he'⟩ := List.mem_map.mp hD
      exact hne (collision_inj (List.mem_range.mp hp) (List.mem_range.mp ha)
        (List.mem_range.mp hh) (List.mem_range.mp hk) (he.trans he'.symm)).1
  have hholes : ∀ m, (holesUpTo n m).Nodup := by
    intro m
    induction m with
    | zero => simp [holesUpTo]
    | succ m ih =>
      rw [holesUpTo, List.nodup_append]
      refine ⟨ih,hblocks _,?_⟩
      intro C hC D hD he
      obtain ⟨p,q,h,hpq,hqm,hh,rfl⟩ := holesUpTo_mem.mp hC
      obtain ⟨a,ha,k,hk,rfl⟩ := holeBlock_mem.mp hD
      have h := (collision_inj hpq ha hh hk he).2.1
      omega
  rw [pairwisePHP, List.nodup_append]
  refine ⟨List.nodup_range.map (fun _ _ he => row_inj hn he), hholes n, ?_⟩
  intro C hC D hD
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hC
  obtain ⟨p,q,h,hpq,hqn,hh,rfl⟩ := holesUpTo_mem.mp hD
  exact row_ne_collision hn

def assignment (n : Nat) (P : Nat → Nat → Prop) : Valuation :=
  fun v => ∃ i ≤ n, ∃ h < n, v = xVar n i h ∧ P i h
theorem assignment_at {n i h : Nat} {P : Nat → Nat → Prop}
    (hi : i ≤ n) (hh : h < n) :
    assignment n P (xVar n i h) ↔ P i h := by
  constructor
  · rintro ⟨j,hj,k,hk,he,hP⟩
    obtain ⟨rfl,rfl⟩ := xVar_inj hh hk he
    exact hP
  · intro hp
    exact ⟨i,hi,h,hh,rfl,hp⟩
theorem row_sat_iff (σ : Valuation) (n i : Nat) :
    (rowClause n i).Sat σ ↔ ∃ h < n, σ (xVar n i h) := by
  constructor
  · rintro ⟨l,hl,hval⟩
    obtain ⟨h,hh,rfl⟩ := mem_row_iff.mp hl
    exact ⟨h,hh,hval⟩
  · rintro ⟨h,hh,hval⟩
    exact ⟨pos (xVar n i h),mem_row_iff.mpr ⟨h,hh,rfl⟩,hval⟩
theorem collision_sat_iff (σ : Valuation) (a b : Nat) :
    (collision a b).Sat σ ↔ ¬ (σ a ∧ σ b) := by
  classical
  simp [collision]
  tauto

def eraseIndex (r i : Nat) : Nat := if i < r then i else i-1
theorem eraseIndex_lt {n r i : Nat} (hr : r ≤ n) (hi : i ≤ n) (hne : i ≠ r) :
    eraseIndex r i < n := by
  unfold eraseIndex
  split <;> omega
theorem eraseIndex_inj {r i j : Nat} (hi : i ≠ r) (hj : j ≠ r)
    (he : eraseIndex r i = eraseIndex r j) : i = j := by
  unfold eraseIndex at he
  split at he <;> split at he <;> omega
def shareIndex (p q i : Nat) : Nat := if i = q then p else i
def sharedHole (p q h i : Nat) : Nat :=
  Equiv.swap p h (eraseIndex q (shareIndex p q i))
theorem sharedHole_lt {n p q h i : Nat} (hpq : p < q) (hq : q ≤ n)
    (hh : h < n) (hi : i ≤ n) : sharedHole p q h i < n := by
  have h1 : shareIndex p q i ≠ q := by unfold shareIndex; split <;> omega
  have h2 : shareIndex p q i ≤ n := by unfold shareIndex; split <;> omega
  have hb := eraseIndex_lt hq h2 h1
  unfold sharedHole
  rw [Equiv.swap_apply_def]
  split
  · exact hh
  · split <;> omega
theorem sharedHole_p {p q h : Nat} (hpq : p < q) : sharedHole p q h p = h := by
  simp [sharedHole, shareIndex, eraseIndex, hpq, hpq.ne]
theorem sharedHole_same {p q h i j : Nat} (hpq : p < q) (hij : i < j)
    (he : sharedHole p q h i = sharedHole p q h j) : i = p ∧ j = q := by
  have h1 : shareIndex p q i ≠ q := by unfold shareIndex; split <;> omega
  have h2 : shareIndex p q j ≠ q := by unfold shareIndex; split <;> omega
  have he' := eraseIndex_inj h1 h2 ((Equiv.swap p h).injective he)
  unfold shareIndex at he'
  split at he' <;> split at he' <;> omega

theorem pairwisePHP_essential (n : Nat) : Essential (pairwisePHP n) := by
  classical
  intro C hC
  rcases List.mem_append.mp hC with hr | hh
  · obtain ⟨r,hrange,rfl⟩ := List.mem_map.mp hr
    have hrn : r ≤ n := by have := List.mem_range.mp hrange; omega
    let P : Nat → Nat → Prop := fun i h => i ≠ r ∧ h = eraseIndex r i
    let σ := assignment n P
    refine ⟨σ,?_⟩
    intro D hD hne
    rcases List.mem_append.mp hD with hd | hd
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      have hin : i ≤ n := by have := List.mem_range.mp hi; omega
      have hir : i ≠ r := by intro he; subst i; exact hne rfl
      have hlt := eraseIndex_lt hrn hin hir
      exact (row_sat_iff σ n i).mpr ⟨_,hlt,(assignment_at hin hlt).mpr ⟨hir,rfl⟩⟩
    · obtain ⟨a,b,k,hab,hbn,hkn,rfl⟩ := holesUpTo_mem.mp hd
      apply (collision_sat_iff σ _ _).mpr
      rintro ⟨ha,hb⟩
      have hpa := (assignment_at (show a ≤ n by omega) hkn (P:=P)).mp ha
      have hpb := (assignment_at hbn hkn (P:=P)).mp hb
      exact hab.ne (eraseIndex_inj hpa.1 hpb.1 (hpa.2.symm.trans hpb.2))
  · obtain ⟨p,q,h,hpq,hqn,hhn,rfl⟩ := holesUpTo_mem.mp hh
    let P : Nat → Nat → Prop := fun i k => k = sharedHole p q h i
    let σ := assignment n P
    refine ⟨σ,?_⟩
    intro D hD hne
    rcases List.mem_append.mp hD with hd | hd
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
      have hin : i ≤ n := by have := List.mem_range.mp hi; omega
      have hlt := sharedHole_lt hpq hqn hhn hin
      exact (row_sat_iff σ n i).mpr ⟨_,hlt,(assignment_at (P:=P) hin hlt).mpr rfl⟩
    · obtain ⟨a,b,k,hab,hbn,hkn,rfl⟩ := holesUpTo_mem.mp hd
      apply (collision_sat_iff σ _ _).mpr
      rintro ⟨ha,hb⟩
      have hpa := (assignment_at (show a ≤ n by omega) hkn (P:=P)).mp ha
      have hpb := (assignment_at hbn hkn (P:=P)).mp hb
      obtain ⟨rfl,rfl⟩ := sharedHole_same hpq hab (hpa.symm.trans hpb)
      have he : k = h := hpa.trans (sharedHole_p hpq)
      exact hne (by rw [he])

theorem pairwisePHP_optimal_lower (n : Nat) (hn : 1 ≤ n)
    (π : Refutation (pairwisePHP n)) :
    n^3 + n^2 + 2*n ≤ 2 * π.resolutionCount := by
  have h := essential_nodup_bound (pairwisePHP_essential n) (pairwisePHP_nodup n hn) π
  have hc := input_count_doubled n
  omega
#print axioms pairwisePHP_optimal_lower
end PHPER


/-! Counted global assembly with arbitrary (not necessarily injective) substitutions.
The infinite source notation is eliminated by `realize` using a finite prefix of
strictly acyclic binary definitions. This is an existence construction for the
resolution-count measure; the prefix itself is not a small-extension bound. -/
namespace PHPER
namespace Global
abbrev DB := Set Clause
def after (D : DB) (ss : List Step) : DB := D ∪ {C | C ∈ ss.map Step.conclusion}
def OK : DB → List Step → Prop
  | _, [] => True
  | D, s :: ss => s.left ∈ D ∧ s.right ∈ D ∧ PivotOK s.pivot s.left s.right ∧ OK (insert s.conclusion D) ss
def Known (D : DB) (C : Clause) : Prop := ∃ A ∈ D, A ⊆ C
def Covers (D E : DB) : Prop := ∀ C ∈ E, Known D C
def Proves (D E : DB) (r : Nat) : Prop :=
  ∃ ss : List Step, OK D ss ∧ ss.length ≤ r ∧ Covers (after D ss) E
@[simp] theorem after_nil (D : DB) : after D [] = D := by ext C; simp [after]
theorem after_cons (D : DB) (s : Step) (ss : List Step) :
    after D (s::ss) = after (insert s.conclusion D) ss := by
  ext C; simp [after]; tauto
theorem after_append (D : DB) (ss ts : List Step) :
    after D (ss++ts) = after (after D ss) ts := by
  ext C
  simp only [after, Set.mem_union, Set.mem_setOf_eq, List.map_append, List.mem_append]
  exact or_assoc.symm
theorem after_mono {D E : DB} (h : D ⊆ E) (ss : List Step) :
    after D ss ⊆ after E ss := by
  intro C hc; rcases hc with hc | hc
  · exact Or.inl (h hc)
  · exact Or.inr hc
theorem base_after (D : DB) (ss : List Step) : D ⊆ after D ss := by
  intro C h; exact Or.inl h
theorem OK.mono {D E : DB} {ss : List Step} (h : OK D ss) (he : D ⊆ E) : OK E ss := by
  induction ss generalizing D E with
  | nil => trivial
  | cons s ss ih =>
    rcases h with ⟨hl,hr,hp,ht⟩
    refine ⟨he hl,he hr,hp,ih ht ?_⟩
    intro C hc; simp only [Set.mem_insert_iff] at hc ⊢
    exact hc.elim Or.inl (fun hc => Or.inr (he hc))
theorem OK.append {D : DB} {ss ts : List Step} (h : OK D ss)
    (ht : OK (after D ss) ts) : OK D (ss++ts) := by
  induction ss generalizing D with
  | nil => simpa using ht
  | cons s ss ih =>
    rcases h with ⟨hl,hr,hp,hs⟩
    exact ⟨hl,hr,hp,ih hs (by simpa only [after_cons] using ht)⟩
theorem known_of_mem {D : DB} {C : Clause} (h : C ∈ D) : Known D C := ⟨C,h,by rfl⟩
theorem Known.mono {D E : DB} {C : Clause} (h : Known D C) (he : D ⊆ E) : Known E C := by
  obtain ⟨A,ha,hsub⟩ := h
  exact ⟨A,he ha,hsub⟩
theorem Known.weaken {D : DB} {C T : Clause} (h : Known D C) (he : C ⊆ T) : Known D T := by
  obtain ⟨A,ha,hsub⟩ := h; exact ⟨A,ha,hsub.trans he⟩
theorem rename_subset {f : Nat → Nat} {A B : Clause} (h : A ⊆ B) :
    renameClause f A ⊆ renameClause f B := Finset.image_subset_image h
@[simp] theorem rename_id (C : Clause) : renameClause id C = C := by
  have he : renameLit id = id := by funext l; cases l; rfl
  simp [renameClause,he]
theorem erase_image_subset {f : Nat → Nat} {A L : Clause} {l : Lit}
    (h : L ⊆ renameClause f A) :
    L.erase (renameLit f l) ⊆ renameClause f (A.erase l) := by
  intro k hk
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (h hm)
  refine Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨?_,hv⟩,he⟩
  intro he'; subst v; exact hne he.symm
theorem simulate {D E : DB} {ss : List Step} (f : Nat → Nat)
    (h : OK D ss) (ha : ∀ C ∈ D, Known E (renameClause f C)) :
    ∃ qs : List Step, OK E qs ∧ qs.length ≤ ss.length ∧
      ∀ C ∈ after D ss, Known (after E qs) (renameClause f C) := by
  induction ss generalizing D E with
  | nil => exact ⟨[], trivial, by simp, by simpa using ha⟩
  | cons s ss ih =>
    rcases h with ⟨hl,hr,hp,ht⟩
    obtain ⟨L,hL,hLs⟩ := ha _ hl
    obtain ⟨R,hR,hRs⟩ := ha _ hr
    let p := f s.pivot
    have hle : L.erase (pos p) ⊆ renameClause f (s.left.erase (pos s.pivot)) :=
      erase_image_subset (l:=pos s.pivot) hLs
    have hre : R.erase (neg p) ⊆ renameClause f (s.right.erase (neg s.pivot)) :=
      erase_image_subset (l:=neg s.pivot) hRs
    have hleft : L.erase (pos p) ⊆ renameClause f s.conclusion := by
      apply hle.trans
      exact Finset.image_subset_image Finset.subset_union_left
    have hright : R.erase (neg p) ⊆ renameClause f s.conclusion := by
      apply hre.trans
      exact Finset.image_subset_image Finset.subset_union_right
    by_cases hpL : pos p ∈ L
    · by_cases hpR : neg p ∈ R
      · let t : Step := ⟨L,R,p⟩
        have hs : t.conclusion ⊆ renameClause f s.conclusion := by
          exact Finset.union_subset hleft hright
        have hnew : ∀ C ∈ insert s.conclusion D,
            Known (insert t.conclusion E) (renameClause f C) := by
          intro C hC
          rcases Set.mem_insert_iff.mp hC with rfl | hC
          · exact ⟨_,by simp,hs⟩
          · exact (ha C hC).mono (Set.subset_insert _ _)
        obtain ⟨qs,hq,hql,ho⟩ := ih ht hnew
        refine ⟨t::qs,⟨hL,hR,⟨hpL,hpR⟩,hq⟩,by simp; omega,?_⟩
        simpa only [after_cons] using ho
      · have hs : R ⊆ renameClause f s.conclusion := by
          simpa [Finset.erase_eq_of_notMem hpR] using hright
        have hnew : ∀ C ∈ insert s.conclusion D, Known E (renameClause f C) := by
          intro C hC
          rcases Set.mem_insert_iff.mp hC with rfl | hC
          · exact ⟨R,hR,hs⟩
          · exact ha C hC
        obtain ⟨qs,hq,hql,ho⟩ := ih ht hnew
        refine ⟨qs,hq,by simp; omega,?_⟩
        simpa only [after_cons] using ho
    · have hs : L ⊆ renameClause f s.conclusion := by
        simpa [Finset.erase_eq_of_notMem hpL] using hleft
      have hnew : ∀ C ∈ insert s.conclusion D, Known E (renameClause f C) := by
        intro C hC
        rcases Set.mem_insert_iff.mp hC with rfl | hC
        · exact ⟨L,hL,hs⟩
        · exact ha C hC
      obtain ⟨qs,hq,hql,ho⟩ := ih ht hnew
      refine ⟨qs,hq,by simp; omega,?_⟩
      simpa only [after_cons] using ho
theorem finite_valid_to_OK {F : CNF} {ss : List Step} (h : ValidSteps F ss) :
    OK {C | C ∈ F} ss := by
  induction h with
  | nil => trivial
  | @cons F s ss hh ht ih =>
    refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
    convert ih using 1
    ext C; simp
theorem run_mem_after (F : CNF) (ss : List Step) (C : Clause) :
    C ∈ run F ss ↔ C ∈ after {A | A ∈ F} ss := by
  induction ss generalizing F with
  | nil => simp [run]
  | cons s ss ih =>
    rw [run,ih,after_cons]
    have he : {A : Clause | A ∈ s.conclusion :: F} =
      insert s.conclusion {A | A ∈ F} := by ext A; simp
    rw [he]
theorem Proves.refl {D E : DB} (h : Covers D E) : Proves D E 0 :=
  ⟨[],trivial,by simp,by simpa using h⟩
theorem Proves.targets {D E G : DB} {r : Nat}
    (h : Proves D E r) (he : G ⊆ E) : Proves D G r := by
  obtain ⟨ss,hv,hb,ho⟩ := h
  exact ⟨ss,hv,hb,fun C hc => ho C (he hc)⟩
theorem Proves.budget {D E : DB} {r s : Nat} (h : Proves D E r) (hr : r ≤ s) :
    Proves D E s := by
  obtain ⟨ss,hv,hb,ho⟩ := h
  exact ⟨ss,hv,hb.trans hr,ho⟩
theorem Proves.trans {D E G : DB} {r s : Nat}
    (h : Proves D E r) (hg : Proves (D ∪ E) G s) : Proves D G (r+s) := by
  obtain ⟨ss,hv,hb,ho⟩ := h
  obtain ⟨ts,htv,htb,hto⟩ := hg
  have ha : ∀ C ∈ D ∪ E, Known (after D ss) (renameClause id C) := by
    intro C hc
    rw [rename_id]
    rcases hc with hc | hc
    · exact known_of_mem (base_after D ss hc)
    · exact ho C hc
  obtain ⟨qs,hq,hqb,hqo⟩ := simulate id htv ha
  refine ⟨ss++qs,hv.append hq,by simp; omega,?_⟩
  intro C hc
  obtain ⟨A,hA,hAC⟩ := hto C hc
  have hK := hqo A hA
  rw [rename_id] at hK
  rw [after_append]
  exact hK.weaken hAC
theorem Proves.merge {D E G : DB} {r s : Nat}
    (h : Proves D E r) (hg : Proves D G s) : Proves D (E ∪ G) (r+s) := by
  obtain ⟨ss,hv,hb,ho⟩ := h
  obtain ⟨ts,htv,htb,hto⟩ := hg
  have hsub : D ⊆ after D ss := base_after D ss
  refine ⟨ss++ts,hv.append (htv.mono hsub),by simp; omega,?_⟩
  intro C hc
  rw [after_append]
  rcases hc with hc | hc
  · exact (ho C hc).mono (base_after _ _)
  · exact (hto C hc).mono (after_mono hsub _)
theorem Proves.mono {D E G : DB} {r : Nat}
    (h : Proves D G r) (hDE : D ⊆ E) : Proves E G r := by
  obtain ⟨ss,hv,hb,ho⟩ := h
  exact ⟨ss,hv.mono hDE,hb,fun C hc => (ho C hc).mono (after_mono hDE _)⟩
theorem install_template {D : DB} {F : CNF} {ss : List Step} {targets : DB}
    (f : Nat → Nat) (hv : ValidSteps F ss) (ha : ∀ C ∈ F, Known D (renameClause f C))
    (ho : ∀ C ∈ targets, ∃ A ∈ run F ss, A ⊆ C) :
    Proves D (renameClause f '' targets) ss.length := by
  obtain ⟨qs,hq,hqb,hqo⟩ := simulate f (finite_valid_to_OK hv) ha
  refine ⟨qs,hq,hqb,?_⟩
  rintro C ⟨T,hT,rfl⟩
  obtain ⟨A,hA,hsub⟩ := ho T hT
  exact (hqo A ((run_mem_after F ss A).mp hA)).weaken (rename_subset hsub)
theorem exact_install {D : DB} {F : CNF} {ss : List Step} {C : Clause}
    (hv : ValidSteps F ss) (ha : ∀ A ∈ F, A ∈ D)
    (ho : C ∈ run F ss) : Proves D {C} ss.length := by
  refine ⟨ss,(finite_valid_to_OK hv).mono ha,le_rfl,?_⟩
  intro T hT
  have he : T = C := Set.mem_singleton_iff.mp hT
  subst T
  exact known_of_mem (after_mono ha ss ((run_mem_after F ss C).mp ho))
theorem prove_step {D : DB} (s : Step) (ha : s.left ∈ D) (hb : s.right ∈ D)
    (hp : PivotOK s.pivot s.left s.right) : Proves D {s.conclusion} 1 := by
  refine ⟨[s],⟨ha,hb,hp,trivial⟩,by simp,?_⟩
  intro C hC
  have he : C = s.conclusion := Set.mem_singleton_iff.mp hC
  subst C
  exact known_of_mem (Or.inr (by simp))
open scoped BigOperators in
theorem prove_range (D : DB) (E : Nat → DB) (cost : Nat → Nat) (m : Nat)
    (h : ∀ j < m, Proves D (E j) (cost j)) :
    Proves D {C | ∃ j < m, C ∈ E j} (∑ j ∈ Finset.range m, cost j) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    apply Proves.refl
    rintro C ⟨j,hj,_⟩; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    apply (Proves.merge (ih (fun j hj => h j (by omega))) (h m (by omega))).targets
    rintro C ⟨j,hj,hC⟩
    by_cases he : j=m
    · subst j; exact Or.inr hC
    · exact Or.inl ⟨j,by omega,hC⟩

def litCode (l : Lit) : Nat := Nat.pair l.var (if l.positive then 1 else 0)
def decodeLit (k : Nat) : Lit := ⟨(Nat.unpair k).1, (Nat.unpair k).2 == 1⟩
@[simp] theorem decodeLit_code (l : Lit) : decodeLit (litCode l) = l := by
  cases l with
  | mk v s => cases s <;> simp [litCode,decodeLit,Nat.unpair_pair]
theorem var_le_code (l : Lit) : l.var ≤ litCode l := Nat.left_le_pair _ _
def opCode : Op → Nat
  | .disj => 0
  | .conj => 1
def decodeOp (k : Nat) : Op := if k = 0 then .disj else .conj
@[simp] theorem decodeOp_code (op : Op) : decodeOp (opCode op) = op := by cases op <;> rfl
def gateCode (op : Op) (a b : Lit) : Nat :=
  Nat.pair (opCode op) (Nat.pair (litCode a) (litCode b))
def namedGate (base : Nat) (op : Op) (a b : Lit) : Gate :=
  ⟨op, base + gateCode op a b, a,b⟩
def gateAt (base k : Nat) : Gate :=
  let code := Nat.unpair k
  let pair := Nat.unpair code.2
  let a := decodeLit pair.1
  let b := decodeLit pair.2
  if a.var < base+k ∧ b.var < base+k then
    ⟨decodeOp code.1,base+k,a,b⟩
  else ⟨.disj,base+k,pos 0,pos 0⟩
theorem gateCode_left (op : Op) (a b : Lit) : a.var ≤ gateCode op a b :=
  (var_le_code a).trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))
theorem gateCode_right (op : Op) (a b : Lit) : b.var ≤ gateCode op a b :=
  (var_le_code b).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))
theorem gateAt_code (base : Nat) (hb : 0 < base) (op : Op) (a b : Lit) :
    gateAt base (gateCode op a b) = namedGate base op a b := by
  have ha := gateCode_left op a b
  have hbb := gateCode_right op a b
  have ha' : a.var < base + gateCode op a b := by omega
  have hb' : b.var < base + gateCode op a b := by omega
  unfold gateCode at ha' hb'
  simp [gateAt,gateCode,namedGate,Nat.unpair_pair,ha',hb']
theorem gateAt_out (base k : Nat) : (gateAt base k).out = base+k := by
  simp [gateAt]; split <;> rfl
theorem gateAt_fresh (base k : Nat) (hb : 0 < base) :
    (gateAt base k).FreshAt (base+k) := by
  unfold gateAt
  dsimp
  split
  · rename_i h
    exact ⟨le_rfl,h.1,h.2⟩
  · exact ⟨le_rfl,by change 0 < base+k; omega,by change 0 < base+k; omega⟩
def gatePrefix (base m : Nat) : List Gate := (List.range m).map (gateAt base)
def endBound : Nat → List Gate → Nat
  | b, [] => b
  | _, g::gs => endBound (g.out+1) gs
theorem endBound_append (b : Nat) (gs hs : List Gate) :
    endBound b (gs++hs) = endBound (endBound b gs) hs := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih => exact ih (g.out+1)
theorem wf_append {b : Nat} {gs hs : List Gate} (h : GatesWF b gs)
    (hh : GatesWF (endBound b gs) hs) : GatesWF b (gs++hs) := by
  induction gs generalizing b with
  | nil => exact hh
  | cons g gs ih => exact ⟨h.1,ih h.2 hh⟩
theorem prefix_wf_end (base m : Nat) (hb : 0 < base) :
    GatesWF base (gatePrefix base m) ∧ endBound base (gatePrefix base m) = base+m := by
  induction m with
  | zero => simp [gatePrefix,GatesWF,endBound]
  | succ m ih =>
    have he : gatePrefix base (m+1) = gatePrefix base m ++ [gateAt base m] := by
      simp [gatePrefix,List.range_succ]
    constructor
    · rw [he]; apply wf_append ih.1
      rw [ih.2]
      exact ⟨gateAt_fresh base m hb,trivial⟩
    · rw [he,endBound_append,ih.2]
      simp [endBound,gateAt_out]
      omega
def Source (base : Nat) (F : CNF) : DB :=
  {C | C ∈ F ∨ ∃ k, C ∈ (gateAt base k).clauses}
def sourceList (base : Nat) (F : CNF) (m : Nat) : CNF :=
  F ++ allDefs (gatePrefix base m)
theorem namedGate_mem (base : Nat) (hb : 0 < base) (F : CNF)
    (op : Op) (a b : Lit) {C : Clause} (hc : C ∈ (namedGate base op a b).clauses) :
    C ∈ Source base F := by
  right
  exact ⟨gateCode op a b,by rw [gateAt_code base hb]; exact hc⟩
theorem sourceList_mono {base m k : Nat} {F : CNF} (h : m ≤ k) :
    ∀ C ∈ sourceList base F m, C ∈ sourceList base F k := by
  intro C hC
  rcases List.mem_append.mp hC with hf | hg
  · exact List.mem_append.mpr (Or.inl hf)
  · apply List.mem_append.mpr
    right
    obtain ⟨g,hg,hC⟩ := List.mem_flatMap.mp hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact List.mem_flatMap.mpr ⟨gateAt base i,List.mem_map.mpr
      ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le h),rfl⟩,hC⟩
theorem source_finite {base : Nat} {F : CNF} {C : Clause}
    (h : C ∈ Source base F) : ∃ m, C ∈ sourceList base F m := by
  rcases h with hf | ⟨k,hk⟩
  · exact ⟨0,List.mem_append.mpr (Or.inl hf)⟩
  · refine ⟨k+1,List.mem_append.mpr (Or.inr ?_)⟩
    exact List.mem_flatMap.mpr ⟨gateAt base k,List.mem_map.mpr
      ⟨k,List.mem_range.mpr (by omega),rfl⟩,hk⟩
theorem finite_source_list {base : Nat} {F H : CNF}
    (h : ∀ C ∈ H, C ∈ Source base F) :
    ∃ m, ∀ C ∈ H, C ∈ sourceList base F m := by
  induction H with
  | nil => exact ⟨0,by simp⟩
  | cons C H ih =>
    obtain ⟨m,hm⟩ := source_finite (h C (by simp))
    obtain ⟨k,hk⟩ := ih (fun A hA => h A (by simp [hA]))
    refine ⟨max m k,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact sourceList_mono (le_max_left _ _) _ hm
    · exact sourceList_mono (le_max_right _ _) _ (hk _ hA)
theorem finite_trace {D : DB} {ss : List Step} (h : OK D ss) :
    ∃ F : CNF, (∀ C ∈ F, C ∈ D) ∧ ValidSteps F ss := by
  classical
  induction ss generalizing D with
  | nil => exact ⟨[],by simp,.nil _⟩
  | cons s ss ih =>
    rcases h with ⟨hl,hr,hp,ht⟩
    obtain ⟨F,hF,hvalid⟩ := ih ht
    let G : CNF := s.left :: s.right :: F.filter (fun C => decide (C ≠ s.conclusion))
    refine ⟨G,?_,.cons ⟨by simp [G],by simp [G],hp⟩ (hvalid.mono ?_)⟩
    · intro C hC
      simp only [G,List.mem_cons,List.mem_filter,decide_eq_true_eq] at hC
      rcases hC with rfl | rfl | ⟨hC,hne⟩
      · exact hl
      · exact hr
      · exact (Set.mem_insert_iff.mp (hF C hC)).resolve_left hne
    · intro C hC
      by_cases he : C = s.conclusion
      · simp [he]
      · simp [G,he,hC]
theorem realize {base : Nat} {F : CNF} {r : Nat}
    (hb : 0 < base) (hF : VarBound F base)
    (h : Proves (Source base F) {∅} r) : HasERWithin F r := by
  classical
  obtain ⟨ss,hv,hcost,ho⟩ := h
  obtain ⟨A,hA,hsub⟩ := ho ∅ (by simp)
  have hA0 : A = ∅ := Finset.subset_empty.mp hsub
  subst A
  obtain ⟨H,hH,hvalid⟩ := finite_trace hv
  obtain ⟨m,hm⟩ := finite_source_list hH
  have hex : ∃ k, ValidSteps (sourceList base F k) ss ∧
      (∅ : Clause) ∈ run (sourceList base F k) ss := by
    rcases hA with hA | hA
    · obtain ⟨k,hk⟩ := source_finite hA
      refine ⟨max m k,hvalid.mono (fun C hC => sourceList_mono (le_max_left _ _) C (hm C hC)),?_⟩
      exact mem_run_of_mem (sourceList_mono (le_max_right _ _) _ hk)
    · refine ⟨m,hvalid.mono hm,?_⟩
      apply (run_mem_after _ _ _).mpr
      exact Or.inr hA
  obtain ⟨k,hk,he⟩ := hex
  exact ⟨⟨base,gatePrefix base k,ss,hF,(prefix_wf_end base k hb).1,hk,he⟩,hcost⟩

def OR (base x y : Nat) : Nat := (namedGate base .disj (pos x) (pos y)).out
def AND (base : Nat) (x y : Lit) : Nat := (namedGate base .conj x y).out
def occ (base : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => OR base (x 0) (x 0)
  | j+1 => OR base (occ base x j) (x (j+1))
theorem occ_ge (base : Nat) (x : Nat → Nat) (j : Nat) : base ≤ occ base x j := by
  cases j <;> simp [occ,OR,namedGate]
def supportAt (base : Nat) (x : Nat → Nat) (j : Nat) : Clause :=
  supportClause (((List.range (j+1)).map x).toFinset) (occ base x j)
def Supports (base : Nat) (x : Nat → Nat) (m : Nat) : DB :=
  {C | ∃ j ≤ m, C = supportAt base x j}
theorem supportAt_zero (base : Nat) (x : Nat → Nat) :
    supportAt base x 0 = {pos (x 0),neg (occ base x 0)} := by
  ext l; simp [supportAt,supportClause]
theorem supportAt_succ (base : Nat) (x : Nat → Nat) (j : Nat) :
    supportAt base x (j+1) =
      supportClause (insert (x (j+1)) (((List.range (j+1)).map x).toFinset))
        (occ base x (j+1)) := by
  unfold supportAt
  congr 1
  simp [List.range_succ,List.map_append,List.toFinset_append,Finset.union_comm,Finset.insert_comm]
theorem support_family (base : Nat) (F : CNF) (hb : 0<base) (x : Nat → Nat)
    (m : Nat) (hx : ∀ j ≤ m, x j < base) :
    Proves (Source base F) (Supports base x m) m := by
  induction m with
  | zero =>
    apply Proves.refl
    rintro C ⟨j,hj,rfl⟩
    have he : j=0 := by omega
    subst j
    rw [supportAt_zero]
    apply known_of_mem
    apply namedGate_mem base hb F .disj (pos (x 0)) (pos (x 0))
    simp [namedGate,Gate.clauses,occ,OR]
  | succ m ih =>
    have hpre := ih (fun j hj => hx j (by omega))
    let A := ((List.range (m+1)).map x).toFinset
    let s := supportStep A (occ base x m) (x (m+1)) (occ base x (m+1))
    let D := Source base F ∪ Supports base x m
    have hleft : s.left ∈ D := by
      left
      apply namedGate_mem base hb F .disj (pos (occ base x m)) (pos (x (m+1)))
      simp [s,supportStep,reverseOR,namedGate,Gate.clauses,occ,OR]
    have hright : s.right ∈ D := by
      right
      exact ⟨m,le_rfl,rfl⟩
    have hp : PivotOK s.pivot s.left s.right := by
      simp [s,supportStep,reverseOR,supportClause,PivotOK]
    have hne : x (m+1) ≠ occ base x m := by
      have h1 := hx (m+1) le_rfl
      have h2 := occ_ge base x m
      omega
    have he : s.conclusion = supportAt base x (m+1) := by
      rw [supportAt_succ]
      exact supportStep_conclusion hne
    have hnew := prove_step s hleft hright hp
    have hold : Proves D (Supports base x m) 0 := Proves.refl
      (fun C hC => known_of_mem (Or.inr hC))
    have hsub : Supports base x (m+1) ⊆ Supports base x m ∪ {s.conclusion} := by
      intro C hC
      obtain ⟨j,hj,hCeq⟩ := hC
      by_cases hjle : j ≤ m
      · exact Or.inl ⟨j,hjle,hCeq⟩
      · have hje : j = m+1 := by omega
        exact Or.inr (Set.mem_singleton_iff.mpr (hCeq.trans (by rw [hje,← he])))
    have hstep := (hold.merge hnew).targets hsub
    simpa [D] using hpre.trans hstep

def NoReuse (base : Nat) (x : Nat → Nat) (n : Nat) : DB :=
  {C | ∃ j < n, C = collision (x (j+1)) (occ base x j)}
theorem drain_one (base : Nat) (x : Nat → Nat) (F : CNF) (n j : Nat) (hj : j<n)
    (hinj : Function.Injective x)
    (hc : ∀ a < j+1, collision (x a) (x (j+1)) ∈ F) :
    Proves (Source base F ∪ Supports base x (n-1))
      {collision (x (j+1)) (occ base x j)} (j+1) := by
  let xs := (List.range (j+1)).map x
  let N : Finset Nat := {occ base x j}
  let q := x (j+1)
  let H : CNF := mixed xs N :: xs.map (fun a => collision a q)
  have hnd : xs.Nodup := List.nodup_range.map hinj
  have hq : q ∉ xs := by
    intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    have he' := hinj he
    have hal := List.mem_range.mp ha
    omega
  have hv : ValidSteps H (drainSteps xs N q) := by
    apply drainSteps_valid hnd hq
    · simp [H]
    · intro a ha
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have ho : collision (x (j+1)) (occ base x j) ∈ run H (drainSteps xs N q) := by
    have he := drainSteps_result (N:=N) (D:=H) hnd hq (by simp [xs])
    simpa [mixed,collision,N,q] using he
  have ha : ∀ C ∈ H, C ∈ Source base F ∪ Supports base x (n-1) := by
    intro C hC
    rcases List.mem_cons.mp hC with he | hm
    · right
      refine ⟨j,by omega,?_⟩
      simpa [supportAt,supportClause,mixed,xs,N] using he
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact Or.inl (Or.inl (hc i (List.mem_range.mp hi)))
  simpa [xs] using exact_install hv ha ho
open scoped BigOperators in
def colCost (n : Nat) : Nat := ∑ j ∈ Finset.range n, (j+1)
theorem two_colCost (n : Nat) : 2*colCost n = n*(n+1) := by
  induction n with
  | zero => simp [colCost]
  | succ n ih =>
    rw [colCost,Finset.sum_range_succ,←colCost]
    nlinarith
open scoped BigOperators in
theorem column_preprocess (base : Nat) (F : CNF) (hb : 0<base) (x : Nat → Nat)
    (n : Nat) (hn : 0<n) (hx : ∀ j<n, x j<base) (hinj : Function.Injective x)
    (hc : ∀ a b, a<b → b≤n → collision (x a) (x b) ∈ F) :
    Proves (Source base F) (NoReuse base x n) ((n-1)+colCost n) := by
  have hp := support_family base F hb x (n-1) (fun j hj => hx j (by omega))
  have hd := prove_range (Source base F ∪ Supports base x (n-1))
    (fun j => ({collision (x (j+1)) (occ base x j)} : DB)) (fun j=>j+1) n
    (fun j hj => drain_one base x F n j hj hinj (fun a ha => hc a (j+1) ha (by omega)))
  have hd' : Proves (Source base F ∪ Supports base x (n-1)) (NoReuse base x n)
      (colCost n) := by
    apply hd.targets
    rintro C ⟨j,hj,rfl⟩
    exact ⟨j,hj,by simp⟩
  exact hp.trans hd'
open scoped BigOperators in
theorem matrix_preprocess (base n : Nat) (F : CNF) (hb : 0 < base) (hn : 0 < n)
    (x : Nat → Nat → Nat) (hx : ∀ h < n, ∀ j < n, x h j < base)
    (hinj : ∀ h < n, Function.Injective (x h))
    (hc : ∀ h < n, ∀ a b, a < b → b ≤ n → collision (x h a) (x h b) ∈ F) :
    Proves (Source base F) {C | ∃ h < n, C ∈ NoReuse base (x h) n}
      (n*((n-1)+colCost n)) := by
  have h := prove_range (Source base F) (fun h => NoReuse base (x h) n)
    (fun _ => (n-1)+colCost n) n
    (fun h hh => column_preprocess base F hb (x h) n hn (hx h hh) (hinj h hh) (hc h hh))
  simpa using h
#print axioms simulate
#print axioms Proves.trans
#print axioms realize
#print axioms support_family
#print axioms column_preprocess
#print axioms matrix_preprocess
end Global
end PHPER


/-! Global instantiation of the five-ripple interface. The Backend fields are
proved separately by the counted exact-resolution assembly calculus. -/
namespace PHPER
namespace Counting
open Ripple
abbrev DB := Set Clause
abbrev Name := Op → Lit → Lit → Nat
structure Backend where
  P : DB → DB → Nat → Prop
  zero : ∀ {D E}, E ⊆ D → P D E 0
  targets : ∀ {D E G r}, P D E r → G ⊆ E → P D G r
  budget : ∀ {D E r s}, P D E r → r ≤ s → P D E s
  mono : ∀ {D E G r}, P D G r → D ⊆ E → P E G r
  merge : ∀ {D E G r s}, P D E r → P D G s → P D (E ∪ G) (r+s)
  trans : ∀ {D E G r s}, P D E r → P (D ∪ E) G s → P D G (r+s)
  install : ∀ {D : DB} {F : CNF} {ss : List Step} {ts : List Clause}
    (f : Nat → Nat), ValidSteps F ss →
    (∀ C ∈ F, renameClause f C ∈ D) →
    (∀ T ∈ ts, ∃ C ⊆ T, C ∈ run F ss) →
    P D {C | ∃ T ∈ ts, C = renameClause f T} ss.length

def ng (g : Name) (op : Op) (a b : Lit) : Gate := ⟨op,g op a b,a,b⟩
def HasGates (g : Name) (D : DB) : Prop :=
  ∀ op a b C, C ∈ (ng g op a b).clauses → C ∈ D
theorem HasGates.mono {g : Name} {D E : DB} (h : HasGates g D) (he : D ⊆ E) :
    HasGates g E := fun op a b C hC => he (h op a b C hC)
@[simp] theorem ren_insert (f : Nat → Nat) (l : Lit) (C : Clause) :
    renameClause f (insert l C) = insert (renameLit f l) (renameClause f C) := by
  simp [renameClause]
@[simp] theorem ren_singleton (f : Nat → Nat) (l : Lit) :
    renameClause f ({l} : Clause) = {renameLit f l} := by simp [renameClause]
@[simp] theorem ren_flip (f : Nat → Nat) (l : Lit) :
    renameLit f l.flip = (renameLit f l).flip := rfl
def renamedGate (f : Nat → Nat) (G : Gate) : Gate :=
  ⟨G.op,f G.out,renameLit f G.a,renameLit f G.b⟩
theorem ren_gate (f : Nat → Nat) (G : Gate) :
    renameCNF f G.clauses = (renamedGate f G).clauses := by
  cases h : G.op <;> simp [renameCNF,Gate.clauses,renamedGate,h]
theorem map_gate_mem {g : Name} {D : DB} (hg : HasGates g D) (f : Nat → Nat)
    (G : Gate) (he : f G.out = g G.op (renameLit f G.a) (renameLit f G.b))
    {C : Clause} (hC : C ∈ G.clauses) : renameClause f C ∈ D := by
  have hm : renameClause f C ∈ renameCNF f G.clauses := List.mem_map.mpr ⟨C,hC,rfl⟩
  rw [ren_gate] at hm
  have hh : renamedGate f G = ng g G.op (renameLit f G.a) (renameLit f G.b) := by
    simp [renamedGate,ng,he]
  rw [hh] at hm
  exact hg _ _ _ _ hm
def hq (g : Name) (a b : Nat) : Nat := g .disj (pos a) (pos b)
def hp (g : Name) (a b : Nat) : Nat := g .conj (pos a) (pos b)
def hs (g : Name) (a b : Nat) : Nat := g .conj (pos (hq g a b)) (neg (hp g a b))
def fs (g : Name) (a b c : Nat) : Nat := hs g (hs g a b) c
def fc (g : Name) (a b c : Nat) : Nat :=
  hq g (hp g a b) (hp g (hs g a b) c)
theorem map_half {g : Name} {D : DB} (hg : HasGates g D)
    (f : Nat → Nat) (a b q p s : Nat)
    (heq : f q = hq g (f a) (f b)) (hep : f p = hp g (f a) (f b))
    (hes : f s = hs g (f a) (f b)) :
    ∀ C ∈ halfCNF a b q p s, renameClause f C ∈ D := by
  intro C hC
  obtain ⟨G,hG,hC⟩ := List.mem_flatMap.mp hC
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hG
  rcases hG with rfl | rfl | rfl
  · exact map_gate_mem hg f _ heq hC
  · exact map_gate_mem hg f _ hep hC
  · apply map_gate_mem hg f _ ?_ hC
    simp [hes,heq,hep,hs]
theorem map_full {g : Name} {D : DB} (hg : HasGates g D)
    (f : Nat → Nat) (a b c q1 p1 t q2 p2 s r : Nat)
    (hq1 : f q1 = hq g (f a) (f b)) (hp1 : f p1 = hp g (f a) (f b))
    (ht : f t = hs g (f a) (f b))
    (hq2 : f q2 = hq g (f t) (f c)) (hp2 : f p2 = hp g (f t) (f c))
    (hS : f s = hs g (f t) (f c)) (hr : f r = hq g (f p1) (f p2)) :
    ∀ C ∈ fullCNF a b c q1 p1 t q2 p2 s r, renameClause f C ∈ D := by
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · exact map_half hg f _ _ _ _ _ hq1 hp1 ht C hC
    · exact map_half hg f _ _ _ _ _ hq2 hp2 hS C hC
  · exact map_gate_mem hg f _ hr hC

def addCarry (g : Name) (z : Nat) (a b : Nat → Nat) : Nat → Nat
  | 0 => z
  | k+1 => fc g (a k) (b k) (addCarry g z a b k)
def addSum (g : Name) (z : Nat) (a b : Nat → Nat) (k : Nat) :=
  fs g (a k) (b k) (addCarry g z a b k)
def addWord (g : Name) (z : Nat) (a b : Nat → Nat) (q k : Nat) :=
  if k<q then addSum g z a b k else addCarry g z a b q
def incCarry (g : Name) (a : Nat → Nat) (e : Nat) : Nat → Nat
  | 0 => e
  | k+1 => hp g (a k) (incCarry g a e k)
def incSum (g : Name) (a : Nat → Nat) (e k : Nat) :=
  hs g (a k) (incCarry g a e k)
def IncIF (g : Name) (a b : Nat → Nat) (e w : Nat) : DB :=
  {C | (∃ k<w, C ∈ eqCNF (b k) (incSum g a e k)) ∨
    C = {neg (incCarry g a e w)}}
def addrMap (globals : Nat → Nat) (slots : Nat → Nat → Nat) (v : Nat) : Nat :=
  if v < 4 then globals v else slots ((v-4)/32) ((v-4)%32)
@[simp] theorem addrMap_addr (globals : Nat → Nat) (slots : Nat → Nat → Nat)
    (k s : Nat) (h : s < 32) : addrMap globals slots (addr k s) = slots k s := by
  have hv : ¬addr k s < 4 := by unfold addr; omega
  rw [addrMap,if_neg hv]
  have he : (addr k s-4)/32 = k := by unfold addr; omega
  have hm : (addr k s-4)%32 = s := by unfold addr; omega
  rw [he,hm]
@[simp] theorem addrMap_global (globals : Nat → Nat) (slots : Nat → Nat → Nat)
    (v : Nat) (h : v < 4) : addrMap globals slots v = globals v := by simp [addrMap,h]
theorem addrMap_carry (globals : Nat → Nat) (slots : Nat → Nat → Nat)
    (s f k : Nat) (hs : s<32) (hf : f<4) :
    addrMap globals slots (carry s f k) =
      if k=0 then globals f else slots (k-1) s := by
  by_cases hk : k=0 <;> simp [carry,hk,hs,hf]
def globals5 (z e f y : Nat) : Nat → Nat
  | 0 => z
  | 1 => e
  | 2 => f
  | _ => y
def slots5 (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat)
    (k : Nat) : Nat → Nat
  | 0 => a k
  | 1 => b k
  | 2 => A k
  | 3 => B k
  | 4 => hq g (a k) (b k)
  | 5 => hp g (a k) (b k)
  | 6 => hs g (a k) (b k)
  | 7 => hq g (hs g (a k) (b k)) (addCarry g z a b k)
  | 8 => hp g (hs g (a k) (b k)) (addCarry g z a b k)
  | 9 => addSum g z a b k
  | 10 => addCarry g z a b (k+1)
  | 11 => hq g (A k) (B k)
  | 12 => hp g (A k) (B k)
  | 13 => hs g (A k) (B k)
  | 14 => hq g (hs g (A k) (B k)) (addCarry g z A B k)
  | 15 => hp g (hs g (A k) (B k)) (addCarry g z A B k)
  | 16 => addSum g z A B k
  | 17 => addCarry g z A B (k+1)
  | 18 => hq g (a k) (incCarry g a e k)
  | 19 => incCarry g a e (k+1)
  | 20 => incSum g a e k
  | 21 => hq g (b k) (incCarry g b f k)
  | 22 => incCarry g b f (k+1)
  | 23 => incSum g b f k
  | 24 => hq g (addWord g z a b q k) (incCarry g (addWord g z a b q) y k)
  | 25 => incCarry g (addWord g z a b q) y (k+1)
  | _ => incSum g (addWord g z a b q) y k
def map5 (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat) :=
  addrMap (globals5 z e f y) (slots5 g z q a b A B e f y)
theorem map5_oldCarry (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (carry 10 0 k) = addCarry g z a b k := by
  cases k <;> simp [map5,addrMap_carry,globals5,slots5,addCarry]
theorem map5_newCarry (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (carry 17 0 k) = addCarry g z A B k := by
  cases k <;> simp [map5,addrMap_carry,globals5,slots5,addCarry]
theorem map5_leftCarry (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (carry 19 1 k) = incCarry g a e k := by
  cases k <;> simp [map5,addrMap_carry,globals5,slots5,incCarry]
theorem map5_rightCarry (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (carry 22 2 k) = incCarry g b f k := by
  cases k <;> simp [map5,addrMap_carry,globals5,slots5,incCarry]
theorem map5_parentCarry (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (carry 25 3 k) = incCarry g (addWord g z a b q) y k := by
  cases k <;> simp [map5,addrMap_carry,globals5,slots5,incCarry]
theorem map5_oldWord (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (parentWord q 9 10 k) = addWord g z a b q k := by
  by_cases hk : k<q
  · simp [parentWord,addWord,hk,map5,slots5]
  · simp [parentWord,addWord,hk,map5_oldCarry]
theorem map5_newWord (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y k : Nat) :
    map5 g z q a b A B e f y (parentWord q 16 17 k) = addWord g z A B q k := by
  by_cases hk : k<q
  · simp [parentWord,addWord,hk,map5,slots5]
  · simp [parentWord,addWord,hk,map5_newCarry]
theorem map5_premises (g : Name) (D : DB) (hg : HasGates g D)
    (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat)
    (hz : ({neg z} : Clause) ∈ D)
    (hsp : ∀ C ∈ splitCNF y e f, C ∈ D)
    (hl : IncIF g a A e q ⊆ D) (hr : IncIF g b B f q ⊆ D) :
    ∀ C ∈ fiveCNF q, renameClause (map5 g z q a b A B e f y) C ∈ D := by
  let M := map5 g z q a b A B e f y
  have hOld : ∀ k C, C ∈ oldAdder k → renameClause M C ∈ D := by
    intro k
    apply map_full hg
    all_goals simp only [M,map5_oldCarry]; simp [map5,slots5,addSum,addCarry,fc,fs]
  have hNew : ∀ k C, C ∈ newAdder k → renameClause M C ∈ D := by
    intro k
    apply map_full hg
    all_goals simp only [M,map5_newCarry]; simp [map5,slots5,addSum,addCarry,fc,fs]
  have hLeft : ∀ k C, C ∈ leftInc k → renameClause M C ∈ D := by
    intro k
    apply map_half hg
    all_goals simp only [M,map5_leftCarry]; simp [map5,slots5,incSum,incCarry]
  have hRight : ∀ k C, C ∈ rightInc k → renameClause M C ∈ D := by
    intro k
    apply map_half hg
    all_goals simp only [M,map5_rightCarry]; simp [map5,slots5,incSum,incCarry]
  have hParent : ∀ k C, C ∈ parentInc q k → renameClause M C ∈ D := by
    intro k
    apply map_half hg
    all_goals simp only [M,map5_oldWord,map5_parentCarry]; simp [map5,slots5,incSum,incCarry]
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · rcases List.mem_append.mp hC with hC | hC
      · have he : C = {neg 0} := by simpa using hC
        subst C
        simpa [M,map5,globals5] using hz
      · have he : renameCNF M (splitCNF 3 1 2) = splitCNF y e f := by
          simp [renameCNF,splitCNF,M,map5,globals5]
        apply hsp
        rw [← he]
        exact List.mem_map.mpr ⟨C,hC,rfl⟩
    · obtain ⟨k,hk,hC⟩ := List.mem_flatMap.mp hC
      rcases List.mem_append.mp hC with hC | hC
      · by_cases h : k<q
        · simp [h] at hC
          rcases List.mem_append.mp hC with hC | hC
          · rcases List.mem_append.mp hC with hC | hC
            · rcases List.mem_append.mp hC with hC | hC
              · rcases List.mem_append.mp hC with hC | hC
                · rcases List.mem_append.mp hC with hC | hC
                  · exact hOld k C hC
                  · exact hNew k C hC
                · exact hLeft k C hC
              · exact hRight k C hC
            · apply hl
              left
              refine ⟨k,h,?_⟩
              have he : renameCNF M (eqCNF (addr k 2) (addr k 20)) =
                  eqCNF (A k) (incSum g a e k) := by
                simp [renameCNF,eqCNF,M,map5,slots5]
              rw [← he]
              exact List.mem_map.mpr ⟨C,hC,rfl⟩
          · apply hr
            left
            refine ⟨k,h,?_⟩
            have he : renameCNF M (eqCNF (addr k 3) (addr k 23)) =
                eqCNF (B k) (incSum g b f k) := by
              simp [renameCNF,eqCNF,M,map5,slots5]
            rw [← he]
            exact List.mem_map.mpr ⟨C,hC,rfl⟩
        · simp [h] at hC
      · exact hParent k C hC
  · simp only [fiveFooter,List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl | rfl
    · apply hl
      right
      simp [M,map5_leftCarry]
    · apply hr
      right
      simp [M,map5_rightCarry]
theorem map5_targets (g : Name) (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat) :
    IncIF g (addWord g z a b q) (addWord g z A B q) y (q+1) ⊆
      {C | ∃ T ∈ fiveTargets q, C = renameClause (map5 g z q a b A B e f y) T} := by
  intro C hC
  rcases hC with ⟨k,hk,hC⟩ | rfl
  · simp only [eqCNF,List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl | rfl
    · refine ⟨{neg (parentWord q 16 17 k),pos (addr k 26)},?_,?_⟩
      · apply List.mem_append.mpr; left
        exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,by simp⟩
      · simp only [ren_insert,ren_singleton,renameLit_neg,renameLit_pos,map5_newWord]
        simp [map5,slots5]
    · refine ⟨{pos (parentWord q 16 17 k),neg (addr k 26)},?_,?_⟩
      · apply List.mem_append.mpr; left
        exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,by simp⟩
      · simp only [ren_insert,ren_singleton,renameLit_neg,renameLit_pos,map5_newWord]
        simp [map5,slots5]
  · refine ⟨{neg (carry 25 3 (q+1))},?_,?_⟩
    · simp [fiveTargets]
    · simp [map5_parentCarry]
theorem parent_increment (Bck : Backend) (g : Name) (D : DB) (hg : HasGates g D)
    (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat)
    (hz : ({neg z} : Clause) ∈ D)
    (hsp : ∀ C ∈ splitCNF y e f, C ∈ D)
    (hl : IncIF g a A e q ⊆ D) (hr : IncIF g b B f q ⊆ D) :
    Bck.P D (IncIF g (addWord g z a b q) (addWord g z A B q) y (q+1))
      ((3 * (68 * 2 ^ 280)) * (q+2)^2) := by
  obtain ⟨ss,hv,hcost,ho⟩ := five_interface_compiled q
  have ha := map5_premises g D hg z q a b A B e f y hz hsp hl hr
  exact Bck.budget (Bck.targets (Bck.install (map5 g z q a b A B e f y) hv ha ho)
    (map5_targets g z q a b A B e f y)) hcost
#print axioms parent_increment
end Counting
end PHPER


namespace PHPER
namespace Counting
open Ripple

def leafCNF : CNF :=
  (Gate.mk .disj 2 (pos 0) (pos 1)).clauses ++ halfCNF 0 1 3 4 5 ++ [collision 0 1]
def leafTargets : List Clause := eqCNF 2 5 ++ [{neg 4}]
def leafStrip : StripWitness leafCNF 6 1 where
  bags := fun _ => Finset.range 6
  size := by intro; simp
  covers := by
    intro C hC
    refine ⟨0,?_⟩
    have hh : ∀ C ∈ leafCNF, ∀ l ∈ C, l.var < 6 := by decide
    intro l hl
    exact Finset.mem_range.mpr (hh C hC l hl)
  interval := by intro v i j k hij hjk hi hk; exact hi
theorem leaf_entails (T : Clause) (ht : T ∈ leafTargets) : Entails leafCNF T := by
  intro σ hsat
  have hG := ((sat_append _ _ _).mp ((sat_append _ _ _).mp hsat).1).1
  have hH := ((sat_append _ _ _).mp ((sat_append _ _ _).mp hsat).1).2
  have hC := ((sat_append _ _ _).mp hsat).2
  have h2 : σ 2 ↔ σ 0 ∨ σ 1 := by
    simpa [Gate.meaning] using (gate_clauses_iff _ σ).mp hG
  have h5 := half_truth hH
  have h01 : ¬ (σ 0 ∧ σ 1) := by
    simp [collision] at hC
    tauto
  have h4 : ¬ σ 4 := by tauto
  have heq : σ 2 ↔ σ 5 := by tauto
  rcases List.mem_append.mp ht with he | ho
  · exact ((eqCNF_sat σ _ _).mpr heq) T he
  · have hh : T = {neg 4} := by simpa using ho
    subst T
    simpa using h4
theorem leaf_compiled :
    ∃ ss : List Step, ValidSteps leafCNF ss ∧
      ss.length ≤ (6*2^32*2)*leafTargets.length ∧
      ∀ T ∈ leafTargets, ∃ C ⊆ T, C ∈ run leafCNF ss := by
  apply batch_derivations
  intro T hT
  have hn : ∀ T ∈ leafTargets, NonTautological T := by
    unfold NonTautological
    decide
  have hc : ∀ T ∈ leafTargets, T.card ≤ 2 := by decide
  exact boundedStripCompiler_explicit 6 leafCNF T 1 (hn T hT) (hc T hT) leafStrip
    (leaf_entails T hT)
def transitionK : Nat := 3*(68*2^280)
def leafMap (g : Name) (a e : Nat) : Nat → Nat
  | 0 => a
  | 1 => e
  | 2 => hq g a e
  | 3 => hq g a e
  | 4 => hp g a e
  | _ => hs g a e
theorem leaf_increment (Bck : Backend) (g : Name) (D : DB) (hg : HasGates g D)
    (a e : Nat) (hd : collision a e ∈ D) :
    Bck.P D (IncIF g (fun _=>a) (fun _=>hq g a e) e 1) (transitionK*4) := by
  let f := leafMap g a e
  obtain ⟨ss,hv,hcost,ho⟩ := leaf_compiled
  have ha : ∀ C ∈ leafCNF, renameClause f C ∈ D := by
    intro C hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact map_gate_mem hg f _ rfl hc
      · exact map_half hg f 0 1 3 4 5 rfl rfl rfl C hc
    · have he : C = collision 0 1 := by simpa using hc
      subst C
      simpa [collision,f,leafMap] using hd
  have ht : IncIF g (fun _=>a) (fun _=>hq g a e) e 1 ⊆
      {C | ∃ T ∈ leafTargets, C = renameClause f T} := by
    intro C hc
    rcases hc with ⟨k,hk,hc⟩ | he
    · have hk0 : k=0 := by omega
      subst k
      simp only [eqCNF,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨{neg 2,pos 5},by simp [leafTargets,eqCNF],by simp [f,leafMap,incSum,incCarry]⟩
      · exact ⟨{pos 2,neg 5},by simp [leafTargets,eqCNF],by simp [f,leafMap,incSum,incCarry]⟩
    · exact ⟨{neg 4},by simp [leafTargets],by simpa [f,leafMap,incCarry] using he⟩
  apply Bck.budget (Bck.targets (Bck.install f hv ha ho) ht)
  exact hcost.trans (by decide)
inductive UpdateTree : Nat → Type
  | leaf (a e : Nat) : UpdateTree 0
  | node {h : Nat} (e : Nat) (L R : UpdateTree h) : UpdateTree (h+1)
def UpdateTree.flag : {h : Nat} → UpdateTree h → Nat
  | _, .leaf _ e => e
  | _, .node e _ _ => e
def UpdateTree.oldWord (g : Name) (z : Nat) : {h : Nat} → UpdateTree h → Nat → Nat
  | _, .leaf a _ => fun _=>a
  | h+1, .node _ L R => addWord g z (L.oldWord g z) (R.oldWord g z) (h+1)
def UpdateTree.newWord (g : Name) (z : Nat) : {h : Nat} → UpdateTree h → Nat → Nat
  | _, .leaf a e => fun _=>hq g a e
  | h+1, .node _ L R => addWord g z (L.newWord g z) (R.newWord g z) (h+1)
def UpdateTree.req : {h : Nat} → UpdateTree h → DB
  | _, .leaf a e => {collision a e}
  | _, .node e L R => (L.req ∪ R.req) ∪ {C | C ∈ splitCNF e L.flag R.flag}
def ParentLaw (Bck : Backend) : Prop :=
  ∀ (g : Name) (D : DB), HasGates g D →
    ∀ (z q : Nat) (a b A B : Nat → Nat) (e f y : Nat),
    ({neg z} : Clause) ∈ D →
    (∀ C ∈ splitCNF y e f, C ∈ D) →
    IncIF g a A e q ⊆ D → IncIF g b B f q ⊆ D →
    Bck.P D (IncIF g (addWord g z a b q) (addWord g z A B q) y (q+1))
      (transitionK*(q+2)^2)
theorem tree_increment_from_parent (Bck : Backend) (parentLaw : ParentLaw Bck)
    (g : Name) (D : DB) (hg : HasGates g D) (z : Nat) (hz : ({neg z} : Clause) ∈ D)
    {h : Nat} (t : UpdateTree h) (hr : t.req ⊆ D) :
    Bck.P D (IncIF g (t.oldWord g z) (t.newWord g z) t.flag (h+1))
      (transitionK*perfectWork h) := by
  induction t with
  | leaf a e =>
    exact leaf_increment Bck g D hg a e (hr (by simp [UpdateTree.req]))
  | @node h e L R ihL ihR =>
    let EL := IncIF g (L.oldWord g z) (L.newWord g z) L.flag (h+1)
    let ER := IncIF g (R.oldWord g z) (R.newWord g z) R.flag (h+1)
    have hL : L.req ⊆ D := fun C hc => hr (Or.inl (Or.inl hc))
    have hR : R.req ⊆ D := fun C hc => hr (Or.inl (Or.inr hc))
    have hS := Bck.merge (ihL hL) (ihR hR)
    let E := EL ∪ ER
    have hDE : D ⊆ D ∪ E := Set.subset_union_left
    have hs : ∀ C ∈ splitCNF e L.flag R.flag, C ∈ D ∪ E :=
      fun C hc => Or.inl (hr (Or.inr hc))
    have hp := parentLaw g (D ∪ E) (hg.mono hDE) z (h+1)
      (L.oldWord g z) (R.oldWord g z) (L.newWord g z) (R.newWord g z)
      L.flag R.flag e (hDE hz) hs
      (fun C hc => Or.inr (Or.inl hc)) (fun C hc => Or.inr (Or.inr hc))
    have ht := Bck.trans hS hp
    simpa only [UpdateTree.oldWord,UpdateTree.newWord,UpdateTree.flag,perfectWork,
      Nat.mul_add,Nat.mul_comm 2,Nat.mul_two] using ht
#print axioms leaf_compiled
#print axioms leaf_increment
#print axioms tree_increment_from_parent
end Counting
end PHPER


namespace PHPER
namespace Counting
open Ripple

theorem micro_compile (b : Nat) (F : CNF) (T : Clause) (hT : NonTautological T)
    (hf : VarBound F b) (ht : ∀ l ∈ T, l.var < b) (he : Entails F T) :
    ∃ C : Clause, C ⊆ T ∧ ∃ π : ResolutionDerivation F C,
      π.steps.length ≤ b * 2^(8*b) := by
  classical
  let bags : Fin 1 → Finset Nat := fun _ => Finset.range b
  let K := StripCompiler.vars T
  let R := Finset.range b \ K
  let A := StripCompiler.clean F
  have hbag : StripCompiler.bagUnion bags = Finset.range b := by
    ext v
    simp [StripCompiler.bagUnion,bags]
  let hd : StripCompiler.LastData bags :=
    ⟨fun _=>0, fun v hv=>by simpa [bags,hbag] using hv, fun v hv j hj=>by omega⟩
  have hR : R ⊆ StripCompiler.bagUnion bags := by rw [hbag]; exact Finset.sdiff_subset
  have hdis : ∀ p ∈ R, p ∉ StripCompiler.vars T :=
    fun p hp => (Finset.mem_sdiff.mp hp).2
  have hsup : ∀ C ∈ A, StripCompiler.supported C (Finset.range b) := by
    intro C hc v hv
    obtain ⟨l,hl,rfl⟩ := StripCompiler.mem_vars.mp hv
    exact Finset.mem_range.mpr (hf C (StripCompiler.clean_available F C hc) l hl)
  have hc : StripCompiler.Covered bags K A := by
    intro C hc
    exact ⟨0,fun v hv=>Finset.mem_union.mpr (Or.inl (hsup C hc hv))⟩
  have hr : StripCompiler.Remaining R K A := by
    intro C hc v hv
    by_cases h : v∈K
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hsup C hc hv,h⟩))
  have he' : StripCompiler.EntailsDB A T :=
    fun σ hσ=>he σ ((StripCompiler.clean_sat F σ).mp hσ)
  obtain ⟨C,hCT,ss,hs,hout,hlen⟩ := StripCompiler.compile_cover
    (b:=b) (by intro j; simp [bags]) hd (by intros; assumption)
    T hT R hR hdis A F (StripCompiler.clean_normal F) hc hr
    (StripCompiler.clean_available F) he'
  have hK : (StripCompiler.vars T).card ≤ b := by
    have hsub : K ⊆ Finset.range b := by
      intro v hv
      obtain ⟨l,hl,rfl⟩ := StripCompiler.mem_vars.mp hv
      exact Finset.mem_range.mpr (ht l hl)
    simpa using Finset.card_le_card hsub
  have hRc : R.card ≤ b := by
    have hsub : R ⊆ Finset.range b := Finset.sdiff_subset
    simpa using Finset.card_le_card hsub
  refine ⟨C,hCT,⟨ss,hs,hout⟩,hlen.trans ?_⟩
  exact Nat.mul_le_mul hRc (Nat.pow_le_pow_right (by decide) (by omega))

theorem micro_install (Bck : Backend) (b : Nat) (D : DB) (F ts : CNF)
    (f : Nat → Nat) (hf : VarBound F b) (ht : VarBound ts b)
    (hn : ∀ T ∈ ts, NonTautological T) (he : ∀ T ∈ ts, Entails F T)
    (ha : ∀ C ∈ F, renameClause f C ∈ D) :
    Bck.P D {C | ∃ T∈ts, C = renameClause f T} (b*2^(8*b)*ts.length) := by
  obtain ⟨ss,hv,hcost,ho⟩ := batch_derivations F ts (b*2^(8*b))
    (fun T hT=>micro_compile b F T (hn T hT) hf (ht T hT) (he T hT))
  exact Bck.budget (Bck.install f hv ha ho) hcost

def impl (a b : Nat) : Clause := {neg a,pos b}
def selL (g : Name) (e a : Nat) := g .conj (pos e) (pos a)
def selR (g : Name) (e a : Nat) := g .conj (pos e) (neg a)
def selGates : List Gate :=
  [⟨.disj,2,pos 0,pos 1⟩, ⟨.conj,4,pos 3,pos 0⟩, ⟨.conj,5,pos 3,neg 0⟩]
def selCNF : CNF := allDefs selGates ++ [impl 3 2]
def selTargets : CNF := splitCNF 3 4 5 ++ [impl 4 0,impl 5 1]
theorem sel_entails (T : Clause) (ht : T∈selTargets) : Entails selCNF T := by
  intro σ hs
  have h := hs
  simp [selCNF,selGates,allDefs,gate_clauses_iff,Gate.meaning,impl] at h
  simp [selTargets,splitCNF,impl] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> tauto
def selMap (g : Name) (a b e : Nat) : Nat → Nat
  | 0=>a
  | 1=>b
  | 2=>hq g a b
  | 3=>e
  | 4=>selL g e a
  | _=>selR g e a
theorem selector_local (Bck : Backend) (g : Name) (D : DB)
    (hg : HasGates g D) (a b e : Nat) (he : impl e (hq g a b)∈D) :
    Bck.P D {C | C ∈ splitCNF e (selL g e a) (selR g e a) ++
      [impl (selL g e a) a,impl (selR g e a) b]} (6*2^48*6) := by
  let f := selMap g a b e
  have ha : ∀ C∈selCNF, renameClause f C∈D := by
    intro C hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨G,hG,hC⟩ := List.mem_flatMap.mp hc
      simp only [selGates,List.mem_cons,List.not_mem_nil,or_false] at hG
      rcases hG with rfl | rfl | rfl
      · exact map_gate_mem hg f _ rfl hC
      · exact map_gate_mem hg f _ rfl hC
      · exact map_gate_mem hg f _ rfl hC
    · have hC : C = impl 3 2 := by simpa using hc
      subst C
      simpa [impl,f,selMap] using he
  have hnorm : ∀ T∈selTargets, NonTautological T := by unfold NonTautological; decide
  have h := micro_install Bck 6 D selCNF selTargets f
    (by unfold VarBound; decide) (by unfold VarBound; decide) hnorm sel_entails ha
  have hm : renameCNF f selTargets =
      splitCNF e (selL g e a) (selR g e a) ++ [impl (selL g e a) a,impl (selR g e a) b] := by
    simp [renameCNF,selTargets,splitCNF,impl,f,selMap]
  apply Bck.targets h
  intro C hc
  rw [←hm] at hc
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hc
  exact ⟨T,hT,rfl⟩
#print axioms micro_compile
#print axioms selector_local
end Counting
end PHPER


/-! PHP-specific integration and exact numerical target.
The generic specialization and finish_from_core lemmas were checked in Lean.
The final concrete glue below is assembled from those separately checked
components; this exact combined file still needs a joint build.
-/
namespace PHPER

def phpBase (n : Nat) : Nat := n*(n+1)+1
theorem phpBase_pos (n : Nat) : 0 < phpBase n := by simp [phpBase]
theorem xVar_lt_base {n i h : Nat} (hi : i ≤ n) (hh : h < n) :
    xVar n i h < phpBase n := by
  have hm := Nat.mul_le_mul_right n hi
  unfold xVar phpBase
  rw [Nat.mul_add,Nat.mul_one]
  omega
theorem php_varsBound (n : Nat) : VarBound (pairwisePHP n) (phpBase n) := by
  intro C hc l hl
  rcases List.mem_append.mp hc with hrow | hcol
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨h,hh,rfl⟩ := mem_row_iff.mp hl
    exact xVar_lt_base (by have := List.mem_range.mp hi; omega) hh
  · obtain ⟨p,q,h,hpq,hqn,hh,rfl⟩ := holesUpTo_mem.mp hcol
    simp [collision] at hl
    rcases hl with rfl | rfl
    · exact xVar_lt_base (by omega) hh
    · exact xVar_lt_base hqn hh

namespace Integration
abbrev DB := Set Clause
theorem php_preprocessing_from_matrix
    (P : DB → DB → Nat → Prop) (S : Nat → CNF → DB)
    (N : Nat → (Nat → Nat) → Nat → DB) (colCost : Nat → Nat)
    (matrix : ∀ (base n : Nat) (F : CNF), 0 < base → 0 < n →
      ∀ (x : Nat → Nat → Nat), (∀ h < n, ∀ j < n, x h j < base) →
      (∀ h < n, Function.Injective (x h)) →
      (∀ h < n, ∀ a b, a < b → b ≤ n → collision (x h a) (x h b) ∈ F) →
      P (S base F) {C | ∃ h < n, C ∈ N base (x h) n}
        (n*((n-1)+colCost n)))
    (n : Nat) (hn : 0 < n) :
    P (S (phpBase n) (pairwisePHP n))
      {C | ∃ h < n, C ∈ N (phpBase n) (fun j=>xVar n j h) n}
        (n*((n-1)+colCost n)) := by
  apply matrix (phpBase n) n (pairwisePHP n) (phpBase_pos n) hn
    (fun h j=>xVar n j h)
  · intro h hh j hj
    exact xVar_lt_base (by omega) hh
  · intro h hh a b he
    exact (xVar_inj hh hh he).1
  · intro h hh a b hab hb
    exact collision_mem hab hb hh

theorem finish_from_core
    (P : DB → DB → Nat → Prop) (S : Nat → CNF → DB) (N : Nat → (Nat → Nat) → Nat → DB)
    (colCost : Nat → Nat) (hcol : ∀ n, 2*colCost n = n*(n+1))
    (compose : ∀ {D E G : DB} {r s : Nat}, P D E r → P (D ∪ E) G s → P D G (r+s))
    (realize : ∀ {base : Nat} {F : CNF} {r : Nat}, 0<base → VarBound F base →
      P (S base F) {∅} r → HasERWithin F r)
    (pre : ∀ n, 0<n → P (S (phpBase n) (pairwisePHP n))
       {C | ∃ h<n,C∈N (phpBase n) (fun j=>xVar n j h) n} (n*((n-1)+colCost n)))
    (K : Nat)
    (core : ∀ n, 0<n → P
      (S (phpBase n) (pairwisePHP n) ∪
        {C | ∃ h<n,C∈N (phpBase n) (fun j=>xVar n j h) n}) {∅} (K*n^2)) :
    ∀ n, 0<n → ∃ π : Refutation (pairwisePHP n),
      2*π.resolutionCount ≤ n^3+(2*K+3)*n^2 := by
  intro n hn
  obtain ⟨π,hπ⟩ := realize (phpBase_pos n) (php_varsBound n)
    (compose (pre n hn) (core n hn))
  refine ⟨π,?_⟩
  have hm := Nat.mul_le_mul_left (2*n) (Nat.sub_le n 1)
  have hc := congrArg (fun k : Nat => n*k) (hcol n)
  nlinarith
#print axioms php_varsBound
#print axioms php_preprocessing_from_matrix
#print axioms finish_from_core

end Integration
end PHPER


/-! Concrete integration draft. These short specializations are new, and have
not yet been checked in a joint build of all the separately verified modules.
No unconditional upper-bound theorem is asserted here. -/
namespace PHPER
namespace Integration

def globalBackend : Counting.Backend where
  P := Global.Proves
  zero := by
    intro D E h
    exact Global.Proves.refl (fun C hc => Global.known_of_mem (h hc))
  targets := @Global.Proves.targets
  budget := @Global.Proves.budget
  mono := @Global.Proves.mono
  merge := @Global.Proves.merge
  trans := @Global.Proves.trans
  install := by
    intro D F ss ts f hv ha ho
    have h := Global.install_template (targets := {T | T ∈ ts}) f hv
      (fun C hc => Global.known_of_mem (ha C hc))
      (by
        intro T ht
        obtain ⟨C,hsub,hmem⟩ := ho T ht
        exact ⟨C,hmem,hsub⟩)
    apply h.targets
    intro C hc
    obtain ⟨T,ht,rfl⟩ := hc
    exact ⟨T,ht,rfl⟩

def gateName (base : Nat) : Counting.Name :=
  fun op a b => (Global.namedGate base op a b).out

theorem source_has_gates (base : Nat) (F : CNF) (hb : 0<base) :
    Counting.HasGates (gateName base) (Global.Source base F) := by
  intro op a b C hc
  exact Global.namedGate_mem base hb F op a b hc

theorem tree_increment_global (g : Counting.Name) (D : DB)
    (hg : Counting.HasGates g D) (z : Nat) (hz : ({neg z} : Clause) ∈ D)
    {h : Nat} (t : Counting.UpdateTree h) (hr : t.req ⊆ D) :
    Global.Proves D (Counting.IncIF g (t.oldWord g z) (t.newWord g z) t.flag (h+1))
      (Counting.transitionK*perfectWork h) := by
  apply Counting.tree_increment_from_parent globalBackend
    (Counting.parent_increment globalBackend) g D hg z hz t hr

def CompactInterface (n : Nat) : DB :=
  {C | ∃ h<n,C∈Global.NoReuse (phpBase n) (fun j=>xVar n j h) n}

theorem pairwise_preprocessing (n : Nat) (hn : 0<n) :
    Global.Proves (Global.Source (phpBase n) (pairwisePHP n))
      (CompactInterface n) (n*((n-1)+Global.colCost n)) :=
  php_preprocessing_from_matrix Global.Proves Global.Source Global.NoReuse
    Global.colCost Global.matrix_preprocess n hn

/-- The remaining obligation: construct the uniformly costed compact-instance
refutation. This is a proposition, NOT an axiom or an asserted theorem. -/
def QuadraticCore : Prop :=
  ∃ K : Nat, ∀ n, 0<n → Global.Proves
    (Global.Source (phpBase n) (pairwisePHP n) ∪ CompactInterface n) {∅} (K*n^2)

theorem pairwise_upper_of_quadratic_core (hcore : QuadraticCore) :
    ∃ A : Nat, ∀ n, 0<n → ∃ π : Refutation (pairwisePHP n),
      2*π.resolutionCount ≤ n^3 + A*n^2 := by
  obtain ⟨K,hK⟩ := hcore
  refine ⟨2*K+3,?_⟩
  exact finish_from_core Global.Proves Global.Source Global.NoReuse Global.colCost
    Global.two_colCost @Global.Proves.trans @Global.realize pairwise_preprocessing K hK

#print axioms tree_increment_global
#print axioms pairwise_preprocessing
#print axioms pairwise_upper_of_quadratic_core
end Integration
end PHPER
namespace PHPER.Finish
open PHPER PHPER.Counting PHPER.Global PHPER.Integration PHPER.Ripple
open scoped BigOperators
abbrev DBase := Set Clause
def oneTarget {D : DBase} {C : Clause} (h : C ∈ D) : Proves D {C} 0 :=
  Proves.refl (by intro T hT; exact known_of_mem (by simpa only [Set.mem_singleton_iff.mp hT] using h))
theorem singleWeak {D : DBase} {C T : Clause} {r : Nat}
    (h : Proves D {C} r) (hc : C ⊆ T) : Proves D {T} r := by
  obtain ⟨ss,hv,hcost,ho⟩ := h
  refine ⟨ss,hv,hcost,?_⟩
  intro A ha
  have he : A = T := Set.mem_singleton_iff.mp ha
  subst A
  exact (ho C (by simp)).weaken hc
theorem keepBoth {D E G : DBase} {r s : Nat}
    (he : Proves D E r) (hg : Proves (D ∪ E) G s) : Proves D (E ∪ G) (r+s) := by
  have hkeep : Proves (D ∪ E) E 0 :=
    Proves.refl (fun C hC => known_of_mem (Or.inr hC))
  simpa using he.trans (hkeep.merge hg)
theorem replacePos (D : DBase) (C : Clause) (a b : Nat)
    (ha : insert (pos a) C ∈ D) (hb : Counting.impl a b ∈ D) :
    Proves D {insert (pos b) C} 1 := by
  let st : Step := ⟨insert (pos a) C,Counting.impl a b,a⟩
  have hp : PivotOK st.pivot st.left st.right := by simp [st,PivotOK,Counting.impl]
  apply singleWeak (prove_step st ha hb hp)
  intro l hl
  rcases Finset.mem_union.mp hl with hl | hl
  · have h := Finset.mem_erase.mp hl
    rcases Finset.mem_insert.mp h.2 with he | he
    · exact (h.1 he).elim
    · exact Finset.mem_insert_of_mem he
  · have h := Finset.mem_erase.mp hl
    rcases Finset.mem_insert.mp h.2 with he | he
    · exact (h.1 he).elim
    · rw [Finset.mem_singleton.mp he]
      simp
theorem orLeft {g : Name} {D : DBase} (hg : HasGates g D) (a b : Nat) :
    Counting.impl a (hq g a b) ∈ D := by
  apply hg .disj (pos a) (pos b)
  simp [ng,hq,Counting.impl,Gate.clauses,Lit.flip,pos,neg]
theorem orRight {g : Name} {D : DBase} (hg : HasGates g D) (a b : Nat) :
    Counting.impl b (hq g a b) ∈ D := by
  apply hg .disj (pos a) (pos b)
  simp [ng,hq,Counting.impl,Gate.clauses,Lit.flip,pos,neg]
def orTree (g : Name) : Nat → (Nat → Nat) → Nat
  | 0, x => x 0
  | h+1, x => hq g (orTree g h x) (orTree g h (fun j => x (2^h+j)))
def rowLits (h : Nat) (x : Nat → Nat) : Clause :=
  (Finset.range (2^h)).image (fun j => pos (x j))
theorem rowLits_split (h : Nat) (x : Nat → Nat) :
    rowLits (h+1) x =
      rowLits h x ∪ rowLits h (fun j=>x (2^h+j)) := by
  ext l
  simp only [rowLits,Finset.mem_image,Finset.mem_range,Finset.mem_union,Nat.two_pow_succ]
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases hh : j<2^h
    · exact Or.inl ⟨j,hh,rfl⟩
    · exact Or.inr ⟨j-2^h,by omega,by congr 2; omega⟩
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨2^h+j,by omega,rfl⟩
theorem collapseRow (g : Name) (h : Nat) (x : Nat → Nat) (D : DBase)
    (hg : HasGates g D) (C : Clause) (hx : C ∪ rowLits h x ∈ D) :
    Proves D {insert (pos (orTree g h x)) C} (2*(2^h-1)) := by
  induction h generalizing x D C with
  | zero =>
    apply (oneTarget ?_).budget (by omega)
    simpa [rowLits,orTree,Finset.union_comm] using hx
  | succ h ih =>
    let a := orTree g h x
    let b := orTree g h (fun j=>x (2^h+j))
    let RC := rowLits h (fun j=>x (2^h+j))
    let T1 := insert (pos a) (C ∪ RC)
    let T2 := insert (pos b) (insert (pos a) C)
    let T3 := insert (pos (hq g a b)) (insert (pos b) C)
    have h1 : Proves D {T1} (2*(2^h-1)) := by
      apply ih x D hg (C∪RC)
      simpa [rowLits_split,RC,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hx
    let D1 := D ∪ ({T1} : DBase)
    have h2 : Proves D1 {T2} (2*(2^h-1)) := by
      apply ih (fun j=>x (2^h+j)) D1 (hg.mono Set.subset_union_left) (insert (pos a) C)
      have hm : T1 ∈ D1 := Or.inr rfl
      simpa [T1,RC,Finset.insert_union] using hm
    let D2 := D ∪ ({T2} : DBase)
    have h3 : Proves D2 {T3} 1 := by
      apply replacePos D2 (insert (pos b) C) a (hq g a b)
      · exact Or.inr (by simp [T2,Finset.insert_comm])
      · exact Or.inl (orLeft hg a b)
    let D3 := D2 ∪ ({T3} : DBase)
    have h4 : Proves D3 {insert (pos (hq g a b)) C} 1 := by
      have he : Proves D3 {insert (pos (hq g a b)) (insert (pos (hq g a b)) C)} 1 := by
        apply replacePos D3 (insert (pos (hq g a b)) C) b (hq g a b)
        · exact Or.inr (by simp [T3,Finset.insert_comm])
        · exact Or.inl (Or.inl (orRight hg a b))
      simpa using he
    have hcost := ((h1.trans h2).trans (h3.trans h4))
    apply (show Proves D {insert (pos (orTree g (h+1) x)) C}
        ((2*(2^h-1)+2*(2^h-1))+(1+1)) from hcost).budget
    rw [Nat.two_pow_succ]
    have hp := Nat.two_pow_pos h
    omega
def selector (g : Name) : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, e, _ => e
  | h+1, x, e, j =>
      if j < 2^h then selector g h x (selL g e (orTree g h x)) j
      else selector g h (fun k=>x (2^h+k)) (selR g e (orTree g h x)) (j-2^h)
def SelReq (g : Name) : Nat → (Nat → Nat) → Nat → DBase
  | 0, x, e => {Counting.impl e (x 0)}
  | h+1, x, e =>
    let a := orTree g h x
    let L := selL g e a
    let R := selR g e a
    (SelReq g h x L ∪ SelReq g h (fun k=>x (2^h+k)) R) ∪ {C | C ∈ splitCNF e L R}
def selCost : Nat := 6*2^48*6
theorem selector_tree (g : Name) (h : Nat) (x : Nat → Nat) (e : Nat)
    (D : DBase) (hg : HasGates g D) (he : Counting.impl e (orTree g h x) ∈ D) :
    Proves D (SelReq g h x e) (selCost*(2^h-1)) := by
  induction h generalizing x e D with
  | zero =>
    apply Proves.refl
    intro C hc
    have hC : C = Counting.impl e (x 0) := hc
    subst C
    exact known_of_mem he
  | succ h ih =>
    let a := orTree g h x
    let b := orTree g h (fun k=>x (2^h+k))
    let L := selL g e a
    let R := selR g e a
    let E : DBase := {C | C∈ splitCNF e L R ++ [Counting.impl L a,Counting.impl R b]}
    have hlocal : Proves D E selCost := selector_local globalBackend g D hg a b e he
    let D1 := D ∪ E
    have hl : Counting.impl L a ∈ D1 := Or.inr (by simp [E])
    have hr : Counting.impl R b ∈ D1 := Or.inr (by simp [E])
    have hleft := ih x L D1 (hg.mono Set.subset_union_left) hl
    have hright := ih (fun k=>x (2^h+k)) R D1 (hg.mono Set.subset_union_left) hr
    have hsplit : Proves D1 {C | C ∈ splitCNF e L R} 0 :=
      Proves.refl (by intro C hc; exact known_of_mem (Or.inr (List.mem_append.mpr (Or.inl hc))))
    have hboth := hlocal.trans ((hleft.merge hright).merge hsplit)
    apply (show Proves D (SelReq g (h+1) x e)
       (selCost + (selCost*(2^h-1)+selCost*(2^h-1)+0)) from hboth).budget
    rw [Nat.two_pow_succ]
    have hp := Nat.two_pow_pos h
    have heq : 2^h+2^h-1 = 1+(2^h-1)+(2^h-1) := by omega
    rw [heq,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
theorem selector_leaf (g : Name) (h : Nat) (x : Nat → Nat) (e j : Nat) (hj : j<2^h) :
    Counting.impl (selector g h x e j) (x j) ∈ SelReq g h x e := by
  induction h generalizing x e j with
  | zero =>
    have he : j=0 := by simpa using hj
    subst j
    rfl
  | succ h ih =>
    by_cases hjl : j < 2^h
    · exact Or.inl (Or.inl (by simpa [selector,hjl] using ih x (selL g e (orTree g h x)) j hjl))
    · have hjr : j-2^h < 2^h := by rw [Nat.two_pow_succ] at hj; omega
      have he : 2^h+(j-2^h)=j := by omega
      have H := ih (fun k=>x (2^h+k)) (selR g e (orTree g h x)) (j-2^h) hjr
      exact Or.inl (Or.inr (by simpa [selector,hjl,he] using H))
def countWord (g : Name) (z : Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, p => fun _=>p 0
  | h+1,p => addWord g z (countWord g z h p)
        (countWord g z h (fun j=>p (2^h+j))) (h+1)
theorem countWord_ext (g : Name) (z h : Nat) (p q : Nat → Nat)
    (he : ∀ j<2^h,p j=q j) : countWord g z h p = countWord g z h q := by
  induction h generalizing p q with
  | zero => simp [countWord,he 0 (by decide)]
  | succ h ih =>
    simp only [countWord]
    rw [ih p q (fun j hj=>he j (by rw [Nat.two_pow_succ]; omega))]
    rw [ih (fun j=>p (2^h+j)) (fun j=>q (2^h+j)) (fun j hj=>he _ (by rw [Nat.two_pow_succ]; omega))]
def buildUpdate (g : Name) : (h : Nat) → (Nat→Nat) → (Nat→Nat) → Nat → UpdateTree h
  | 0,x,p,e => .leaf (p 0) e
  | h+1,x,p,e => .node e
      (buildUpdate g h x p (selL g e (orTree g h x)))
      (buildUpdate g h (fun j=>x (2^h+j)) (fun j=>p (2^h+j)) (selR g e (orTree g h x)))
@[simp] theorem build_flag (g : Name) (h : Nat) (x p : Nat→Nat) (e : Nat) :
    (buildUpdate g h x p e).flag = e := by cases h <;> rfl
theorem build_old (g : Name) (z h : Nat) (x p : Nat→Nat) (e : Nat) :
    (buildUpdate g h x p e).oldWord g z = countWord g z h p := by
  induction h generalizing x p e with
  | zero => rfl
  | succ h ih => simp [buildUpdate,UpdateTree.oldWord,countWord,ih]
def nextP (g : Name) (h : Nat) (x p : Nat→Nat) (e j : Nat) :=
  hq g (p j) (selector g h x e j)
theorem build_new (g : Name) (z h : Nat) (x p : Nat→Nat) (e : Nat) :
    (buildUpdate g h x p e).newWord g z = countWord g z h (nextP g h x p e) := by
  induction h generalizing x p e with
  | zero => rfl
  | succ h ih =>
    simp only [buildUpdate,UpdateTree.newWord,countWord,ih]
    have hl : countWord g z h (nextP g h x p (selL g e (orTree g h x))) =
        countWord g z h (nextP g (h+1) x p e) := by
      apply countWord_ext
      intro j hj
      simp [nextP,selector,hj]
    have hr : countWord g z h (nextP g h (fun j=>x (2^h+j)) (fun j=>p (2^h+j)) (selR g e (orTree g h x))) =
        countWord g z h (fun j=>nextP g (h+1) x p e (2^h+j)) := by
      apply countWord_ext
      intro j hj
      have hge : ¬ 2^h+j < 2^h := by omega
      simp [nextP,selector,hge]
    rw [hl,hr]
theorem build_req (g : Name) (h : Nat) (x p : Nat→Nat) (e : Nat) (D : DBase)
    (hs : SelReq g h x e ⊆ D)
    (hc : ∀ j<2^h, collision (p j) (selector g h x e j) ∈ D) :
    (buildUpdate g h x p e).req ⊆ D := by
  induction h generalizing x p e with
  | zero =>
    intro C hC
    have he : C = collision (p 0) e := hC
    subst C
    exact hc 0 (by decide)
  | succ h ih =>
    intro C hC
    rcases hC with (hl|hr)|hm
    · exact ih x p (selL g e (orTree g h x)) (fun T ht=>hs (Or.inl (Or.inl ht)))
        (fun j hj=>by
          have H := hc j (by rw [Nat.two_pow_succ]; omega)
          simpa [selector,hj] using H) hl
    · exact ih (fun j=>x (2^h+j)) (fun j=>p (2^h+j)) (selR g e (orTree g h x))
        (fun T ht=>hs (Or.inl (Or.inr ht)))
        (fun j hj=>by
          have H := hc (2^h+j) (by rw [Nat.two_pow_succ]; omega)
          have hge : ¬ 2^h+j < 2^h := by omega
          simpa [selector,hge] using H) hr
    · apply hs
      right
      simpa [build_flag] using hm
theorem increment_row (g : Name) (z h : Nat) (x p : Nat→Nat) (e : Nat) (D : DBase)
    (hg : HasGates g D) (hz : ({neg z} : Clause)∈D)
    (hs : SelReq g h x e ⊆ D)
    (hc : ∀ j<2^h, collision (p j) (selector g h x e j) ∈ D) :
    Proves D (IncIF g (countWord g z h p) (countWord g z h (nextP g h x p e)) e (h+1))
      (transitionK*perfectWork h) := by
  have H := tree_increment_global g D hg z hz (buildUpdate g h x p e) (build_req g h x p e D hs hc)
  simpa only [build_old,build_new,build_flag] using H
theorem constVal_shift (b : Nat → Bool) (w : Nat) :
    constVal b (w+1) = 2*constVal (fun k=>b (k+1)) w + bit (b 0) := by
  unfold constVal
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,one_mul,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring
theorem constVal_testBit (n w : Nat) (hn : n < 2^w) :
    constVal (Nat.testBit n) w = n := by
  induction w generalizing n with
  | zero => simp at hn; simp [show n=0 by omega]
  | succ w ih =>
    rw [constVal_shift]
    have he : (fun k=>n.testBit (k+1)) = Nat.testBit (n/2) := by
      funext k; exact Nat.testBit_succ n k
    rw [he,ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn))]
    have hb : bit (n.testBit 0) = n%2 := by
      rw [Nat.testBit_zero]
      by_cases h : n%2=1 <;> simp [bit,h] <;> omega
    rw [hb]
    omega
def cmpCarry (g : Name) (z : Nat) (a : Nat→Nat) (b : Nat→Bool) : Nat → Nat
  | 0 => z
  | k+1 => g (if b k then .conj else .disj) (pos (a k)) (pos (cmpCarry g z a b k))
def fitsStrip (q : Nat) (F : CNF)
    (hc : ∀ C∈F, ∃ k≤q, ∀ l∈C, atSlice k l.var) :
    StripWitness F 68 (q+1) where
  bags := (fiveStrip q).bags
  size := (fiveStrip q).size
  interval := (fiveStrip q).interval
  covers := by
    intro C hC
    obtain ⟨k,hk,hfit⟩ := hc C hC
    exact ⟨⟨k,by omega⟩,fun l hl=>(mem_sliceBag k l.var).mpr (hfit l hl)⟩
def advOld (i k : Nat) : CNF := (cmpGate (addr k 0) (carry 9 0 k) (addr k 9) ((i-1).testBit k)).clauses
def advNew (i k : Nat) : CNF := (cmpGate (addr k 2) (carry 10 0 k) (addr k 10) (i.testBit k)).clauses
def advSlice (i k : Nat) : CNF :=
    leftInc k ++ eqCNF (addr k 2) (addr k 20) ++ advOld i k ++ advNew i k
def advTail (w i : Nat) : CNF :=
    [{neg (carry 19 1 w)}] ++ (if i=0 then [] else [{pos (carry 9 0 w)}])
def advCNF (w i : Nat) : CNF :=
    ([{neg 0},{pos 1}] ++ (List.range w).flatMap (advSlice i)) ++ advTail w i
theorem adv_slice_sat {w i k : Nat} {σ : Valuation} (hk : k<w)
    (hs : (advCNF w i).Sat σ) : (advSlice i k).Sat σ := by
  apply sat_of_subcnf ?_ hs
  intro C hC
  have hm : C∈(List.range w).flatMap (advSlice i) := List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,hC⟩
  simp [advCNF,hm]
theorem adv_semantic (w i : Nat) (hi : i<2^w) (σ : Valuation) (hs : (advCNF w i).Sat σ) :
    σ (carry 10 0 w) := by
  have hz : ¬σ 0 := by have h := hs {neg 0} (by simp [advCNF]); simpa using h
  have he : σ 1 := by have h := hs {pos 1} (by simp [advCNF]); simpa using h
  have hf : ¬σ (carry 19 1 w) := by
    have h := hs {neg (carry 19 1 w)} (by simp [advCNF,advTail]); simpa using h
  have hInc : ∀ k<w,(leftInc k).Sat σ := by
    intro k hk
    apply sat_of_subcnf ?_ (adv_slice_sat hk hs)
    intro C hC; simp [advSlice,hC]
  have hEq : ∀ k<w, σ (addr k 2) ↔ σ (addr k 20) := by
    intro k hk; apply (eqCNF_sat σ _ _).mp
    apply sat_of_subcnf ?_ (adv_slice_sat hk hs)
    intro C hC; simp [advSlice,hC]
  have hOld : ∀ k<w,(advOld i k).Sat σ := by
    intro k hk
    apply sat_of_subcnf ?_ (adv_slice_sat hk hs)
    intro C hC; simp [advSlice,hC]
  have hNew : ∀ k<w,(advNew i k).Sat σ := by
    intro k hk
    apply sat_of_subcnf ?_ (adv_slice_sat hk hs)
    intro C hC; simp [advSlice,hC]
  have hv := ripple_inc (a:=fun k=>addr k 0) (s:=fun k=>addr k 20) (c:=carry 19 1) (w:=w) (σ:=σ)
    (fun k hk=>half_value (hInc k hk))
  have hzero : wireBit σ (carry 19 1 w)=0 := by simp [wireBit,hf]
  rw [hzero,Nat.mul_zero,Nat.add_zero] at hv
  have hv' : wordVal σ (fun k=>addr k 0) w + 1 = wordVal σ (fun k=>addr k 2) w := by
    rw [wordVal_ext hEq]
    simpa [carry,wireBit,he] using hv
  have hprev := comparator_semantic (input:=fun k=>addr k 0) (g:=carry 9 0)
    (bound:=Nat.testBit (i-1)) (w:=w) (σ:=σ) (by simpa [carry] using hz)
    (fun k hk=>cmpGate_semantic (hOld k hk))
  have hnext := comparator_semantic (input:=fun k=>addr k 2) (g:=carry 10 0)
    (bound:=Nat.testBit i) (w:=w) (σ:=σ) (by simpa [carry] using hz)
    (fun k hk=>cmpGate_semantic (hNew k hk))
  rw [constVal_testBit i w hi] at hnext
  apply hnext.mpr
  by_cases h : i=0
  · omega
  · have hu : σ (carry 9 0 w) := by
      have ht := hs {pos (carry 9 0 w)} (by simp [advCNF,advTail,h])
      simpa using ht
    have hpre := hprev.mp hu
    rw [constVal_testBit (i-1) w (by omega)] at hpre
    omega
theorem fits_adv (i k : Nat) : Fits k (advSlice i k) := by
  have ha := at_here k 0 (by decide)
  have hb := at_here k 2 (by decide)
  have hinc : Fits k (leftInc k) := fits_half ha (at_carry k 19 1 (by decide) (by decide))
    (at_here k 18 (by decide)) (at_here k 19 (by decide)) (at_here k 20 (by decide))
  have heq : Fits k (eqCNF (addr k 2) (addr k 20)) := by
    simp [Fits,eqCNF,pos,neg,hb,at_here k 20 (by decide)]
  have ho : Fits k (advOld i k) := fits_cmp ha (at_carry k 9 0 (by decide) (by decide)) (at_here k 9 (by decide))
  have hn : Fits k (advNew i k) := fits_cmp hb (at_carry k 10 0 (by decide) (by decide)) (at_here k 10 (by decide))
  exact fits_append (fits_append (fits_append hinc heq) ho) hn
def advStrip (w i : Nat) : StripWitness (advCNF w i) 68 (w+1) :=
  fitsStrip w _ (by
    intro C hC
    simp only [advCNF,List.mem_append] at hC
    rcases hC with (hc|hc)|hc
    · refine ⟨0,by omega,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl <;> simp [atSlice,pos,neg]
    · obtain ⟨k,hk,hC⟩ := List.mem_flatMap.mp hc
      exact ⟨k,by have := List.mem_range.mp hk; omega,fits_adv i k C hC⟩
    · refine ⟨w,le_rfl,?_⟩
      have ha := at_carry w 19 1 (by decide) (by decide)
      have hb := at_carry w 9 0 (by decide) (by decide)
      by_cases hi : i=0 <;> simp [advTail,hi] at hc
      · subst C; simpa [neg] using ha
      · rcases hc with rfl|rfl
        · simpa [neg] using ha
        · simpa [pos] using hb)
def advGlobals (z e : Nat) : Nat→Nat
  | 0=>z
  | _=>e
def advSlots (g : Name) (z e i : Nat) (a b : Nat→Nat) (k : Nat) : Nat→Nat
  | 0=>a k
  | 2=>b k
  | 9=>cmpCarry g z a (Nat.testBit (i-1)) (k+1)
  | 10=>cmpCarry g z b (Nat.testBit i) (k+1)
  | 18=>hq g (a k) (incCarry g a e k)
  | 19=>incCarry g a e (k+1)
  | _=>incSum g a e k
def advMap (g : Name) (z e i : Nat) (a b : Nat→Nat) :=
  addrMap (advGlobals z e) (advSlots g z e i a b)
theorem advMap_inc (g : Name) (z e i : Nat) (a b : Nat→Nat) (k : Nat) :
    advMap g z e i a b (carry 19 1 k)=incCarry g a e k := by
  cases k <;> simp [advMap,addrMap_carry,advGlobals,advSlots,incCarry]
theorem advMap_old (g : Name) (z e i : Nat) (a b : Nat→Nat) (k : Nat) :
    advMap g z e i a b (carry 9 0 k)=cmpCarry g z a (Nat.testBit (i-1)) k := by
  cases k <;> simp [advMap,addrMap_carry,advGlobals,advSlots,cmpCarry]
theorem advMap_new (g : Name) (z e i : Nat) (a b : Nat→Nat) (k : Nat) :
    advMap g z e i a b (carry 10 0 k)=cmpCarry g z b (Nat.testBit i) k := by
  cases k <;> simp [advMap,addrMap_carry,advGlobals,advSlots,cmpCarry]
theorem adv_premises (g : Name) (D : DBase) (hg : HasGates g D)
    (z e i w : Nat) (a b : Nat→Nat) (hz : ({neg z} : Clause)∈D)
    (he : ({pos e} : Clause)∈D) (hIF : IncIF g a b e w ⊆ D)
    (hprev : i≠0 → ({pos (cmpCarry g z a (Nat.testBit (i-1)) w)} : Clause)∈D) :
    ∀ C∈advCNF w i, renameClause (advMap g z e i a b) C∈D := by
  let M := advMap g z e i a b
  have hInc : ∀ k C, C∈leftInc k → renameClause M C∈D := by
    intro k; apply map_half hg
    all_goals simp only [M,advMap_inc]; simp [advMap,advSlots,incCarry,incSum]
  have hOld : ∀ k C, C∈advOld i k → renameClause M C∈D := by
    intro k C hc
    apply map_gate_mem hg M _ ?_ hc
    simp only [cmpGate,M,advMap_old,renameLit_pos]
    simp [advMap,advSlots,cmpCarry]
  have hNew : ∀ k C, C∈advNew i k → renameClause M C∈D := by
    intro k C hc
    apply map_gate_mem hg M _ ?_ hc
    simp only [cmpGate,M,advMap_new,renameLit_pos]
    simp [advMap,advSlots,cmpCarry]
  intro C hC
  simp only [advCNF,List.mem_append] at hC
  rcases hC with (hc|hc)|hc
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · simpa [M,advMap,advGlobals] using hz
    · simpa [M,advMap,advGlobals] using he
  · obtain ⟨k,hk,hC⟩ := List.mem_flatMap.mp hc
    simp only [advSlice,List.mem_append] at hC
    rcases hC with ((hC|hC)|hC)|hC
    · exact hInc k C hC
    · apply hIF; left
      refine ⟨k,List.mem_range.mp hk,?_⟩
      have hmap : renameCNF M (eqCNF (addr k 2) (addr k 20)) = eqCNF (b k) (incSum g a e k) := by
        simp [renameCNF,eqCNF,M,advMap,advSlots]
      rw [← hmap]
      exact List.mem_map.mpr ⟨C,hC,rfl⟩
    · exact hOld k C hC
    · exact hNew k C hC
  · by_cases hi : i=0
    · have hC : C = {neg (carry 19 1 w)} := by simpa [advTail,hi] using hc
      subst C
      apply hIF; right
      simp [advMap_inc]
    · simp [advTail,hi] at hc
      rcases hc with rfl|rfl
      · apply hIF; right; simp [advMap_inc]
      · simpa [advMap_old] using hprev hi
def stripK : Nat := 68*2^280
theorem advance_lower (g : Name) (D : DBase) (hg : HasGates g D)
    (z e i w : Nat) (a b : Nat→Nat) (hz : ({neg z} : Clause)∈D)
    (he : ({pos e} : Clause)∈D) (hIF : IncIF g a b e w ⊆ D)
    (hi : i<2^w)
    (hprev : i≠0 → ({pos (cmpCarry g z a (Nat.testBit (i-1)) w)} : Clause)∈D) :
    Proves D {{pos (cmpCarry g z b (Nat.testBit i) w)}} (stripK*(w+2)) := by
  let T : Clause := {pos (carry 10 0 w)}
  obtain ⟨C,hC,π,hcost⟩ := boundedStripCompiler_explicit 68 (advCNF w i) T (w+1)
    (by simp [T,NonTautological,Lit.flip,pos])
    (by simp [T]) (advStrip w i)
    (by intro σ hσ; simpa [T] using adv_semantic w i hi σ hσ)
  let M := advMap g z e i a b
  have hinst := globalBackend.install (ts:=[T]) M π.valid
    (adv_premises g D hg z e i w a b hz he hIF hprev)
    (by
      intro U hU
      have hUT : U=T := List.mem_singleton.mp hU
      subst U
      exact ⟨C,hC,π.output⟩)
  have hout : Proves D {{pos (cmpCarry g z b (Nat.testBit i) w)}} π.steps.length := by
    apply (show Proves D {C' | ∃ T'∈[T],C'=renameClause M T'} π.steps.length from hinst).targets
    intro C' hc
    have h : C'={pos (cmpCarry g z b (Nat.testBit i) w)} := hc
    subst C'
    exact ⟨T,by simp,by simp [T,M,advMap_new]⟩
  exact hout.budget hcost
def capSlots (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) : Nat→Nat
  | 0=>a k
  | 1=>b k
  | 2=>hq g (a k) (b k)
  | 3=>hp g (a k) (b k)
  | 4=>hs g (a k) (b k)
  | 5=>hq g (hs g (a k) (b k)) (addCarry g z a b k)
  | 6=>hp g (hs g (a k) (b k)) (addCarry g z a b k)
  | 7=>addSum g z a b k
  | 8=>addCarry g z a b (k+1)
  | 9=>cmpCarry g z a A (k+1)
  | 10=>cmpCarry g z b B (k+1)
  | _=>cmpCarry g z (addWord g z a b q) P (k+1)
def capMap (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) :=
  addrMap (fun _=>z) (capSlots g z q a b A B P)
theorem capMap_add (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) :
    capMap g z q a b A B P (carry 8 0 k)=addCarry g z a b k := by
  cases k <;> simp [capMap,addrMap_carry,capSlots,addCarry]
theorem capMap_left (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) :
    capMap g z q a b A B P (carry 9 0 k)=cmpCarry g z a A k := by
  cases k <;> simp [capMap,addrMap_carry,capSlots,cmpCarry]
theorem capMap_right (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) :
    capMap g z q a b A B P (carry 10 0 k)=cmpCarry g z b B k := by
  cases k <;> simp [capMap,addrMap_carry,capSlots,cmpCarry]
theorem capMap_parent (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) :
    capMap g z q a b A B P (carry 11 0 k)=cmpCarry g z (addWord g z a b q) P k := by
  cases k <;> simp [capMap,addrMap_carry,capSlots,cmpCarry]
theorem capMap_word (g : Name) (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool) (k : Nat) :
    capMap g z q a b A B P (parentWord q 7 8 k)=addWord g z a b q k := by
  by_cases hk : k<q
  · simp [parentWord,addWord,hk,capMap,capSlots]
  · simp [parentWord,addWord,hk,capMap_add]
theorem cap_premises (g : Name) (D : DBase) (hg : HasGates g D)
    (z q : Nat) (a b : Nat→Nat) (A B P : Nat→Bool)
    (hz : ({neg z} : Clause)∈D)
    (hl : ({neg (cmpCarry g z a A q)} : Clause)∈D)
    (hr : ({neg (cmpCarry g z b B q)} : Clause)∈D) :
    ∀ C∈capacityCNF q A B P, renameClause (capMap g z q a b A B P) C∈D := by
  let M := capMap g z q a b A B P
  have ha : ∀ k C, C∈capAdder k → renameClause M C∈D := by
    intro k; apply map_full hg
    all_goals simp only [M,capMap_add]; simp [capMap,capSlots,addSum,addCarry,fc,fs]
  have hL : ∀ k C, C∈capLeft A k → renameClause M C∈D := by
    intro k C hc
    apply map_gate_mem hg M _ ?_ hc
    simp only [cmpGate,M,capMap_left,renameLit_pos]
    simp [capMap,capSlots,cmpCarry]
  have hR : ∀ k C, C∈capRight B k → renameClause M C∈D := by
    intro k C hc
    apply map_gate_mem hg M _ ?_ hc
    simp only [cmpGate,M,capMap_right,renameLit_pos]
    simp [capMap,capSlots,cmpCarry]
  have hP : ∀ k C, C∈capParent q P k → renameClause M C∈D := by
    intro k C hc
    apply map_gate_mem hg M _ ?_ hc
    simp only [cmpGate,M,capMap_parent,capMap_word,renameLit_pos]
    simp [capMap,capSlots,cmpCarry]
  intro C hC
  simp only [capacityCNF,List.mem_append] at hC
  rcases hC with (hc|hc)|hc
  · have he : C={neg 0} := by simpa using hc
    subst C
    simpa [M,capMap] using hz
  · obtain ⟨k,hk,hC⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hC with hC|hC
    · by_cases h : k<q
      · simp only [if_pos h,List.mem_append] at hC
        rcases hC with (hc|hc)|hc
        · exact ha k C hc
        · exact hL k C hc
        · exact hR k C hc
      · simp [h] at hC
    · exact hP k C hC
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · simpa [M,capMap_left] using hl
    · simpa [M,capMap_right] using hr
theorem capacity_parent (g : Name) (D : DBase) (hg : HasGates g D)
    (z q A B : Nat) (a b : Nat→Nat) (hz : ({neg z} : Clause)∈D)
    (hA : A < 2^q) (hB : B < 2^q)
    (hl : ({neg (cmpCarry g z a (Nat.testBit A) q)} : Clause)∈D)
    (hr : ({neg (cmpCarry g z b (Nat.testBit B) q)} : Clause)∈D) :
    Proves D {{neg (cmpCarry g z (addWord g z a b q) (Nat.testBit (A+B)) (q+1))}}
      (stripK*(q+2)) := by
  have hsum : constVal (Nat.testBit (A+B)) (q+1) =
      constVal (Nat.testBit A) q + constVal (Nat.testBit B) q := by
    rw [constVal_testBit A q hA,constVal_testBit B q hB,constVal_testBit (A+B) (q+1) (by rw [Nat.two_pow_succ]; omega)]
  obtain ⟨C,hC,π,hcost⟩ := capacity_compiled q (Nat.testBit A) (Nat.testBit B) (Nat.testBit (A+B)) hsum
  let T : Clause := {neg (carry 11 0 (q+1))}
  let M := capMap g z q a b (Nat.testBit A) (Nat.testBit B) (Nat.testBit (A+B))
  have hinst := globalBackend.install (ts:=[T]) M π.valid
    (cap_premises g D hg z q a b (Nat.testBit A) (Nat.testBit B) (Nat.testBit (A+B)) hz hl hr)
    (by
      intro U hU
      have he : U=T := List.mem_singleton.mp hU
      subst U
      exact ⟨C,hC,π.output⟩)
  have hout : Proves D {{neg (cmpCarry g z (addWord g z a b q) (Nat.testBit (A+B)) (q+1))}}
      π.steps.length := by
    apply (show Proves D {C' | ∃ T'∈[T],C'=renameClause M T'} π.steps.length from hinst).targets
    intro U hU
    have he : U = {neg (cmpCarry g z (addWord g z a b q) (Nat.testBit (A+B)) (q+1))} := hU
    subst U
    exact ⟨T,by simp,by simp [T,M,capMap_parent]⟩
  exact hout.budget hcost
theorem micro_known (D : DBase) (F ts : CNF) (f : Nat→Nat) (b : Nat)
    (hf : VarBound F b) (ht : VarBound ts b)
    (hn : ∀ T∈ts,NonTautological T) (he : ∀ T∈ts,Entails F T)
    (ha : ∀ C∈F,Known D (renameClause f C)) :
    Proves D (renameClause f '' {T | T∈ts}) (b*2^(8*b)*ts.length) := by
  obtain ⟨ss,hv,hcost,ho⟩ := batch_derivations F ts (b*2^(8*b))
    (fun T hT=>micro_compile b F T (hn T hT) hf (ht T hT) (he T hT))
  exact (install_template f hv ha (by
    intro T hT
    obtain ⟨C,hC,hmem⟩ := ho T hT
    exact ⟨C,hmem,hC⟩)).budget hcost
def cellGate : Gate := ⟨.disj,4,pos 0,pos 3⟩
def cellCNF : CNF := cellGate.clauses ++
    [Counting.impl 0 1,Counting.impl 3 2,collision 1 2,Counting.impl 1 5,Counting.impl 2 5]
def cellTargets : CNF := [collision 0 3,Counting.impl 4 5]
def cellK : Nat := 6*2^48*2
theorem cell_entails (T : Clause) (ht : T∈cellTargets) : Entails cellCNF T := by
  intro σ hs
  simp [cellCNF,cellGate,gate_clauses_iff,Gate.meaning,Counting.impl,collision] at hs
  simp [cellTargets] at ht
  rcases ht with rfl|rfl <;> simp [collision,Counting.impl] <;> tauto
def cellMap (g : Name) (p o x y O : Nat) : Nat→Nat
  | 0=>p
  | 1=>o
  | 2=>x
  | 3=>y
  | 4=>hq g p y
  | _=>O
theorem cell_update (g : Name) (D : DBase) (hg : HasGates g D)
    (p o x y O : Nat)
    (h1 : Known D (Counting.impl p o)) (h2 : Known D (Counting.impl y x))
    (h3 : Known D (collision o x)) (h4 : Known D (Counting.impl o O))
    (h5 : Known D (Counting.impl x O)) :
    Proves D ({collision p y,Counting.impl (hq g p y) O} : DBase) cellK := by
  let f := cellMap g p o x y O
  have h : Proves D (renameClause f '' {T | T∈cellTargets}) cellK := by
    apply micro_known D cellCNF cellTargets f 6
    · unfold VarBound; decide
    · unfold VarBound; decide
    · unfold NonTautological; decide
    · exact cell_entails
    · intro C hc
      rcases List.mem_append.mp hc with hc|hc
      · exact known_of_mem (map_gate_mem hg f cellGate rfl hc)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl
        · simpa [Counting.impl,f,cellMap] using h1
        · simpa [Counting.impl,f,cellMap] using h2
        · simpa [collision,f,cellMap] using h3
        · simpa [Counting.impl,f,cellMap] using h4
        · simpa [Counting.impl,f,cellMap] using h5
  apply h.targets
  intro C hC
  rcases Set.mem_insert_iff.mp hC with rfl|hc
  · exact ⟨collision 0 3,by simp [cellTargets],by simp [collision,f,cellMap]⟩
  · have he : C = Counting.impl (hq g p y) O := hc
    subst C
    exact ⟨Counting.impl 4 5,by simp [cellTargets],by simp [Counting.impl,f,cellMap]⟩
theorem removePos (D : DBase) (C : Clause) (a : Nat)
    (ha : insert (pos a) C ∈ D) (hb : ({neg a} : Clause)∈D) :
    Proves D {C} 1 := by
  let st : Step := ⟨insert (pos a) C,{neg a},a⟩
  have hp : PivotOK st.pivot st.left st.right := by simp [st,PivotOK]
  apply singleWeak (prove_step st ha hb hp)
  intro l hl
  rcases Finset.mem_union.mp hl with hl|hl
  · have h := Finset.mem_erase.mp hl
    exact (Finset.mem_insert.mp h.2).resolve_left h.1
  · have h := Finset.mem_erase.mp hl
    exact False.elim (h.1 (Finset.mem_singleton.mp h.2))
theorem neg_unit (D : DBase) (a b : Nat) (ha : ({neg a} : Clause)∈D)
    (hab : Counting.impl b a∈D) : Proves D {{neg b}} 1 := by
  apply removePos D {neg b} a ?_ ha
  have hswap : insert (pos a) ({neg b} : Clause) = Counting.impl b a := by
    ext l
    simp only [Counting.impl, Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  rw [hswap]
  exact hab
theorem false_gate (g : Name) (D : DBase) (hg : HasGates g D) (a : Nat) :
    Proves D {{neg (g .conj (pos a) (neg a))}} 1 := by
  let z := g .conj (pos a) (neg a)
  let st : Step := ⟨{pos a,neg z},{neg a,neg z},a⟩
  have hl : st.left∈D := by
    apply hg .conj (pos a) (neg a)
    simp [st,ng,z,Gate.clauses]
  have hr : st.right∈D := by
    apply hg .conj (pos a) (neg a)
    simp [st,ng,z,Gate.clauses]
  have hp : PivotOK st.pivot st.left st.right := by simp [st,PivotOK]
  apply singleWeak (prove_step st hl hr hp)
  intro l hl
  rcases Finset.mem_union.mp hl with hl|hl
  · have h := Finset.mem_erase.mp hl
    exact (Finset.mem_insert.mp h.2).resolve_left h.1
  · have h := Finset.mem_erase.mp hl
    exact (Finset.mem_insert.mp h.2).resolve_left h.1
theorem unit_contra (D : DBase) (a : Nat)
    (ha : ({pos a} : Clause)∈D) (hb : ({neg a} : Clause)∈D) :
    Proves D {∅} 1 := by
  apply removePos D ∅ a ?_ hb
  simpa using ha
def Upper (g : Name) (z w n : Nat) (p : Nat→Nat) : Clause :=
  {neg (cmpCarry g z p (Nat.testBit n) w)}
def ParentCap : Prop :=
  ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ (z q A B : Nat) (a b : Nat→Nat), ({neg z} : Clause)∈D →
    A<2^q → B<2^q → Upper g z q A a∈D → Upper g z q B b∈D →
    Proves D {Upper g z (q+1) (A+B) (addWord g z a b q)} (stripK*(q+2))
theorem cap_leaf (g : Name) (z n : Nat) (p : Nat→Nat) (D : DBase)
    (hg : HasGates g D) (hz : ({neg z} : Clause)∈D)
    (hf : ∀ j<1,n≤j → ({neg (p j)} : Clause)∈D) :
    Proves D {Upper g z 1 (min n 1) (fun _=>p 0)} 2 := by
  by_cases hn : n=0
  · subst n
    let o := hq g (p 0) z
    have he : Upper g z 1 (min 0 1) (fun _=>p 0) = {neg o} := by rfl
    rw [he]
    have hC : ({pos (p 0),pos z,neg o} : Clause)∈D := by
      apply hg .disj (pos (p 0)) (pos z)
      simp [ng,o,hq,Gate.clauses]
    have h1 := removePos D {pos z,neg o} (p 0) hC (hf 0 (by decide) le_rfl)
    have h2 : Proves (D ∪ {{pos z,neg o}}) {{neg o}} 1 :=
      removePos _ _ z (Or.inr rfl) (Or.inl hz)
    exact h1.trans h2
  · have hm : min n 1=1 := by omega
    rw [hm]
    let o := hp g (p 0) z
    have he : Upper g z 1 1 (fun _=>p 0) = {neg o} := by rfl
    rw [he]
    have hC : ({pos z,neg o} : Clause)∈D := by
      apply hg .conj (pos (p 0)) (pos z)
      simp [ng,o,hp,Gate.clauses]
    exact (removePos D {neg o} z hC hz).budget (by decide)
theorem capacity_tree_of_parent (parent : ParentCap) (g : Name) (z h n : Nat)
    (p : Nat→Nat) (D : DBase) (hg : HasGates g D) (hz : ({neg z} : Clause)∈D)
    (hf : ∀ j<2^h,n≤j → ({neg (p j)} : Clause)∈D) :
    Proves D {Upper g z (h+1) (min n (2^h)) (countWord g z h p)}
      (stripK*perfectWork h) := by
  induction h generalizing p D n with
  | zero =>
    have h := cap_leaf g z n p D hg hz (by simpa using hf)
    apply (show Proves D {Upper g z (0+1) (min n (2^0)) (countWord g z 0 p)} 2 from h).budget
    decide
  | succ h ih =>
    let m := 2^h
    let a := countWord g z h p
    let b := countWord g z h (fun j=>p (m+j))
    let A := min n m
    let B := min (n-m) m
    have hl := ih n p D hg hz (fun j hj hn=>hf j (by rw [Nat.two_pow_succ]; omega) hn)
    have hr := ih (n-m) (fun j=>p (m+j)) D hg hz (fun j hj hn=>
      hf (m+j) (by dsimp [m]; rw [Nat.two_pow_succ]; omega) (by dsimp [m]; omega))
    let E : DBase := {Upper g z (h+1) A a} ∪ {Upper g z (h+1) B b}
    have he : Proves D E (stripK*perfectWork h+stripK*perfectWork h) := hl.merge hr
    let D1 := D ∪ E
    have hA : A<2^(h+1) := by dsimp [A,m]; rw [Nat.two_pow_succ]; have := Nat.two_pow_pos h; omega
    have hB : B<2^(h+1) := by dsimp [B,m]; rw [Nat.two_pow_succ]; have := Nat.two_pow_pos h; omega
    have H := parent g D1 (hg.mono Set.subset_union_left) z (h+1) A B a b
      (Or.inl hz) hA hB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have hsum : A+B = min n (2^(h+1)) := by
      dsimp [A,B,m]
      rw [Nat.two_pow_succ]
      omega
    have H' := he.trans H
    rw [hsum] at H'
    apply (show Proves D {Upper g z (h+1+1) (min n (2^(h+1))) (countWord g z (h+1) p)}
      ((stripK*perfectWork h+stripK*perfectWork h)+stripK*(h+1+2)) from H').budget
    have hm : h+3 ≤ (h+3)^2 := by nlinarith
    calc
      (stripK*perfectWork h+stripK*perfectWork h)+stripK*(h+1+2) = stripK*(2*perfectWork h+(h+3)) := by ring
      _ ≤ stripK*(2*perfectWork h+(h+3)^2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)
      _ = stripK*perfectWork (h+1) := rfl
structure Laws where
  weak : ∀ {D : DBase} {C T : Clause} {r : Nat}, Proves D {C} r → C⊆T → Proves D {T} r
  replace : ∀ (D : DBase) (C : Clause) (a b : Nat),
    insert (pos a) C∈D → Counting.impl a b∈D → Proves D {insert (pos b) C} 1
  orL : ∀ {g : Name} {D : DBase}, HasGates g D → ∀ a b, Counting.impl a (hq g a b)∈D
  orR : ∀ {g : Name} {D : DBase}, HasGates g D → ∀ a b, Counting.impl b (hq g a b)∈D
  collapse : ∀ (g : Name) (h : Nat) (x : Nat→Nat) (D : DBase),
    HasGates g D → ∀ C : Clause, C∪rowLits h x∈D →
    Proves D {insert (pos (orTree g h x)) C} (2*(2^h-1))
  select : ∀ (g : Name) (h : Nat) (x : Nat→Nat) (e : Nat) (D : DBase),
    HasGates g D → Counting.impl e (orTree g h x)∈D →
    Proves D (SelReq g h x e) (selCost*(2^h-1))
  selLeaf : ∀ (g : Name) (h : Nat) (x : Nat→Nat) (e j : Nat), j<2^h →
    Counting.impl (selector g h x e j) (x j)∈SelReq g h x e
  cell : ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ p o x y O, Known D (Counting.impl p o) → Known D (Counting.impl y x) →
    Known D (collision o x) → Known D (Counting.impl o O) → Known D (Counting.impl x O) →
    Proves D ({collision p y,Counting.impl (hq g p y) O} : DBase) cellK
  increment : ∀ (g : Name) (z h : Nat) (x p : Nat→Nat) (e : Nat) (D : DBase),
    HasGates g D → ({neg z} : Clause)∈D → SelReq g h x e⊆D →
    (∀ j<2^h,collision (p j) (selector g h x e j)∈D) →
    Proves D (IncIF g (countWord g z h p) (countWord g z h (nextP g h x p e)) e (h+1))
      (transitionK*perfectWork h)
  advance : ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ (z e i w : Nat) (a b : Nat→Nat), ({neg z} : Clause)∈D → ({pos e} : Clause)∈D →
    IncIF g a b e w⊆D → i<2^w →
    (i≠0 → ({pos (cmpCarry g z a (Nat.testBit (i-1)) w)} : Clause)∈D) →
    Proves D {{pos (cmpCarry g z b (Nat.testBit i) w)}} (stripK*(w+2))
  capacity : ∀ (g : Name) (z h n : Nat) (p : Nat→Nat) (D : DBase),
    HasGates g D → ({neg z} : Clause)∈D →
    (∀ j<2^h,n≤j → ({neg (p j)} : Clause)∈D) →
    Proves D {Upper g z (h+1) (min n (2^h)) (countWord g z h p)} (stripK*perfectWork h)
  negUnit : ∀ (D : DBase) (a b : Nat), ({neg a} : Clause)∈D →
    Counting.impl b a∈D → Proves D {{neg b}} 1
  falseGate : ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ a, Proves D {{neg (g .conj (pos a) (neg a))}} 1
  contra : ∀ (D : DBase) (a : Nat), ({pos a} : Clause)∈D →
    ({neg a} : Clause)∈D → Proves D {∅} 1
def gName (n : Nat) : Name := gateName (phpBase n)
def zeroWire (n : Nat) : Nat := gName n .conj (pos 0) (neg 0)
def CoreDB (n : Nat) : DBase := Source (phpBase n) (pairwisePHP n) ∪ CompactInterface n
def BaseDB (n : Nat) : DBase := CoreDB n ∪ {{neg (zeroWire n)}}
theorem core_hasGates (n : Nat) : HasGates (gName n) (CoreDB n) :=
  (source_has_gates (phpBase n) (pairwisePHP n) (phpBase_pos n)).mono Set.subset_union_left
theorem base_hasGates (n : Nat) : HasGates (gName n) (BaseDB n) :=
  (core_hasGates n).mono Set.subset_union_left
theorem base_zero (n : Nat) : ({neg (zeroWire n)} : Clause)∈BaseDB n := Or.inr rfl
def rowX (n i j : Nat) : Nat := if j<n then xVar n i j else zeroWire n
def rootFlag (n h i : Nat) : Nat :=
  let r := orTree (gName n) h (rowX n i)
  hq (gName n) r r
def pState (n h : Nat) : Nat → Nat → Nat
  | 0 => fun _=>zeroWire n
  | i+1 => nextP (gName n) h (rowX n i) (pState n h i) (rootFlag n h i)
def oState (n i j : Nat) : Nat :=
  if j<n ∧ i≠0 then occ (phpBase n) (fun k=>xVar n k j) (i-1) else zeroWire n
def lowerClause (n h i : Nat) : Clause :=
  {pos (cmpCarry (gName n) (zeroWire n) (countWord (gName n) (zeroWire n) h (pState n h i))
    (Nat.testBit (i-1)) (h+1))}
def Inv (n h i : Nat) : DBase :=
  {C | ∃ j<2^h,C=Counting.impl (pState n h i j) (oState n i j)} ∪
  {C | i≠0 ∧ C=lowerClause n h i}
theorem known_false {D : DBase} {z : Nat} {C : Clause}
    (hz : ({neg z} : Clause)∈D) (hc : neg z∈C) : Known D C :=
  ⟨{neg z},hz,Finset.singleton_subset_iff.mpr hc⟩
theorem row_subset_pad (n h i : Nat) (hn : n≤2^h) :
    rowClause n i⊆rowLits h (rowX n i) := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := mem_row_iff.mp hl
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),by simp [rowX,hj]⟩
def RowFacts (n h i : Nat) : DBase :=
  {{pos (rootFlag n h i)}} ∪ SelReq (gName n) h (rowX n i) (rootFlag n h i)
def rowK : Nat := selCost+3
theorem row_bundle (L : Laws) (n h i : Nat) (hn : n≤2^h) (hi : i≤n) (D : DBase)
    (hbase : BaseDB n⊆D) :
    Proves D (RowFacts n h i) (rowK*2^h) := by
  let g := gName n
  let x := rowX n i
  let r := orTree g h x
  let e := rootFlag n h i
  have hg := (base_hasGates n).mono hbase
  have hrow : rowClause n i∈D := hbase (Or.inl (Or.inl (Or.inl (row_mem hi))))
  have hpad : Proves D {rowLits h x} 0 :=
    L.weak (Proves.refl (fun C hc=>known_of_mem (by simpa only [Set.mem_singleton_iff.mp hc] using hrow))) (row_subset_pad n h i hn)
  have hroot := L.collapse g h x (D ∪ {rowLits h x})
    (hg.mono Set.subset_union_left) ∅ (Or.inr (by simp))
  have hroot' : Proves D {{pos r}} (2*(2^h-1)) := by
    simpa [r] using hpad.trans hroot
  have hfwd : Counting.impl r e∈D := L.orL hg r r
  have hback : Counting.impl e r∈D := by
    have H : ({pos r,pos r,neg e} : Clause)∈D := by
      apply hg .disj (pos r) (pos r)
      simp [ng,e,rootFlag,r,x,g,hq,Gate.clauses]
    have heq : Counting.impl e r = ({pos r,pos r,neg e} : Clause) := by
      ext l; simp only [Counting.impl,Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [heq]
    exact H
  have htrue : Proves (D ∪ {{pos r}}) {{pos e}} 1 := by
    simpa using L.replace (D ∪ {{pos r}}) ∅ r e (Or.inr (by simp)) (Or.inl hfwd)
  have hs := L.select g h x e D hg hback
  have H := (hroot'.trans htrue).merge hs
  apply (show Proves D (RowFacts n h i) (2*(2^h-1)+1+selCost*(2^h-1)) from H).budget
  unfold rowK
  have hp := Nat.two_pow_pos h
  have hm := Nat.mul_le_mul_left selCost (Nat.sub_le (2^h) 1)
  rw [Nat.add_mul]
  omega
theorem cell_base (L : Laws) (n i j : Nat) (hi : i≤n) :
    Known (BaseDB n) (collision (oState n i j) (rowX n i j)) ∧
    Known (BaseDB n) (Counting.impl (oState n i j) (oState n (i+1) j)) ∧
    Known (BaseDB n) (Counting.impl (rowX n i j) (oState n (i+1) j)) := by
  have hz := base_zero n
  have hg := base_hasGates n
  by_cases hj : j<n
  · cases i with
    | zero =>
      have ho : oState n 0 j=zeroWire n := by simp [oState]
      have hO : oState n (0+1) j=hq (gName n) (rowX n 0 j) (rowX n 0 j) := by
        simp [oState,rowX,hj,occ,Global.OR,hq,gName,gateName]
      refine ⟨known_false hz (by simp [ho,collision]),known_false hz (by simp [ho,Counting.impl]),?_⟩
      rw [hO]
      exact known_of_mem (L.orL hg _ _)
    | succ t =>
      have hO : oState n (t+1+1) j=hq (gName n) (oState n (t+1) j) (rowX n (t+1) j) := by
        simp [oState,rowX,hj,occ,Global.OR,hq,gName,gateName]
      have hm : collision (xVar n (t+1) j) (occ (phpBase n) (fun k=>xVar n k j) t)∈CompactInterface n :=
        ⟨j,hj,t,by omega,rfl⟩
      have hmb : collision (xVar n (t+1) j) (occ (phpBase n) (fun k=>xVar n k j) t)∈BaseDB n :=
        Or.inl (Or.inr hm)
      refine ⟨known_of_mem ?_,?_,?_⟩
      · have ho : oState n (t+1) j = occ (phpBase n) (fun k=>xVar n k j) t := by simp [oState,hj]
        have hx : rowX n (t+1) j = xVar n (t+1) j := by simp [rowX,hj]
        rw [ho,hx]
        have hswap : collision (occ (phpBase n) (fun k=>xVar n k j) t) (xVar n (t+1) j) =
            collision (xVar n (t+1) j) (occ (phpBase n) (fun k=>xVar n k j) t) := by
          ext l
          simp only [collision, Finset.mem_insert, Finset.mem_singleton]
          exact or_comm
        rw [hswap]
        exact hmb
      · rw [hO]; exact known_of_mem (L.orL hg _ _)
      · rw [hO]; exact known_of_mem (L.orR hg _ _)
  · refine ⟨known_false hz ?_,known_false hz ?_,known_false hz ?_⟩ <;>
      simp [oState,rowX,hj,collision,Counting.impl]
def CellFacts (n h i j : Nat) : DBase :=
  {collision (pState n h i j) (selector (gName n) h (rowX n i) (rootFlag n h i) j),
   Counting.impl (pState n h (i+1) j) (oState n (i+1) j)}
def Cells (n h i : Nat) : DBase := {C | ∃ j<2^h,C∈CellFacts n h i j}
theorem all_cells (L : Laws) (n h i : Nat) (hi : i≤n) (D : DBase)
    (hb : BaseDB n⊆D) (hinv : Inv n h i⊆D) (hr : RowFacts n h i⊆D) :
    Proves D (Cells n h i) (2^h*cellK) := by
  have hg := (base_hasGates n).mono hb
  have h := prove_range D (CellFacts n h i) (fun _=>cellK) (2^h) (by
    intro j hj
    have h1 : Counting.impl (pState n h i j) (oState n i j)∈D :=
      hinv (Or.inl ⟨j,hj,rfl⟩)
    have h2 := hr (Or.inr (L.selLeaf (gName n) h (rowX n i) (rootFlag n h i) j hj))
    obtain ⟨h3,h4,h5⟩ := cell_base L n i j hi
    exact L.cell (gName n) D hg (pState n h i j) (oState n i j) (rowX n i j)
      (selector (gName n) h (rowX n i) (rootFlag n h i) j) (oState n (i+1) j)
      (known_of_mem h1) (known_of_mem h2) (h3.mono hb) (h4.mono hb) (h5.mono hb))
  simpa [Cells] using h
structure StageLaws where
  row : ∀ (n h i : Nat), n≤2^h → i≤n → ∀ D : DBase, BaseDB n⊆D →
    Proves D (RowFacts n h i) (rowK*2^h)
  cells : ∀ (n h i : Nat), i≤n → ∀ D : DBase,
    BaseDB n⊆D → Inv n h i⊆D → RowFacts n h i⊆D →
    Proves D (Cells n h i) (2^h*cellK)
  increment : ∀ (g : Name) (z h : Nat) (x p : Nat→Nat) (e : Nat) (D : DBase),
    HasGates g D → ({neg z} : Clause)∈D → SelReq g h x e⊆D →
    (∀ j<2^h,collision (p j) (selector g h x e j)∈D) →
    Proves D (IncIF g (countWord g z h p) (countWord g z h (nextP g h x p e)) e (h+1))
      (transitionK*perfectWork h)
  advance : ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ (z e i w : Nat) (a b : Nat→Nat), ({neg z} : Clause)∈D → ({pos e} : Clause)∈D →
    IncIF g a b e w⊆D → i<2^w →
    (i≠0 → ({pos (cmpCarry g z a (Nat.testBit (i-1)) w)} : Clause)∈D) →
    Proves D {{pos (cmpCarry g z b (Nat.testBit i) w)}} (stripK*(w+2))
  capacity : ∀ (g : Name) (z h n : Nat) (p : Nat→Nat) (D : DBase),
    HasGates g D → ({neg z} : Clause)∈D →
    (∀ j<2^h,n≤j → ({neg (p j)} : Clause)∈D) →
    Proves D {Upper g z (h+1) (min n (2^h)) (countWord g z h p)} (stripK*perfectWork h)
  negUnit : ∀ (D : DBase) (a b : Nat), ({neg a} : Clause)∈D →
    Counting.impl b a∈D → Proves D {{neg b}} 1
  falseGate : ∀ (g : Name) (D : DBase), HasGates g D →
    ∀ a, Proves D {{neg (g .conj (pos a) (neg a))}} 1
  contra : ∀ (D : DBase) (a : Nat), ({pos a} : Clause)∈D →
    ({neg a} : Clause)∈D → Proves D {∅} 1
def stageK : Nat := rowK+cellK+22*transitionK+3*stripK
theorem height_bound (h : Nat) : h+3≤3*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.two_pow_succ]
    have hp := Nat.two_pow_pos h
    omega
theorem advance_stage (L : StageLaws) (n h i : Nat) (hn : n≤2^h) (hi : i≤n) :
    Proves (BaseDB n ∪ Inv n h i) (Inv n h (i+1)) (stageK*2^h) := by
  let D := BaseDB n ∪ Inv n h i
  let E := RowFacts n h i
  let J := Cells n h i
  let g := gName n
  let z := zeroWire n
  let x := rowX n i
  let p := pState n h i
  let e := rootFlag n h i
  let D1 := D ∪ E
  let D2 := D1 ∪ J
  have hB : BaseDB n⊆D := Set.subset_union_left
  have hD1 : D⊆D1 := Set.subset_union_left
  have hD2 : D1⊆D2 := Set.subset_union_left
  have hB2 := hB.trans (hD1.trans hD2)
  have hrow := L.row n h i hn hi D hB
  have hcell := L.cells n h i hi D1 (hB.trans hD1)
    (fun C hc=>Or.inl (Or.inr hc)) Set.subset_union_right
  have hg2 : HasGates g D2 := (base_hasGates n).mono hB2
  have hz2 : ({neg z} : Clause)∈D2 := hB2 (base_zero n)
  have hS : SelReq g h x e⊆D2 := fun C hc=>Or.inl (Or.inr (Or.inr hc))
  have hC : ∀ j<2^h, collision (p j) (selector g h x e j)∈D2 := by
    intro j hj
    exact Or.inr ⟨j,hj,Or.inl rfl⟩
  let I := IncIF g (countWord g z h p) (countWord g z h (nextP g h x p e)) e (h+1)
  have hinc : Proves D2 I (transitionK*perfectWork h) := L.increment g z h x p e D2 hg2 hz2 hS hC
  let D3 := D2 ∪ I
  have hg3 : HasGates g D3 := hg2.mono Set.subset_union_left
  have hz3 : ({neg z} : Clause)∈D3 := Or.inl hz2
  have he3 : ({pos e} : Clause)∈D3 := Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hip : i<2^(h+1) := by
    rw [Nat.two_pow_succ]
    have hp := Nat.two_pow_pos h
    omega
  have hprev : i≠0 → lowerClause n h i ∈ D3 :=
    fun hn=>Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨hn,rfl⟩))))
  have ha : Proves D3 {lowerClause n h (i+1)} (stripK*(h+3)) := by
    have H := L.advance g D3 hg3 z e i (h+1)
      (countWord g z h p) (countWord g z h (nextP g h x p e))
      hz3 he3 Set.subset_union_right hip hprev
    simpa [lowerClause,pState,g,z,x,p,e] using H
  let V : DBase := {C | ∃ j<2^h,C=Counting.impl (pState n h (i+1) j) (oState n (i+1) j)}
  have hv : Proves D3 V 0 := by
    apply Proves.refl
    intro C hc
    obtain ⟨j,hj,rfl⟩ := hc
    exact known_of_mem (Or.inl (Or.inr ⟨j,hj,Or.inr rfl⟩))
  have hnext := (hv.merge ha).targets (G := Inv n h (i+1)) (by
    intro C hc
    rcases hc with hc|hc
    · exact Or.inl hc
    · exact Or.inr hc.2)
  have H := hrow.trans (hcell.trans (hinc.trans hnext))
  apply (show Proves D (Inv n h (i+1))
    (rowK*2^h+(2^h*cellK+(transitionK*perfectWork h+(0+stripK*(h+3))))) from H).budget
  have h1 := Nat.mul_le_mul_left transitionK (perfectWork_bound h)
  have h2 := Nat.mul_le_mul_left stripK (height_bound h)
  calc
    rowK*2^h+(2^h*cellK+(transitionK*perfectWork h+(0+stripK*(h+3)))) ≤
        rowK*2^h+(2^h*cellK+(transitionK*(22*2^h)+(0+stripK*(3*2^h)))) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add h1 (Nat.add_le_add_left h2 0)) _) _
    _ = stageK*2^h := by unfold stageK; ring
theorem initial_inv (n h : Nat) : Proves (BaseDB n) (Inv n h 0) 0 := by
  apply Proves.refl
  intro C hc
  rcases hc with hc|hc
  · obtain ⟨j,hj,rfl⟩ := hc
    apply known_false (base_zero n)
    simp [pState,oState,Counting.impl]
  · exact False.elim (hc.1 rfl)
theorem all_stages (L : StageLaws) (n h i : Nat) (hn : n≤2^h) (hi : i≤n+1) :
    Proves (BaseDB n) (Inv n h i) (stageK*2^h*i) := by
  induction i with
  | zero => simpa using initial_inv n h
  | succ i ih =>
    have H := (ih (by omega)).trans (advance_stage L n h i hn (by omega))
    simpa [Nat.mul_succ] using H
def PadUnits (n h i : Nat) : DBase :=
    {C | ∃ j<2^h,n≤j ∧ C={neg (pState n h i j)}}
theorem pad_units (L : StageLaws) (n h i : Nat) (D : DBase)
    (hb : BaseDB n⊆D) (hi : Inv n h i⊆D) :
    Proves D (PadUnits n h i) (2^h) := by
  let E : Nat→DBase := fun j=>if n≤j then {{neg (pState n h i j)}} else ∅
  have H := prove_range D E (fun _=>1) (2^h) (by
    intro j hj
    by_cases hpad : n≤j
    · have H : Counting.impl (pState n h i j) (oState n i j)∈D :=
        hi (Or.inl ⟨j,hj,rfl⟩)
      have Hz : oState n i j=zeroWire n := by simp [oState,show ¬j<n by omega]
      rw [Hz] at H
      simpa [E,hpad] using L.negUnit D (zeroWire n) (pState n h i j) (hb (base_zero n)) H
    · rw [show E j=∅ by simp [E,hpad]]
      exact (Proves.refl (by simp [Covers])).budget (by simp))
  apply (show Proves D {C | ∃j<2^h,C∈E j} (2^h) from (by simpa using H)).targets
  intro C hc
  obtain ⟨j,hj,hn,rfl⟩ := hc
  exact ⟨j,hj,by simp [E,hn]⟩
def totalK : Nat := 4*stageK+44*stripK+4
theorem finish_core (L : StageLaws) : QuadraticCore := by
  refine ⟨totalK,?_⟩
  intro n hn
  obtain ⟨h,hlo,hhi⟩ := exists_power_padding n hn
  let m := 2^h
  let D := BaseDB n ∪ Inv n h (n+1)
  let E := PadUnits n h (n+1)
  let g := gName n
  let z := zeroWire n
  let p := pState n h (n+1)
  let w := countWord g z h p
  let u := cmpCarry g z w (Nat.testBit n) (h+1)
  let D1 := D ∪ E
  have hzero : Proves (CoreDB n) {{neg z}} 1 := L.falseGate g (CoreDB n) (core_hasGates n) 0
  have hstages := all_stages L n h (n+1) hlo le_rfl
  have hpad := pad_units L n h (n+1) D Set.subset_union_left Set.subset_union_right
  have hb : BaseDB n⊆D1 := Set.subset_union_left.trans Set.subset_union_left
  have hc : Proves D1 {{neg u}} (stripK*perfectWork h) := by
    have H := L.capacity g z h n p D1 ((base_hasGates n).mono hb) (hb (base_zero n))
      (fun j hj hn=>Or.inr ⟨j,hj,hn,rfl⟩)
    simpa [Upper,u,w,min_eq_left hlo] using H
  have hl : ({pos u} : Clause)∈D1 := by
    have H : lowerClause n h (n+1)∈Inv n h (n+1) := Or.inr ⟨by omega,rfl⟩
    have he : lowerClause n h (n+1)={pos u} := by simp [lowerClause,u,w,g,z,p]
    rw [he] at H
    exact Or.inl (Or.inr H)
  have hd := L.contra (D1 ∪ {{neg u}}) u (Or.inl hl) (Or.inr rfl)
  have H := hzero.trans (hstages.trans (hpad.trans (hc.trans hd)))
  apply (show Proves (CoreDB n) {∅}
    (1+(stageK*2^h*(n+1)+(2^h+(stripK*perfectWork h+1)))) from H).budget
  have hn1 : n+1≤2*n := by omega
  have hn2 : n≤n^2 := by nlinarith
  have hwork : perfectWork h ≤ 44*n := by
    have H := perfectWork_bound h
    omega
  have hmul : stageK*2^h*(n+1) ≤ (4*stageK)*n^2 := by
    calc
      stageK*2^h*(n+1) ≤ stageK*(2*n)*(2*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left stageK (Nat.le_of_lt hhi)) hn1
      _ = _ := by ring
  have hmul2 : stripK*perfectWork h ≤ (44*stripK)*n^2 := by
    calc
      _ ≤ stripK*(44*n) := Nat.mul_le_mul_left _ hwork
      _ = (44*stripK)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn2
  have hpad' : 2^h≤2*n^2 := by omega
  have hsmall : 1+1≤2*n^2 := by omega
  unfold totalK
  rw [Nat.add_mul,Nat.add_mul]
  omega
theorem capacity_tree (g : Name) (z h n : Nat) (p : Nat→Nat) (D : DBase)
    (hg : HasGates g D) (hz : ({neg z} : Clause)∈D)
    (hf : ∀ j<2^h,n≤j → ({neg (p j)} : Clause)∈D) :
    Proves D {Upper g z (h+1) (min n (2^h)) (countWord g z h p)} (stripK*perfectWork h) :=
  capacity_tree_of_parent (by
    intro g D hg z q A B a b hz hA hB hl hr
    exact capacity_parent g D hg z q A B a b hz hA hB hl hr) g z h n p D hg hz hf
def verifiedLaws : Laws where
  weak := @singleWeak
  replace := replacePos
  orL := @orLeft
  orR := @orRight
  collapse := collapseRow
  select := selector_tree
  selLeaf := selector_leaf
  cell := cell_update
  increment := increment_row
  advance := advance_lower
  capacity := capacity_tree
  negUnit := neg_unit
  falseGate := false_gate
  contra := unit_contra
def verifiedStageLaws : StageLaws where
  row := row_bundle verifiedLaws
  cells := all_cells verifiedLaws
  increment := increment_row
  advance := advance_lower
  capacity := capacity_tree
  negUnit := neg_unit
  falseGate := false_gate
  contra := unit_contra
theorem quadraticCore_verified : QuadraticCore := finish_core verifiedStageLaws
theorem pairwisePHP_optimal_upper :
    ∃ A : Nat, ∀ n, 0<n → ∃ π : Refutation (pairwisePHP n),
      2*π.resolutionCount ≤ n^3 + A*n^2 :=
  pairwise_upper_of_quadratic_core quadraticCore_verified
theorem pairwisePHP_optimal_leading_coefficient :
    ∃ A : Nat, ∀ n : Nat, 1≤n →
      (∀ π : Refutation (pairwisePHP n), n^3+n^2+2*n ≤ 2*π.resolutionCount) ∧
      (∃ π : Refutation (pairwisePHP n), 2*π.resolutionCount ≤ n^3 + A*n^2) := by
  obtain ⟨A,hA⟩ := pairwisePHP_optimal_upper
  exact ⟨A,fun n hn => ⟨pairwisePHP_optimal_lower n hn, hA n hn⟩⟩
#print axioms collapseRow
#print axioms selector_tree
#print axioms increment_row
#print axioms advance_lower
#print axioms capacity_parent
#print axioms capacity_tree
#print axioms cell_update
#print axioms row_bundle
#print axioms all_cells
#print axioms advance_stage
#print axioms all_stages
#print axioms pad_units
#print axioms finish_core
#print axioms verifiedLaws
#print axioms verifiedStageLaws
#print axioms quadraticCore_verified
#print axioms pairwisePHP_optimal_upper
#print axioms pairwisePHP_optimal_leading_coefficient
end PHPER.Finish
