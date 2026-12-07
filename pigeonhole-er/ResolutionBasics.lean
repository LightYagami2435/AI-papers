import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-! Resolution and extended resolution over finite sets of signed literals.
An extension table numbers its gates in dependency order. -/
namespace LeanCNF.ResolutionBasics

universe u
variable {V : Type u}

abbrev Literal (V : Type u) := V × Bool
abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

def value (τ : V → Bool) (l : Literal V) : Bool := τ l.1 == l.2
def neg (l : Literal V) : Literal V := (l.1, !l.2)
def Holds (τ : V → Bool) (C : Clause V) : Prop := ∃ l ∈ C, value τ l = true
def Models (τ : V → Bool) (F : CNF V) : Prop := ∀ C ∈ F, Holds τ C
def Sat (F : CNF V) : Prop := ∃ τ, Models τ F

@[simp] theorem value_neg (τ : V → Bool) (l : Literal V) :
    value τ (neg l) = !value τ l := by
  rcases l with ⟨x, b⟩
  cases b <;> cases h : τ x <;> simp [value, neg, h]

variable [DecidableEq V]

def resolvent (A B : Clause V) (x : V) : Clause V :=
  A.erase (x, true) ∪ B.erase (x, false)

theorem resolvent_sound {τ : V → Bool} {A B : Clause V} (x : V)
    (hA : Holds τ A) (hB : Holds τ B) : Holds τ (resolvent A B x) := by
  cases hx : τ x with
  | false =>
    obtain ⟨l, hl, ht⟩ := hA
    have hne : l ≠ (x, true) := by
      rintro rfl
      simp [value, hx] at ht
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩), ht⟩
  | true =>
    obtain ⟨l, hl, ht⟩ := hB
    have hne : l ≠ (x, false) := by
      rintro rfl
      simp [value, hx] at ht
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩), ht⟩

inductive Res (F : CNF V) : Clause V → Prop
  | hyp {C} : C ∈ F → Res F C
  | step {A B x} : Res F A → Res F B → (x, true) ∈ A → (x, false) ∈ B →
      Res F (resolvent A B x)

theorem res_sound {F : CNF V} {C : Clause V} {τ : V → Bool}
    (d : Res F C) (hF : Models τ F) : Holds τ C := by
  induction d with
  | hyp h => exact hF _ h
  | step _ _ _ _ ihA ihB => exact resolvent_sound _ ihA ihB

theorem res_refutation_sound {F : CNF V} (d : Res F ∅) : ¬ Sat F := by
  rintro ⟨τ, hτ⟩
  obtain ⟨l, hl, _⟩ := res_sound d hτ
  exact Finset.notMem_empty l hl

/-- The three wishbone clauses defining the conjunction of two signed literals. -/
def andClauses (p : V) (a b : Literal V) : CNF V :=
  { {(p, false), a}, {(p, false), b}, {(p, true), neg a, neg b} }

theorem andClauses_iff (τ : V → Bool) (p : V) (a b : Literal V) :
    Models τ (andClauses p a b) ↔ τ p = (value τ a && value τ b) := by
  simp only [Models, andClauses, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds, Finset.exists_mem_insert, exists_eq_left, value_neg]
  cases hp : τ p <;> cases ha : value τ a <;> cases hb : value τ b <;>
    simp [value, hp]

abbrev ExtVar (V : Type u) (n : Nat) := V ⊕ Fin n

structure Table (V : Type u) (n : Nat) where
  left : Fin n → Literal (ExtVar V n)
  right : Fin n → Literal (ExtVar V n)
  left_lt : ∀ i j, (left i).1 = .inr j → j < i
  right_lt : ∀ i j, (right i).1 = .inr j → j < i

namespace Table
variable {n : Nat}

def defs (T : Table V n) : CNF (ExtVar V n) :=
  Finset.univ.biUnion fun i => andClauses (.inr i) (T.left i) (T.right i)

theorem models_defs_iff (T : Table V n) (σ : ExtVar V n → Bool) :
    Models σ T.defs ↔
      ∀ i, σ (.inr i) = (value σ (T.left i) && value σ (T.right i)) := by
  constructor
  · intro h i
    apply (andClauses_iff ..).mp
    exact fun C hC => h C (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hC⟩)
  · intro h C hC
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hC
    exact (andClauses_iff ..).mpr (h i) C hi

/-- Evaluate an input using only the already available gate values. -/
private def readVar {i : Fin n} (τ : V → Bool) (earlier : ∀ j < i, Bool) :
    (x : ExtVar V n) → (∀ j, x = .inr j → j < i) → Bool
  | .inl v, _ => τ v
  | .inr j, h => earlier j (h j rfl)

private def gateValue (T : Table V n) (τ : V → Bool) (i : Fin n) : Bool :=
  let earlier := fun j (_ : j < i) => gateValue T τ j
  let a := readVar τ earlier (T.left i).1 (T.left_lt i) == (T.left i).2
  let b := readVar τ earlier (T.right i).1 (T.right_lt i) == (T.right i).2
  a && b
termination_by i.val
decreasing_by exact ‹_ < _›

def extend (T : Table V n) (τ : V → Bool) : ExtVar V n → Bool :=
  Sum.elim τ (gateValue T τ)

omit [DecidableEq V] in
private theorem readVar_extend (T : Table V n) (τ : V → Bool) {i : Fin n}
    (x : ExtVar V n) (hx : ∀ j, x = .inr j → j < i) :
    readVar τ (fun j _ => gateValue T τ j) x hx = T.extend τ x := by
  cases x <;> rfl

theorem extend_models (T : Table V n) (τ : V → Bool) : Models (T.extend τ) T.defs := by
  apply (models_defs_iff ..).mpr
  intro i
  change gateValue T τ i = _
  rw [gateValue]
  rw [readVar_extend, readVar_extend]
  rfl

private theorem gate_agree (T : Table V n) (σ ρ : ExtVar V n → Bool)
    (hbase : ∀ v, σ (.inl v) = ρ (.inl v))
    (hσ : Models σ T.defs) (hρ : Models ρ T.defs) (i : Fin n) :
    σ (.inr i) = ρ (.inr i) := by
  have agree (x : ExtVar V n) (hx : ∀ j, x = .inr j → j < i) : σ x = ρ x := by
    cases x with
    | inl v => exact hbase v
    | inr j => exact gate_agree T σ ρ hbase hσ hρ j
  rw [(models_defs_iff T σ).mp hσ i, (models_defs_iff T ρ).mp hρ i]
  simp only [value, agree _ (T.left_lt i), agree _ (T.right_lt i)]
termination_by i.val
decreasing_by exact hx j rfl

theorem unique_extension (T : Table V n) (τ : V → Bool) :
    ∃! σ : ExtVar V n → Bool, (∀ v, σ (.inl v) = τ v) ∧ Models σ T.defs := by
  refine ⟨T.extend τ, ⟨fun _ => rfl, T.extend_models τ⟩, ?_⟩
  rintro σ ⟨hbase, hσ⟩
  funext x
  cases x with
  | inl v => exact hbase v
  | inr i => exact gate_agree T σ (T.extend τ) hbase hσ (T.extend_models τ) i

end Table

variable {n : Nat}

def liftClause (C : Clause V) : Clause (ExtVar V n) :=
  C.image fun l => (.inl l.1, l.2)

def augment (F : CNF V) (T : Table V n) : CNF (ExtVar V n) :=
  F.image liftClause ∪ T.defs

theorem holds_lift_iff (σ : ExtVar V n → Bool) (C : Clause V) :
    Holds σ (liftClause C) ↔ Holds (fun v => σ (.inl v)) C := by
  simp only [Holds, liftClause, Finset.exists_mem_image]
  rfl

theorem models_augment_iff (F : CNF V) (T : Table V n) (σ : ExtVar V n → Bool) :
    Models σ (augment F T) ↔ Models (fun v => σ (.inl v)) F ∧ Models σ T.defs := by
  simp [Models, augment, holds_lift_iff, or_imp, forall_and]

theorem augment_sat_iff (F : CNF V) (T : Table V n) : Sat (augment F T) ↔ Sat F := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨_, ((models_augment_iff ..).mp hσ).1⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨T.extend τ, (models_augment_iff ..).mpr ⟨hτ, T.extend_models τ⟩⟩

abbrev ER (F : CNF V) (T : Table V n) := Res (augment F T)

/-- An ER derivation of an old-variable clause preserves every base model. -/
theorem er_conservative {F : CNF V} {T : Table V n} {C : Clause V}
    (d : ER F T (liftClause C)) {τ : V → Bool} (hτ : Models τ F) : Holds τ C :=
  (holds_lift_iff (T.extend τ) C).mp <|
    res_sound d ((models_augment_iff ..).mpr ⟨hτ, T.extend_models τ⟩)

theorem er_refutation_sound {F : CNF V} {T : Table V n}
    (d : ER F T ∅) : ¬ Sat F :=
  fun h => res_refutation_sound d ((augment_sat_iff F T).mpr h)

/-! A refutation that uses all three wishbone clauses. The two base variable
names are the elements of `Bool`; their truth values come from an assignment. -/
namespace WishboneExample

private abbrev a : ExtVar Bool 1 := .inl false
private abbrev b : ExtVar Bool 1 := .inl true
private abbrev e : ExtVar Bool 1 := .inr 0

def formula : CNF Bool :=
  { {(false, true)}, {(true, true)}, {(false, false), (true, false)} }

def table : Table Bool 1 where
  left _ := (a, true)
  right _ := (b, true)
  left_lt := by intros; contradiction
  right_lt := by intros; contradiction

private abbrev Derives := ER formula table

/-- Name the intended result of a resolution step and check it by equality. -/
private theorem stepTo {A B C} (p : ExtVar Bool 1) (hA : Derives A) (hB : Derives B)
    (hpos : (p, true) ∈ A) (hneg : (p, false) ∈ B) (hC : resolvent A B p = C) :
    Derives C :=
  hC ▸ Res.step hA hB hpos hneg

theorem refutation : ER formula table ∅ := by
  have ha : Derives {(a, true)} := .hyp (by decide)
  have hb : Derives {(b, true)} := .hyp (by decide)
  have hn : Derives {(a, false), (b, false)} := .hyp (by decide)
  have h₁ : Derives {(e, false), (a, true)} := .hyp (by decide)
  have h₂ : Derives {(e, false), (b, true)} := .hyp (by decide)
  have h₃ : Derives {(e, true), (a, false), (b, false)} := .hyp (by decide)
  -- The two positive unit clauses force e.
  have hbToE : Derives {(b, false), (e, true)} :=
    stepTo a ha h₃ (by decide) (by decide) (by decide)
  have he : Derives {(e, true)} := stepTo b hb hbToE (by decide) (by decide) (by decide)
  -- The old negative clause forces the opposite value.
  have hbToNegE : Derives {(b, false), (e, false)} :=
    stepTo a h₁ hn (by decide) (by decide) (by decide)
  have hne : Derives {(e, false)} :=
    stepTo b h₂ hbToNegE (by decide) (by decide) (by decide)
  exact stepTo e he hne (by decide) (by decide) (by decide)

end WishboneExample
end LeanCNF.ResolutionBasics
