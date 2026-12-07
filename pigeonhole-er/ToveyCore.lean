import Std

namespace ChainPHP

/-- Count true coordinates below n. -/
def ones (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => ones f n + (if f n then 1 else 0)

theorem ones_le (f : Nat → Bool) : ∀ n, ones f n ≤ n := by
  intro n
  induction n with
  | zero => simp [ones]
  | succ k ih => simp only [ones]; split <;> omega

theorem ones_mono (f g : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → f j = true → g j = true) :
    ones f n ≤ ones g n := by
  induction n with
  | zero => simp [ones]
  | succ k ih =>
    have a := ih (fun j hj => h j (by omega))
    have b := h k (by omega)
    simp only [ones]
    cases hf : f k <;> cases hg : g k <;> simp_all <;> omega

theorem ones_equal_coords (f g : Nat → Bool) (n : Nat)
    (h : ∀ j, j < n → f j = true → g j = true)
    (eq : ones f n = ones g n) :
    ∀ j, j < n → f j = g j := by
  induction n with
  | zero => omega
  | succ k ih =>
    have h' : ∀ j, j < k → f j = true → g j = true := fun j hj => h j (by omega)
    have a := ones_mono f g k h'
    have b := h k (by omega)
    have last : f k = g k := by
      cases hf : f k <;> cases hg : g k <;> simp_all [ones] <;> omega
    have same : ones f k = ones g k := by simpa [ones,last] using eq
    intro j hj
    by_cases e : j = k
    · simpa [e] using last
    · exact ih h' same j (by omega)

theorem rank_cross (w : Nat → Nat) (m : Nat) (last : w m < m) :
    ∃ i, i < m ∧ i ≤ w i ∧ w (i+1) < i+1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases atK : w k < k
    · obtain ⟨i,h₁,h₂,h₃⟩ := ih atK
      exact ⟨i,by omega,h₂,h₃⟩
    · exact ⟨k,by omega,by omega,last⟩

/-- Every falling horizontal chain has at least one placement. -/
theorem row_hit (h x : Nat → Bool) (n : Nat) (start : h 0 = true)
    (stop : h n = false)
    (step : ∀ j, j < n → h j = true → x j = true ∨ h (j+1) = true) :
    ∃ j, j < n ∧ x j = true := by
  induction n with
  | zero => simp_all
  | succ k ih =>
    cases hk : h k with
    | false =>
      obtain ⟨j,hj,hx⟩ := ih hk (fun j hj => step j (by omega))
      exact ⟨j,by omega,hx⟩
    | true =>
      have a := step k (by omega) hk
      exact ⟨k,by omega,by simpa [stop] using a⟩

/-- Semantic contradiction underlying the ER rank construction. -/
theorem grid_unsat (n : Nat) (v x h : Nat → Nat → Bool)
    (ord : ∀ i, i < n+1 → ∀ j, j < n → v i j = true → v (i+1) j = true)
    (place : ∀ i, i < n+1 → ∀ j, j < n → x i j = true →
      v i j = false ∧ v (i+1) j = true)
    (row : ∀ i, i < n+1 → h i 0 = true ∧ h i n = false ∧
      ∀ j, j < n → h i j = true → x i j = true ∨ h i (j+1) = true) : False := by
  let w := fun i => ones (v i) n
  have last : w (n+1) < n+1 := Nat.lt_succ_of_le (ones_le _ _)
  obtain ⟨i,hi,left,right⟩ := rank_cross w (n+1) last
  have mono : w i ≤ w (i+1) := ones_mono _ _ _ (ord i hi)
  have flat := ones_equal_coords _ _ _ (ord i hi) (show w i = w (i+1) by omega)
  obtain ⟨start,stop,step⟩ := row i hi
  obtain ⟨j,hj,hx⟩ := row_hit _ _ _ start stop step
  obtain ⟨top,bot⟩ := place i hi j hj hx
  have e := flat j hj
  simp_all

def Imp (a b : Bool) : Prop := a = true → b = true

theorem ring_eq (a p q b : Bool)
    (h : Imp a p ∧ Imp p q ∧ Imp q b ∧ Imp b a) :
    a = p ∧ p = q ∧ q = b := by
  cases a <;> cases p <;> cases q <;> cases b <;> simp_all [Imp]

/-- Four views of a threshold. At unsplit sites use the same bit at every view. -/
theorem ring_grid_unsat (n : Nat)
    (inc pos neg out x h : Nat → Nat → Bool)
    (rings : ∀ i j, Imp (inc i j) (pos i j) ∧ Imp (pos i j) (neg i j) ∧
      Imp (neg i j) (out i j) ∧ Imp (out i j) (inc i j))
    (ord : ∀ i, i < n+1 → ∀ j, j < n → out i j = true → inc (i+1) j = true)
    (place : ∀ i, i < n+1 → ∀ j, j < n → x i j = true →
      neg i j = false ∧ pos (i+1) j = true)
    (row : ∀ i, i < n+1 → h i 0 = true ∧ h i n = false ∧
      ∀ j, j < n → h i j = true → x i j = true ∨ h i (j+1) = true) : False := by
  have eqs := fun i j => ring_eq _ _ _ _ (rings i j)
  apply grid_unsat n pos x h _ _ row
  · intro i hi j hj hp
    obtain ⟨_,hpq,hqb⟩ := eqs i j
    have incNext := ord i hi j hj (by simpa [← hqb, ← hpq] using hp)
    simpa [(eqs (i+1) j).1] using incNext
  · intro i hi j hj hx
    obtain ⟨hu,hd⟩ := place i hi j hj hx
    exact ⟨(eqs i j).2.1.trans hu, hd⟩

/-- Local binary implications. A transitivity inference resolves on its middle atom. -/
inductive Port | source | posPlacement | a | p | q | b | negPlacement | target
  deriving DecidableEq, Repr
open Port
inductive Native : Port → Port → Prop
  | inc : Native source a
  | pos : Native posPlacement p
  | neg : Native q negPlacement
  | out : Native b target
  | ap : Native a p
  | pq : Native p q
  | qb : Native q b
  | ba : Native b a

inductive Path : Port → Port → Nat → Prop
  | input {u v} : Native u v → Path u v 0
  | resolve {u v w i j} : Path u v i → Path v w j → Path u w (i+j+1)

/-- Four resolutions recover all four local incidences at representative p. -/
theorem transport_four : Path source p 1 ∧ Path posPlacement p 0 ∧
    Path p negPlacement 1 ∧ Path p target 2 := by
  exact ⟨.resolve (.input .inc) (.input .ap), .input .pos,
    .resolve (.input .pq) (.input .neg),
    .resolve (.resolve (.input .pq) (.input .qb)) (.input .out)⟩

end ChainPHP
