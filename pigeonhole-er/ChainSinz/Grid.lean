import ResolutionBasics
import ToveyCore
import Mathlib.Data.Finset.Card

namespace ChainSinz
open LeanCNF.ResolutionBasics

/-- A literal or a Boolean boundary constant prior to CNF simplification. -/
inductive Wire where
  | bit (b : Bool)
  | lit (l : Literal Nat)
  deriving DecidableEq, Repr

namespace Wire
def atom (v : Nat) : Wire := .lit (v, true)
def flip : Wire → Wire
  | .bit b => .bit (!b)
  | .lit l => .lit (neg l)
def eval (τ : Nat → Bool) : Wire → Bool
  | .bit b => b
  | .lit l => value τ l
@[simp] theorem eval_flip (τ : Nat → Bool) (w : Wire) :
    eval τ w.flip = !eval τ w := by cases w <;> simp [eval, flip]
def asLit : Wire → Option (Literal Nat)
  | .bit _ => none
  | .lit l => some l
end Wire

def emit (ws : List Wire) : List (Clause Nat) :=
  if Wire.bit true ∈ ws then [] else [(ws.filterMap Wire.asLit).toFinset]

theorem emit_spec (τ : Nat → Bool) (ws : List Wire) :
    (∀ C ∈ emit ws, Holds τ C) ↔ ∃ w ∈ ws, w.eval τ = true := by
  by_cases ht : Wire.bit true ∈ ws
  · simp [emit, ht, show ∃ w ∈ ws, w.eval τ = true from ⟨_,ht,rfl⟩]
  · simp only [emit, if_neg ht, List.mem_singleton, forall_eq, Holds, List.mem_toFinset,
      List.mem_filterMap]
    constructor
    · rintro ⟨l, ⟨w,hw,h⟩, hl⟩
      cases w with
      | bit b => simp [Wire.asLit] at h
      | lit a => simp [Wire.asLit] at h; subst l; exact ⟨_,hw,hl⟩
    · rintro ⟨w,hw,h⟩
      cases w with
      | bit b => cases b <;> simp_all [Wire.eval]
      | lit l => exact ⟨l, ⟨_,hw,rfl⟩, h⟩

theorem emit_width {ws : List Wire} {c : Clause Nat} (h : c ∈ emit ws) :
    c.card ≤ ws.length := by
  unfold emit at h
  split at h
  · simp at h
  · simp only [List.mem_singleton] at h; subst c
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

/-- DIMACS variable numbers are one-based and agree with the unsplit generator. -/
def vertical (n i j : Nat) : Wire :=
  if i = 0 then .bit false else if i = n+1 then .bit true
  else Wire.atom ((i-1)*n+j+1)
def place (n i j : Nat) : Wire := Wire.atom (n*n+i*n+j+1)
def horiz (n i j : Nat) : Wire :=
  if j = 0 then .bit true else if j = n then .bit false
  else Wire.atom (n*n+(n+1)*n+i*(n-1)+j)

def cell (n i j : Nat) : List (Clause Nat) :=
  let u := vertical n i j
  let d := vertical n (i+1) j
  let x := place n i j
  emit [u.flip,d] ++ emit [x.flip,d] ++ emit [x.flip,u.flip] ++
    emit [(horiz n i j).flip,x,horiz n i (j+1)]

def inputs (n : Nat) : List (Clause Nat) :=
  (List.range (n+1)).flatMap fun i => (List.range n).flatMap fun j => cell n i j
def formula (n : Nat) : CNF Nat := (inputs n).toFinset

theorem cell_mem {n i j : Nat} (hi : i < n+1) (hj : j < n) {c : Clause Nat}
    (hc : c ∈ cell n i j) : c ∈ formula n := by
  simp only [formula, inputs, List.mem_toFinset, List.mem_flatMap, List.mem_range]
  exact ⟨i,hi,j,hj,hc⟩

theorem formula_width {n : Nat} {c : Clause Nat} (hc : c ∈ formula n) : c.card ≤ 3 := by
  simp only [formula, inputs, List.mem_toFinset, List.mem_flatMap] at hc
  obtain ⟨i,_,j,_,h⟩ := hc
  simp only [cell,List.mem_append] at h
  rcases h with ((h|h)|h)|h <;> have w := emit_width h <;> simp at w <;> omega

/-- This theorem refers to precisely the simplified, numbered input clauses. -/
theorem formula_unsat {n : Nat} (hn : 0 < n) : ¬ Sat (formula n) := by
  rintro ⟨τ,hτ⟩
  have atCell (i j : Nat) (hi : i < n+1) (hj : j < n) :
      (∀ C ∈ cell n i j, Holds τ C) := fun _ hc => hτ _ (cell_mem hi hj hc)
  simp only [cell, List.forall_mem_append, emit_spec, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, Wire.eval_flip, Bool.not_eq_true'] at atCell
  apply ChainPHP.grid_unsat n (fun i j => (vertical n i j).eval τ)
    (fun i j => (place n i j).eval τ) (fun i j => (horiz n i j).eval τ)
  · intro i hi j hj h
    rcases (atCell i j hi hj).1.1.1 with v|v <;> simp_all
  · intro i hi j hj h
    have a := (atCell i j hi hj).1.1.2
    have b := (atCell i j hi hj).1.2
    simp_all
  · intro i hi; refine ⟨by simp [horiz,Wire.eval], by simp [horiz,Nat.ne_of_gt hn,Wire.eval], ?_⟩
    intro j hj hh; have h := (atCell i j hi hj).2; simp_all

end ChainSinz
