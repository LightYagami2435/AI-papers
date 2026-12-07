import ChainSinz.Macros
import Mathlib.Tactic.Ring

namespace ChainSinz
set_option maxHeartbeats 1200000
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
abbrev Bit (V : Type) := Literal (Option V)

def Available (db : Array (Clause V)) (xs : List (Bit V)) :=
  Ready db (insert ff xs.toFinset)

theorem Available.keep {a b : Array (Clause V)} {k xs}
    (h : Available a xs) (run : Segment a b k) : Available b xs :=
  ready_keep run h

def substPorts (args : List (Bit V)) (l : Literal Nat) : Bit V :=
  let x := args[l.1-1]?.getD ff
  if l.2 then x else neg x

omit [DecidableEq V] in
private theorem subst_dual (args : List (Bit V)) (l : Literal Nat) :
    substPorts args (neg l) = neg (substPorts args l) := by
  rcases l with ⟨i,b⟩; cases b <;> simp [substPorts, neg]

private theorem shadow_clause (args : List (Bit V)) (xs : List Int) :
    shadow (substPorts args) (clause xs) =
    insert ff ((xs.map fun i => substPorts args (lit i)).toFinset) := by
  unfold shadow clause; congr 1; ext l
  simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩; exact ⟨_,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨_,⟨_,hi,rfl⟩,rfl⟩

theorem usePorts {t : Template} (ok : t.valid = true) (args : List (Bit V))
    (db : Array (Clause V))
    (hs : ∀ c ∈ t.given, Available db (c.map fun i => substPorts args (lit i))) :
    ∃ out, Segment db out t.script.length ∧
      ∀ c ∈ t.exports, Available out (c.map fun i => substPorts args (lit i)) := by
  obtain ⟨out,run,h⟩ := Template.use ok (substPorts args) (subst_dual _) db (by
    intro c hc; rw [shadow_clause]; exact hs c hc)
  exact ⟨out,run,fun c hc => by simpa only [Available,shadow_clause] using h c hc⟩

attribute [local irreducible] Available

theorem cell_step (db : Array (Clause V)) (g u d x l r : Bit V)
    (a : Available db [neg g,neg d,u]) (b : Available db [neg x,d])
    (c : Available db [neg x,neg u]) (h : Available db [neg l,x,r])
    (left : Available db [neg g,l]) :
    ∃ out, Segment db out 4 ∧ Available out [neg g,r] := by
  obtain ⟨out,run,goals⟩ := usePorts rowCell_ok [g,u,d,x,l,r] db (by
    intro C hC
    simp only [rowCell, List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact h
    · exact left)
  exact ⟨out,run,by simpa [substPorts,lit] using goals [-1,6] (by decide)⟩

/-- Compose all columns in the physical row, keeping previously proved lines.
The wire arrays may contain constants or repeated variables. -/
theorem row_segment (db : Array (Clause V)) (g : Bit V) (u d x h : Nat → Bit V)
    (n : Nat) (flat : ∀ j < n, Available db [neg g,neg (d j),u j])
    (pos : ∀ j < n, Available db [neg (x j),d j])
    (anti : ∀ j < n, Available db [neg (x j),neg (u j)])
    (row : ∀ j < n, Available db [neg (h j),x j,h (j+1)])
    (start : Available db [neg g,h 0]) :
    ∃ out, Segment db out (4*n) ∧ Available out [neg g,h n] := by
  induction n with
  | zero => exact ⟨db,.stay _ _,start⟩
  | succ n ih =>
    obtain ⟨mid,prior,atN⟩ := ih (fun j hj => flat _ (by omega)) (fun j hj => pos _ (by omega))
      (fun j hj => anti _ (by omega)) (fun j hj => row _ (by omega))
    obtain ⟨out,one,done⟩ := cell_step mid g _ _ _ _ _
      ((flat n (by omega)).keep prior) ((pos n (by omega)).keep prior)
      ((anti n (by omega)).keep prior) ((row n (by omega)).keep prior) atN
    exact ⟨out,by simpa [Nat.mul_succ] using prior.join one,done⟩

def Link (db : Array (Clause V)) (a b : Bit V) := Available db [neg a,b]

theorem link_self (db : Array (Clause V)) (a : Bit V) : Link db a a := by
  unfold Link Available Ready; left; exact ⟨a,by simp,by simp⟩

theorem link_step (db : Array (Clause V)) {a b c : Bit V} (ab : Link db a b)
    (bc : Link db b c) : ∃ out, Segment db out 1 ∧ Link out a c := by
  obtain ⟨out,run,h⟩ := usePorts transitive_ok [a,b,c] db (by
    intro C hC; simp only [transitive,List.mem_cons,List.not_mem_nil,or_false] at hC
    rcases hC with rfl|rfl
    · exact ab
    · exact bc)
  exact ⟨out,run,by simpa [Link,substPorts,lit] using h [-1,3] (by decide)⟩

/-- A general loop for independent outputs that are all available at the end. -/
theorem batch (db : Array (Clause V)) (n k : Nat) (goal : Nat → List (Bit V))
    (one : ∀ i < n, ∀ mid m, Segment db mid m →
      ∃ out, Segment mid out k ∧ Available out (goal i)) :
    ∃ out, Segment db out (k*n) ∧ ∀ i < n, Available out (goal i) := by
  induction n with
  | zero => exact ⟨db,.stay _ _,by omega⟩
  | succ n ih =>
    obtain ⟨mid,prev,prior⟩ := ih (fun i hi => one i (by omega))
    obtain ⟨out,step,last⟩ := one n (by omega) mid _ prev
    refine ⟨out,by simpa [Nat.mul_succ] using prev.join step,?_⟩
    intro i hi; by_cases eq : i=n
    · simpa [eq] using last
    · exact (prior i (by omega)).keep step

theorem sweep (db : Array (Clause V)) (v : Nat → Bit V) (k : Nat)
    (edges : ∀ i < k, Link db (v i) (v (i+1))) :
    ∃ out, Segment db out k ∧ ∀ i ≤ k, Link out (v 0) (v i) := by
  induction k with
  | zero => exact ⟨db,.stay _ _,fun i hi => by
      have eq : i=0 := by omega
      subst i; exact link_self ..⟩
  | succ k ih =>
    obtain ⟨mid,prev,h⟩ := ih (fun i hi => edges i (by omega))
    obtain ⟨out,step,last⟩ := link_step mid (h k (by omega)) ((edges k (by omega)).keep prev)
    refine ⟨out,prev.join step,?_⟩
    intro i hi; by_cases eq : i=k+1
    · simpa [eq] using last
    · exact (h i (by omega)).keep step

theorem link_contra {db : Array (Clause V)} {a b : Bit V} :
    Link db (neg b) (neg a) ↔ Link db a b := by
  unfold Link Available; rw [neg_neg]
  have eq : [b,neg a].toFinset = [neg a,b].toFinset := by ext l; simp [or_comm]
  rw [eq]

/-- Two midpoint sweeps followed by the aligned compositions. The last aligned link is a sweep output. -/
theorem align (db : Array (Clause V)) (v : Nat → Bit V) (k : Nat)
    (edges : ∀ i < 2*k, Link db (v i) (v (i+1))) :
    ∃ out, Segment db out (3*k) ∧ ∀ i ≤ k, Link out (v i) (v (k+i)) := by
  obtain ⟨m₁,r₁,h₁⟩ := sweep db (fun i => neg (v (k-i))) k (by
    intro i hi; apply link_contra.mpr
    have eq : k-i = k-(i+1)+1 := by omega
    simpa only [eq] using edges (k-(i+1)) (by omega))
  obtain ⟨m₂,r₂,h₂⟩ := sweep m₁ (fun i => v (k+i)) k (by
    intro i hi; exact (edges (k+i) (by omega)).keep r₁)
  obtain ⟨out,r₃,done⟩ := batch m₂ k 1 (fun i => [neg (v i),v (k+i)]) (by
    intro i hi mid cost between
    have h := link_contra.mp (h₁ (k-i) (by omega))
    have idx : k-(k-i)=i := by omega
    simp only [Nat.sub_zero,idx] at h
    have right := h₂ i (by omega)
    exact link_step mid ((h.keep r₂).keep between) (right.keep between))
  refine ⟨out,?_,?_⟩
  · convert (r₁.join r₂).join r₃ using 1; omega
  · intro i hi
    by_cases eq : i=k
    · subst i; exact (h₂ k (by omega)).keep r₃
    · exact done i (by omega)

end ChainSinz
