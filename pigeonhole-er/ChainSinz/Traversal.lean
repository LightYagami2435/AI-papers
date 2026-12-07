import ChainSinz.Dense

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1200000

/-- A conjunction in the specialized vocabulary. -/
structure AndGate (d : Array (Clause V)) (a b z : Bit V) : Prop where
  left : Available d [neg z,a]
  right : Available d [neg z,b]
  intro : Available d [z,neg a,neg b]

/-- The guarded flatness assertion transported down the rank tree. -/
def Flat (d : Array (Clause V)) (g u v : Bit V) := Available d [neg g,neg v,u]

private theorem left_one (db : Array (Clause V)) {g u d h s a b : Bit V}
    (p : Flat db g u d) (hG : Available db [neg h,g]) (hs : Available db [neg h,neg s])
    (ua : Available db [neg u,a,s]) (bd : Link db b d) :
    ∃ out, Segment db out 4 ∧ Flat out h a b := by
  obtain ⟨out,run,goals⟩ := usePorts firstChild_ok [g,u,d,h,s,a,b] db (by
    intro C hc; simp only [firstChild,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact p
    · exact hG
    · exact hs
    · exact ua
    · exact bd)
  exact ⟨out,run,by simpa [Flat,substPorts,lit] using goals [-4,-7,6] (by decide)⟩

private theorem right_one (db : Array (Clause V)) {g u d s a b : Bit V}
    (p : Flat db g u d) (gs : Link db g s) (bd : Available db [neg s,neg b,d])
    (ua : Link db u a) : ∃ out, Segment db out 3 ∧ Flat out g a b := by
  obtain ⟨out,run,goals⟩ := usePorts survivor_ok [g,u,d,ff,s,a,b] db (by
    intro C hc; simp only [survivor,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact p
    · exact gs
    · exact bd
    · exact ua)
  exact ⟨out,run,by simpa [Flat,substPorts,lit] using goals [-1,-7,6] (by decide)⟩

private theorem switch_side (db : Array (Clause V)) {g h s : Bit V}
    (pr : Available db [h,neg g,s]) (dead : Available db [neg h]) :
    ∃ out, Segment db out 1 ∧ Link out g s := by
  obtain ⟨out,run,goals⟩ := usePorts discharge_ok [g,ff,ff,h,s] db (by
    intro C hc; simp only [discharge,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact pr
    · exact dead)
  exact ⟨out,run,by simpa [Link,substPorts,lit] using goals [-1,5] (by decide)⟩

private theorem at_true (db : Array (Clause V)) (g : Bit V) :
    Available db [neg g,neg ff] := by
  left; exact ⟨ff,by simp,by simp⟩
private theorem at_false (db : Array (Clause V)) (g : Bit V)
    (h : Available db [neg g,ff]) : Available db [neg g] := by
  unfold Available at *
  have eq : insert ff [neg g,ff].toFinset = insert ff [neg g].toFinset := by ext l; simp; tauto
  rwa [eq] at h

abbrev Boundary (V : Type) := Nat → Bit V

/-- The tree records only the upstream premises. The two children have different
guards: the right child retains the parent guard. Padding and real leaves are distinct. -/
def Trail (d : Array (Clause V)) (g : Bit V) (trail : List (Bit V)) :=
  ∀ x ∈ trail, Link d g x

private theorem passTrail (db : Array (Clause V)) {g l : Bit V} (trail : List (Bit V))
    (parent : Link db l g) (old : Trail db g trail) :
    ∃ out, Segment db out trail.length ∧ Trail out l trail := by
  induction trail with
  | nil => exact ⟨db,.stay _ _,by simp [Trail]⟩
  | cons x xs ih =>
    obtain ⟨mid,run,tail⟩ := ih (fun y hy => old y (by simp [hy]))
    obtain ⟨out,step,head⟩ := link_step mid (parent.keep run) ((old x (by simp)).keep run)
    refine ⟨out,run.join step,?_⟩
    intro y hy; rcases List.mem_cons.mp hy with rfl|h
    · exact head
    · exact (tail y h).keep step

inductive ReturnTree (src : Array (Clause V)) (n : Nat) :
    List (Bit V) → Bit V → Boundary V → Boundary V → Type
  | padding {trail g u d} (cost : Nat)
      (reject : ∀ db k, Segment src db k → Trail db g trail →
        ∃ out, Segment db out cost ∧ Available out [neg g]) : ReturnTree src n trail g u d
  | row {trail g u d} (x h : Boundary V) (start : h 0 = neg ff) (stop : h n = ff)
      (pos : ∀ j < n, Available src [neg (x j),d j])
      (anti : ∀ j < n, Available src [neg (x j),neg (u j)])
      (advance : ∀ j < n, Available src [neg (h j),x j,h (j+1)]) :
      ReturnTree src n trail g u d
  | fork {trail g u d} (s l : Bit V) (a b c e : Boundary V)
      (gate : AndGate src g (neg s) l)
      (u0 : ∀ j < n, Available src [neg (u j),a j,s])
      (d0 : ∀ j < n, Link src (b j) (d j))
      (u1 : ∀ j < n, Link src (u j) (c j))
      (d1 : ∀ j < n, Available src [neg s,neg (e j),d j])
      (first : ReturnTree src n (neg s :: trail) l a b) (second : ReturnTree src n (s :: trail) g c e) :
      ReturnTree src n trail g u d

namespace ReturnTree
variable {src : Array (Clause V)} {n : Nat} {trail : List (Bit V)} {g : Bit V} {u d : Boundary V}

def realLeaves : {trail : List (Bit V)} → {g : Bit V} → {u d : Boundary V} → ReturnTree src n trail g u d → Nat
  | _,_,_,_,.padding .. => 0
  | _,_,_,_,.row .. => 1
  | _,_,_,_,.fork _ _ _ _ _ _ _ _ _ _ _ a b => a.realLeaves+b.realLeaves

def forks : {trail : List (Bit V)} → {g : Bit V} → {u d : Boundary V} → ReturnTree src n trail g u d → Nat
  | _,_,_,_,.padding .. | _,_,_,_,.row .. => 0
  | _,_,_,_,.fork _ _ _ _ _ _ _ _ _ _ _ a b => a.forks+b.forks+1

def overhead : {trail : List (Bit V)} → {g : Bit V} → {u d : Boundary V} →
    ReturnTree src n trail g u d → Nat
  | _,_,_,_,.padding cost _ => cost
  | _,_,_,_,.row .. => 0
  | tr,_,_,_,.fork _ _ _ _ _ _ _ _ _ _ _ a b => tr.length+1+a.overhead+b.overhead

/-- Uniform construction of a strict resolution DAG for the entire return
traversal after its upstream clauses have been supplied. The switch costs one
resolution per fork, shared across every column. -/
theorem close (tree : ReturnTree src n trail g u d)
    (db : Array (Clause V)) (prior : Segment src db k)
    (flat : ∀ j < n, Flat db g (u j) (d j)) (held : Trail db g trail) :
    ∃ out, Segment db out (4*n*tree.realLeaves + 7*n*tree.forks + tree.overhead) ∧
      Available out [neg g] := by
  induction tree generalizing db k with
  | padding cost reject => simpa [realLeaves,forks,overhead] using reject db k prior held
  | @row tr g u d x h start stop pos anti adv =>
    obtain ⟨out,run,done⟩ := row_segment db g u d x h n flat
      (fun j hj => (pos j hj).keep prior) (fun j hj => (anti j hj).keep prior)
      (fun j hj => (adv j hj).keep prior) (by rw [start]; exact at_true ..)
    rw [stop] at done
    exact ⟨out,by simpa [realLeaves,forks,overhead] using run,at_false _ _ done⟩
  | @fork tr g u d s l a b c e gate u0 d0 u1 d1 first second ihA ihB =>
    obtain ⟨m₁,r₁,f₁⟩ := batch db n 4 (fun j => [neg l,neg (b j),a j]) (by
      intro j hj mid m run
      exact left_one mid ((flat j hj).keep run) (gate.left.keep (prior.join run))
        (gate.right.keep (prior.join run)) ((u0 j hj).keep (prior.join run))
        ((d0 j hj).keep (prior.join run)))
    obtain ⟨mₐ,rₐ,trA⟩ := passTrail m₁ tr (gate.left.keep (prior.join r₁))
      (fun x hx => (held x hx).keep r₁)
    have pathA : Trail mₐ l (neg s :: tr) := by
      intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact gate.right.keep ((prior.join r₁).join rₐ)
      · exact trA x hx
    let beforeLeft := r₁.join rₐ
    obtain ⟨m₂,r₂,dead⟩ := ihA mₐ (prior.join beforeLeft) (fun j hj => (f₁ j hj).keep rₐ) pathA
    have gl : Available m₂ [l,neg g,s] := by
      simpa only [neg_neg] using gate.intro.keep ((prior.join beforeLeft).join r₂)
    obtain ⟨m₃,r₃,sw⟩ := switch_side m₂ gl dead
    let leftDone := (beforeLeft.join r₂).join r₃
    obtain ⟨m₄,r₄,f₄⟩ := batch m₃ n 3 (fun j => [neg g,neg (e j),c j]) (by
      intro j hj mid m run
      exact right_one mid ((flat j hj).keep (leftDone.join run)) (sw.keep run)
        ((d1 j hj).keep ((prior.join leftDone).join run))
        ((u1 j hj).keep ((prior.join leftDone).join run)))
    have pathB : Trail m₄ g (s :: tr) := by
      intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact sw.keep r₄
      · exact (held x hx).keep (leftDone.join r₄)
    obtain ⟨out,r₅,done⟩ := ihB m₄ ((prior.join leftDone).join r₄) f₄ pathB
    refine ⟨out,?_,done⟩
    convert (leftDone.join r₄).join r₅ using 1; simp only [realLeaves,forks,overhead]; ring

end ReturnTree
end ChainSinz
