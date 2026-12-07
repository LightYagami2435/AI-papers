import ChainSinz.Forward
import ChainSinz.Budget

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization
variable {V : Type} [DecidableEq V]
abbrev Matrix (V : Type) := Nat → Nat → Bit V
def pad (q : Nat) (v : Matrix V) (i j : Nat) := v (min i (q+1)) j
def half (q : Nat) := q/2 + 1

/-- The extension wires for a whole tower. Only the gate clauses, independent
of resolutions, are premises. The invariant q = (current interval count)-1
handles odd heights without allocating a new input for the repeated endpoint. -/
inductive Stages (src : Array (Clause V)) (n : Nat) : Nat → Matrix V → Type
  | last (v) : Stages src n 0 v
  | layer {q v} (live : q ≠ 0) (s : Bit V) (w t : Matrix V)
      (ands : ∀ j < n, ∀ i ≤ half q,
        AndGate src s (pad q v (half q + i) j) (t i j))
      (ors : ∀ j < n, ∀ i ≤ half q,
        OrGate src (pad q v i j) (t i j) (w i j))
      (rest : Stages src n (q/2) w) : Stages src n q v

def Edges (db : Array (Clause V)) (n q : Nat) (v : Matrix V) :=
  ∀ i < q+1, ∀ j < n, Link db (v i j) (v (i+1) j)

namespace Stages
variable {src : Array (Clause V)} {n q : Nat} {v : Matrix V}
def exports (db : Array (Clause V)) : {q : Nat} → {v : Matrix V} → Stages src n q v → Prop
  | _,_,.last v => Edges db n 0 v
  | q,v,.layer _ s w _ _ _ rest =>
    (∀ j < n, ∀ i ≤ half q, Projections db s (pad q v i j) (pad q v (half q+i) j) (w i j))
      ∧ rest.exports db

def cost (n q : Nat) := 12*n*(Budget.heights q).sum+4*n*(Budget.heights q).length

theorem forward_all (st : Stages src n q v) (db : Array (Clause V)) (prev : Segment src db t)
    (raw : Edges db n q v) :
    ∃ out, Segment db out (cost n q) ∧ st.exports out := by
  induction st generalizing db t with
  | last =>
    refine ⟨db,.stay _ _,raw⟩
  | @layer q v live s w t₁ ands ors rest ih =>
    let k := half q
    let P := fun (j : Nat) (m : Array (Clause V)) =>
      (∀ i ≤ k, Projections m s (pad q v i j) (pad q v (k+i) j) (w i j)) ∧
        ∀ i < k, Link m (w i j) (w (i+1) j)
    have keep : ∀ j {a b c}, Segment a b c → P j a → P j b := by
      intro j a b c step h
      exact ⟨fun i hi => (h.1 i hi).keep step,fun i hi => (h.2 i hi).keep step⟩
    obtain ⟨mid,run,done⟩ := gather db n (12*k+4) P keep (by
      intro j hj a m extra
      have prefixRun := prev.join extra
      apply forward_column a (fun i => pad q v i j) (fun i => w i j) (fun i => t₁ i j) s k
      · intro i _
        by_cases hi : i < q+1
        · simpa [pad, Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left (Nat.succ_le_of_lt hi)]
            using (raw i hi j hj).keep extra
        · simp only [pad,Nat.min_eq_right (by omega : q+1 ≤ i),
            Nat.min_eq_right (by omega : q+1 ≤ i+1)]
          exact link_self .. 
      · intro i hi; have g := ands j hj i hi
        exact ⟨g.left.keep prefixRun,g.right.keep prefixRun,g.intro.keep prefixRun⟩
      · intro i hi; have g := ors j hj i hi
        exact ⟨g.left.keep prefixRun,g.right.keep prefixRun,g.elim.keep prefixRun⟩)
    obtain ⟨out,next,hout⟩ := ih mid (prev.join run) (fun i hi j hj => (done j hj).2 i hi)
    refine ⟨out,?_,⟨fun j hj i hi => ((done j hj).1 i hi).keep next,hout⟩⟩
    have budget : (12*k+4)*n+cost n (q/2) = cost n q := by
      have eq : Budget.heights q = (q/2+1)::Budget.heights (q/2) := by rw [Budget.heights,if_neg live]
      unfold cost; rw [eq,List.sum_cons,List.length_cons]
      dsimp [k,half]; ring
    simpa only [budget] using run.join next

end Stages
end ChainSinz
