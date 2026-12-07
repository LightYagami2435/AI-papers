import ChainSinz.Stages
import ChainSinz.Certificate

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization

abbrev Seed {k : Nat} (n : Nat) (t : Table Nat k) := axiomsFor (inputs n) t

def wireBit (k : Nat) : Wire → Bit (ExtVar Nat k)
  | .bit false => ff
  | .bit true => neg ff
  | .lit l => real (.inl l.1,l.2)

@[simp] theorem wireBit_flip {k : Nat} (w : Wire) : wireBit k w.flip = neg (wireBit k w) := by
  cases w with
  | bit b => cases b <;> rfl
  | lit l => rfl

theorem available_input {n k : Nat} (t : Table Nat k) (ws : List Wire)
    (present : ∀ c ∈ emit ws, c ∈ inputs n) : Available (Seed n t) (ws.map (wireBit k)) := by
  by_cases tr : Wire.bit true ∈ ws
  · left; refine ⟨ff,by simp,?_⟩
    apply Finset.mem_insert_of_mem
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,tr,rfl⟩)
  · let c := (ws.filterMap Wire.asLit).toFinset
    have hc : c ∈ inputs n := present c (by simp [emit,tr,c])
    right; refine ⟨liftClause c,?_,?_⟩
    · apply List.mem_toArray.mpr
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hc,rfl⟩)
    · intro x hx
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
      apply Finset.mem_insert_of_mem
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨w,hw,?_⟩
      cases w with
      | bit => simp [Wire.asLit] at eq
      | lit y => simp [Wire.asLit] at eq; subst l; rfl

def physical (n k : Nat) : Matrix (ExtVar Nat k) := fun i j => wireBit k (vertical n i j)

private theorem cell_sources {n k i j : Nat} (t : Table Nat k) (hi : i<n+1) (hj : j<n) :
    let u := physical n k i j
    let d := physical n k (i+1) j
    let x := wireBit k (place n i j)
    let h := fun b => wireBit k (horiz n i b)
    let db := Seed n t
    Link db u d ∧ Available db [neg x,d] ∧ Available db [neg x,neg u] ∧
      Available db [neg (h j),x,h (j+1)] := by
  have mem : ∀ c ∈ cell n i j, c ∈ inputs n := fun _ hc => List.mem_toFinset.mp (cell_mem hi hj hc)
  simp only [cell,List.forall_mem_append] at mem
  exact ⟨by simpa [Link,physical] using available_input t _ mem.1.1.1,
    by simpa [physical] using available_input t _ mem.1.1.2,
    by simpa [physical] using available_input t _ mem.1.2,
    by simpa using available_input t _ mem.2⟩

theorem input_edges {n k : Nat} (t : Table Nat k) :
    Edges (Seed n t) n n (physical n k) := fun _ hi _ hj => (cell_sources t hi hj).1

def physicalLeaf {n k i : Nat} (t : Table Nat k) (hn : 0<n) (hi : i<n+1)
    {src : Array (Clause (ExtVar Nat k))} {m : Nat} (prior : Segment (Seed n t) src m)
    (trail : List (Bit (ExtVar Nat k))) (g : Bit (ExtVar Nat k)) :
    ReturnTree src n trail g (physical n k i) (physical n k (i+1)) :=
  .row (fun j => wireBit k (place n i j)) (fun j => wireBit k (horiz n i j))
    (by simp [horiz,wireBit]) (by simp [horiz,wireBit,Nat.ne_of_gt hn])
    (fun j hj => ((cell_sources t hi hj).2.1).keep prior)
    (fun j hj => ((cell_sources t hi hj).2.2.1).keep prior)
    (fun j hj => ((cell_sources t hi hj).2.2.2).keep prior)

end ChainSinz
