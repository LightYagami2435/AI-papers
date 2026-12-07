import ChainSinz.Occurrence
import ChainSinz.Size

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics

/-- Each interior threshold keeps the old number for p. Its new a,q,b
numbers are consecutive, in row-major order, above the old namespace. -/
def splits (n : Nat) := (n-2)*n
def bound (n : Nat) := base n+3*splits n
def interior (n i : Nat) := 2≤i ∧ i<n
instance (n i : Nat) : Decidable (interior n i) := inferInstanceAs (Decidable (_ ∧ _))
def p (n i j : Nat) := (i-1)*n+j+1
def x (n i j : Nat) := n*n+i*n+j+1
def copy (n i j offset : Nat) := base n+3*((i-2)*n+j)+offset+1
def port (n i j k : Nat) := if interior n i then copy n i j k else p n i j
abbrev a (n i j : Nat) := port n i j 0
abbrev q (n i j : Nat) := port n i j 1
abbrev b (n i j : Nat) := port n i j 2
def edge (u v : Nat) : Clause Nat := {(u,false),(v,true)}
def exclude (u v : Nat) : Clause Nat := {(u,false),(v,false)}
def rowBody (n i j : Nat) : Clause Nat :=
  ([(horiz n i j).flip,place n i j,horiz n i (j+1)].filterMap Wire.asLit).toFinset

inductive Label
  | ord (i j : Nat) | pos (i j : Nat) | negP (i j : Nat) | row (i j : Nat)
  | ap (i j : Nat) | pq (i j : Nat) | qb (i j : Nat) | ba (i j : Nat)
  deriving DecidableEq, Repr

def body (n : Nat) : Label → Clause Nat
  | .ord i j => edge (b n i j) (a n (i+1) j)
  | .pos i j => edge (x n i j) (p n (i+1) j)
  | .negP i j => exclude (x n i j) (q n i j)
  | .row i j => rowBody n i j
  | .ap i j => edge (a n i j) (p n i j)
  | .pq i j => edge (p n i j) (q n i j)
  | .qb i j => edge (q n i j) (b n i j)
  | .ba i j => edge (b n i j) (a n i j)

def external (n i j : Nat) : List Label :=
  (if 0<i ∧ i<n then [.ord i j] else []) ++
  (if i<n then [.pos i j] else []) ++
  (if 0<i then [.negP i j] else []) ++ [.row i j]

def cellLabels (n : Nat) := (List.range (n+1)).flatMap fun i => (List.range n).flatMap (external n i)
def sites (n : Nat) := (List.range (n-2)).flatMap fun t => (List.range n).map fun j => (t+2,j)
def cycle (ij : Nat × Nat) : List Label := [.ap ij.1 ij.2,.pq ij.1 ij.2,.qb ij.1 ij.2,.ba ij.1 ij.2]
def labels (n : Nat) := cellLabels n ++ (sites n).flatMap cycle
def inputs (n : Nat) := (labels n).map (body n)
def formula (n : Nat) := (inputs n).toFinset

def original (n : Nat) : Label → Clause Nat
  | .ord i j => edge (p n i j) (p n (i+1) j)
  | .negP i j => exclude (x n i j) (p n i j)
  | l => body n l

theorem original_cell {n i j} (hi : i<n+1) (hj : j<n) :
    cell n i j=(external n i j).map (original n) := by
  have npos : 0<n := by omega
  have nonzero : n≠0 := by omega
  have bound : i≠n+1 := by omega
  have jn : j≠n := by omega
  by_cases top : i=0 <;> by_cases bot : i=n <;> by_cases left : j=0 <;> by_cases right : j+1=n
  all_goals simp [external,cell,vertical,horiz,place,emit,Wire.flip,Wire.asLit,Wire.atom,
    body,original,rowBody,edge,exclude,x,p,bound,jn,top,bot,left,right,
    show (0<i)↔i≠0 by omega,show (i<n)↔i≠n by omega]
  all_goals simp_all [original,body,edge,exclude,x,p,neg]

theorem old_inputs (n : Nat) : ChainSinz.inputs n=(cellLabels n).map (original n) := by
  simp only [ChainSinz.inputs,cellLabels,List.map_flatMap]
  apply List.flatMap_congr; intro i hi
  apply List.flatMap_congr; intro j hj
  exact original_cell (List.mem_range.mp hi) (List.mem_range.mp hj)

theorem site_mem {n i j : Nat} : (i,j)∈sites n ↔ interior n i ∧ j<n := by
  simp only [sites,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,interior]
  constructor
  · rintro ⟨t,ht,z,hz,eq₁,eq₂⟩; omega
  · rintro ⟨⟨lo,hi⟩,hj⟩; exact ⟨i-2,by omega,j,hj,by omega,rfl⟩

private theorem flat_length {α β} (xs : List α) (f : α→List β) (k : Nat) (h : ∀ u∈xs,(f u).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  rw [List.length_flatMap,List.map_eq_replicate_iff.mpr h,List.sum_replicate_nat]

@[simp] theorem sites_length (n : Nat) : (sites n).length=splits n := by
  unfold sites splits
  rw [flat_length _ _ n (by simp),List.length_range]

theorem inputs_length (n : Nat) (hn : 0<n) : (inputs n).length=4*n^2+4*splits n := by
  have h := ChainSinz.inputs_length n hn; rw [old_inputs,List.length_map] at h
  simp only [inputs,labels,List.length_map,List.length_append,h]
  rw [flat_length _ cycle 4 (by intro u _; rfl),sites_length,Nat.mul_comm (splits n)]

theorem bound_count (n : Nat) (hn : 0<n) : bound n=3*n^2+n-1+3*splits n := by rw [bound,base_count n hn]

theorem body_width (n : Nat) (l : Label) : (body n l).card≤3 := by
  cases l <;> try exact Finset.card_le_two.trans (by decide)
  next i j => exact (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

theorem formula_width {n c} (hc : c∈formula n) : c.card≤3 := by
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc); exact body_width n l

theorem body_nonempty (n : Nat) (l : Label) : (body n l).Nonempty := by
  cases l <;> try exact ⟨_,Finset.mem_insert_self ..⟩
  next i j => exact ⟨(x n i j,true),by apply List.mem_toFinset.mpr; apply List.mem_filterMap.mpr; exact ⟨place n i j,by simp,rfl⟩⟩

def Legal (n : Nat) : Label → Prop
  | .ord i j => 0<i ∧ i<n ∧ j<n
  | .pos i j => i<n ∧ j<n
  | .negP i j => 0<i ∧ i≤n ∧ j<n
  | .row i j => i≤n ∧ j<n
  | .ap i j | .pq i j | .qb i j | .ba i j => interior n i ∧ j<n

theorem in_labels {n l} : l∈labels n ↔ Legal n l := by
  simp only [labels,List.mem_append,cellLabels,List.mem_flatMap,List.mem_range,external,cycle]
  cases l <;> simp [List.mem_ite_nil_right,site_mem,Legal] <;> grind [interior,site_mem]
end ChainSinz.Tovey
