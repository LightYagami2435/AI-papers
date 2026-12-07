import ChainSinz.Grid
import Mathlib.Tactic.Ring

namespace ChainSinz
open LeanCNF.ResolutionBasics

private def rowFactor (n i : Nat) := if i = 0 ∨ i = n then 2 else 4

private theorem cell_length {n i j : Nat} (hn : 0 < n) (hi : i < n+1) (hj : j < n) :
    (cell n i j).length = rowFactor n i := by
  have nz : n ≠ 0 := Nat.ne_of_gt hn
  have hi' : i ≠ n+1 := by omega
  have hj' : j ≠ n := by omega
  have next0 : i+1 ≠ 0 := by omega
  by_cases top : i = 0 <;> by_cases bottom : i=n <;>
    by_cases left : j=0 <;> by_cases right : j+1=n <;>
    simp [cell,vertical,place,horiz,Wire.atom,Wire.flip,emit,rowFactor,
      hi',hj',top,bottom,left,right,nz] <;> simp_all

private theorem flat_length {α β : Type} {f : α → List β} (l : List α) (a : Nat)
    (h : ∀ i ∈ l, (f i).length = a) :
    (l.flatMap f).length = l.length*a := by
  rw [List.length_flatMap, List.map_eq_replicate_iff.mpr h, List.sum_replicate_nat]

theorem inputs_length (n : Nat) (hn : 0 < n) : (inputs n).length = 4*n^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let rows := fun i => (List.range (k+1)).flatMap (cell (k+1) i)
  have rowlen (i : Nat) (hi : i < k+2) : (rows i).length = (k+1)*rowFactor (k+1) i := by
    simpa [rows] using flat_length (f:=cell (k+1) i) (List.range (k+1)) (rowFactor (k+1) i)
      (fun j hj => cell_length hn hi (List.mem_range.mp hj))
  change ((List.range ((k+1)+1)).flatMap rows).length = _
  rw [List.range_succ, List.flatMap_append, List.length_append]
  rw [List.range_succ_eq_map, List.flatMap_cons,List.length_append,List.flatMap_map]
  have inside : ∀ i ∈ List.range k, (rows (i+1)).length = (k+1)*4 := by
    intro i hi; have bound := List.mem_range.mp hi
    rw [rowlen _ (by omega)]; simp [rowFactor,show i ≠ k by omega]
  rw [flat_length (List.range k) ((k+1)*4) inside]
  simp [rowlen 0 (by omega),rowlen (k+1) (by omega),rowFactor]; ring

end ChainSinz
