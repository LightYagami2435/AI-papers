import ChainSinz.Tovey.Incidence
import Mathlib.Order.Interval.Finset.Nat

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics
def variableSet (n : Nat) : Finset Nat := (formula n).biUnion fun c => c.image Prod.fst

private theorem used {n v} (l : Label) (legal : Legal n l) (pol : Bool) (hit : (v,pol)∈body n l) : v∈variableSet n :=
  Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,in_labels.mpr legal,rfl⟩),
    Finset.mem_image.mpr ⟨_,hit,rfl⟩⟩

private theorem used_p {n i j} (lo : 0<i) (hi : i≤n) (hj : j<n) : p n i j∈variableSet n := by
  apply used (.pos (i-1) j) ⟨by omega,hj⟩ true
  simp only [body,edge,show i-1+1=i by omega]; simp
private theorem used_x {n i j} (hi : i≤n) (hj : j<n) : x n i j∈variableSet n := by
  apply used (.row i j) ⟨hi,hj⟩ true
  exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨place n i j,by simp,rfl⟩)
private theorem used_h {n i j} (hi : i≤n) (lo : 0<j) (hj : j<n) : hnum n i j∈variableSet n := by
  apply used (.row i j) ⟨hi,hj⟩ false
  apply List.mem_toFinset.mpr; apply List.mem_filterMap.mpr
  exact ⟨(horiz n i j).flip,by simp,by simp [horiz,show j≠0 by omega,show j≠n by omega,hnum,Wire.flip,Wire.atom,Wire.asLit,neg]⟩
private theorem used_copy {n i j k} (sp : interior n i) (hj : j<n) (hk : k<3) : copy n i j k∈variableSet n := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · apply used (.ap i j) ⟨sp,hj⟩ false; simp [body,edge,a,port,sp]
  · apply used (.qb i j) ⟨sp,hj⟩ false; simp [body,edge,q,port,sp]
  · apply used (.ba i j) ⟨sp,hj⟩ false; simp [body,edge,b,port,sp]

private theorem rectangle {y h w : Nat} (hy : y<h*w) : ∃ i<h, ∃ j<w, y=i*w+j := by
  have hw : 0<w := by by_contra! z; have z0 : w=0 := Nat.le_zero.mp z; rw [z0,Nat.mul_zero] at hy; omega
  exact ⟨y/w,(Nat.div_lt_iff_lt_mul hw).mpr hy,y%w,Nat.mod_lt y hw,by have := Nat.mod_add_div y w; rw [Nat.mul_comm w] at this; omega⟩

theorem variables_eq (n : Nat) : variableSet n=Finset.Icc 1 (bound n) := by
  ext v; constructor
  · intro hv
    obtain ⟨c,hc,inside⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp inside
    exact Finset.mem_Icc.mpr (input_number (List.mem_toFinset.mp hc) hl)
  · intro hv; obtain ⟨lv,hv⟩ := Finset.mem_Icc.mp hv
    by_cases vert : v≤n*n
    · obtain ⟨i,hi,j,hj,eq⟩ := rectangle (show v-1<n*n by omega)
      rw [show v=p n (i+1) j by dsimp [p]; omega]
      exact used_p (by omega) (by omega) hj
    by_cases place : v≤n*n+(n+1)*n
    · obtain ⟨i,hi,j,hj,eq⟩ := rectangle (show v-n*n-1<(n+1)*n by omega)
      rw [show v=x n i j by dsimp [x]; omega]; exact used_x (by omega) hj
    by_cases old : v≤base n
    · obtain ⟨i,hi,j,hj,eq⟩ := rectangle (show v-(n*n+(n+1)*n)-1<(n+1)*(n-1) by unfold base at old; omega)
      rw [show v=hnum n i (j+1) by dsimp [hnum]; omega]; exact used_h (by omega) (by omega) (by omega)
    · have lim : v-base n-1<splits n*3 := by unfold bound at hv; omega
      obtain ⟨site,hs,k,hk,eq⟩ := rectangle lim
      obtain ⟨i,hi,j,hj,loc⟩ := rectangle hs
      rw [show v=copy n (i+2) j k by simp only [copy,Nat.add_sub_cancel]; omega]
      exact used_copy ⟨by omega,by omega⟩ hj hk

theorem variables_card (n : Nat) (hn : 0<n) : (variableSet n).card=3*n^2+n-1+3*splits n := by
  rw [variables_eq,Nat.card_Icc,bound_count n hn]; omega
end ChainSinz.Tovey
