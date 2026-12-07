import ChainSinz.Wiring

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section

private theorem false_left (b : Raw) : simple ff b = some ff := rfl
private theorem false_right (a : Raw) : simple a ff = some ff := by rcases a with ⟨_|i,p⟩ <;> cases p <;> rfl
private theorem true_true : simple (neg (ff : Raw)) (neg ff) = some (neg ff) := rfl

private theorem meet_zero {n G a b} (h : eval n G a=ff ∨ eval n G b=ff) : eval n G (a.meet b)=ff := by
  rw [eval]; split
  · rcases h with ha|hb
    · rw [ha,false_left]; rfl
    · rw [hb,false_right]; rfl
  · rfl

private theorem join_zero {n G a b} (key : joinKey a b∈G) (ha : eval n G a=ff) (hb : eval n G b=ff) :
    eval n G (a.join b)=ff := by
  change neg (eval n G (a.inv.meet b.inv))=ff
  change a.inv.meet b.inv∈G at key
  rw [eval,dif_pos key]; change neg ((simple (neg (eval n G a)) (neg (eval n G b))).getD _)=ff
  rw [ha,hb,true_true]; rfl

def TailZero (n : Nat) (G : Requests) (v : Vec) (live w : Nat) :=
  ∀ i, live≤i → i<w → eval n G (v i)=ff

theorem merge_zero (n d : Nat) (G : Requests) (a b : Vec) (p q : Nat) (hp : p≤width d) (hq : q≤width d)
    (ok : (merge d a b).need ⊆ G) (za : TailZero n G a p (width d)) (zb : TailZero n G b q (width d)) :
    TailZero n G (merge d a b).out (p+q) (2*width d) := by
  induction d generalizing a b p q with
  | zero =>
    rw [width_zero] at hp hq
    intro i lo hi; rw [width_zero] at hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · apply join_zero (ok (by simp [merge,cmp0,cmpKeys,joinKey])); exact za 0 (by omega) (by decide); exact zb 0 (by omega) (by decide)
    · apply meet_zero
      by_cases z : p=0
      · exact Or.inl (za 0 (by omega) (by decide))
      · exact Or.inr (zb 0 (by omega) (by decide))
  | succ d ih =>
    let ev := fun (v : Vec) (j : Nat) => v (2*j)
    let od := fun (v : Vec) (j : Nat) => v (2*j+1)
    let e := merge d (ev a) (ev b)
    let o := merge d (od a) (od b)
    have w := width_succ d
    have e0 := ih (ev a) (ev b) ((p+1)/2) ((q+1)/2) (by omega) (by omega)
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans ok))
      (fun i l h => za (2*i) (by omega) (by omega)) (fun i l h => zb (2*i) (by omega) (by omega))
    have o0 := ih (od a) (od b) (p/2) (q/2) (by omega) (by omega)
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans ok))
      (fun i l h => za (2*i+1) (by omega) (by omega)) (fun i l h => zb (2*i+1) (by omega) (by omega))
    have ez (j : Nat) (hj : (p+1)/2+(q+1)/2≤j) (bound : j≤width (d+1)) : eval n G (e.out j)=ff := by
      by_cases eq : j=width (d+1)
      · change eval n G ((merge d _ _).out j)=ff
        rw [eq,w,merge_stop]; rfl
      · exact e0 j hj (by omega)
    have oz (j : Nat) (hj : p/2+q/2≤j) (bound : j<width (d+1)) := o0 j hj (by omega)
    intro i lo hi
    let j := i/2
    have jh : j<width (d+1) := by dsimp [j]; omega
    change eval n G ((weave (width (d+1)) e.out o.out).out i)=ff
    by_cases parity : i%2=0
    · rw [show i=2*j by dsimp [j]; omega,weave_even (width_pos _) jh]
      by_cases z : j=0
      · rw [if_pos z]; apply ez <;> dsimp [j] at z <;> omega
      · rw [if_neg z]; apply meet_zero
        by_cases enough : (p+1)/2+(q+1)/2≤j
        · exact Or.inl (ez _ enough (by omega))
        · right; apply oz <;> dsimp [j] at * <;> omega
    · rw [show i=2*j+1 by dsimp [j]; omega,weave_odd (width_pos _) jh]
      by_cases last : j=width (d+1)-1
      · rw [if_pos last]; apply oz <;> dsimp [j] at * <;> omega
      · rw [if_neg last]
        apply join_zero
        · apply ok; apply Finset.mem_union_right
          apply (tab_sub (show j<width (d+1)-1 by omega) _)
          simp [cmpKeys,joinKey,e,o,ev,od]
        · apply ez <;> dsimp [j] at * <;> omega
        · apply oz <;> dsimp [j] at * <;> omega

theorem sorter_zero (n d : Nat) (G : Requests) (a : Vec) (p : Nat) (hp : p≤width d)
    (ok : (sorter d a).need ⊆ G) (zero : TailZero n G a p (width d)) :
    TailZero n G (sorter d a).out p (width d) := by
  induction d generalizing a p with
  | zero => exact zero
  | succ d ih =>
    have eq := width_succ d
    let b := fun i => a (width d+i)
    have l := ih a (min p (width d)) (by omega) (Finset.subset_union_left.trans (Finset.subset_union_left.trans ok))
      (fun i lo hi => zero i (by omega) (by omega))
    have r := ih b (p-width d) (by omega) (Finset.subset_union_right.trans (Finset.subset_union_left.trans ok))
      (fun i lo hi => zero _ (by omega) (by omega))
    have z := merge_zero n d G (sorter d a).out (sorter d b).out (min p (width d)) (p-width d)
      (by omega) (by omega) (Finset.subset_union_right.trans ok) l r
    rw [show min p (width d)+(p-width d)=p by omega,← eq] at z; exact z

end
end ChainSinz.Bank
