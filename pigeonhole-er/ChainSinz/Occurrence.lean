import ChainSinz.GridSize
import ChainSinz.Certificate

namespace ChainSinz
open LeanCNF.ResolutionBasics

inductive Slot | vertical (i j : Nat) | placement (i j : Nat) | horizontal (i j : Nat)
  deriving DecidableEq, Repr

def slotOf (n id : Nat) : Slot :=
  let k := id-1
  if k<n*n then .vertical (k/n+1) (k%n)
  else if k<n*n+(n+1)*n then
    .placement ((k-n*n)/n) ((k-n*n)%n)
  else
    let a := k-(n*n+(n+1)*n)
    .horizontal (a/(n-1)) (a%(n-1)+1)

theorem rect {i m j w : Nat} (hi : i<m) (hj : j<w) : i*w+j < m*w := by
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h; omega

theorem quot {i j n : Nat} (hj : j<n) : (i*n+j)/n = i := by
  rw [Nat.mul_comm i n,Nat.mul_add_div (by omega : 0<n),Nat.div_eq_of_lt hj,Nat.add_zero]

theorem decodeV {n i j : Nat} (hi : 0 < i) (hi' : i ≤ n) (hj : j<n) :
    slotOf n ((i-1)*n+j+1) = .vertical i j := by
  have hb := rect (m:=n) (by omega : i-1<n) hj
  simp [slotOf,hb,quot hj,Nat.mod_eq_of_lt hj,
    Nat.sub_add_cancel hi]

theorem decodeX {n i j : Nat} (hi : i<n+1) (hj : j<n) :
    slotOf n (n*n+i*n+j+1) = .placement i j := by
  have hb := rect hi hj
  have eq : n*n+i*n+j - n*n = i*n+j := by omega
  simp [slotOf, show ¬(n*n+i*n+j<n*n) by omega, show n*n+i*n+j<n*n+(n+1)*n by omega,
    eq,quot hj,Nat.mod_eq_of_lt hj]

theorem decodeH {n i j : Nat} (hj : 0<j) (hj' : j<n) :
    slotOf n (n*n+(n+1)*n+i*(n-1)+j) = .horizontal i j := by
  let b := n*n+(n+1)*n
  have hb : n*n ≤ b := Nat.le_add_right _ _
  have eq : b+i*(n-1)+j-1 = b + (i*(n-1)+(j-1)) := by omega
  have less : j-1 < n-1 := by omega
  change (if b+i*(n-1)+j-1<n*n then _ else if b+i*(n-1)+j-1<b then _ else _) = _
  simp only [if_neg (by omega : ¬ b+i*(n-1)+j-1<n*n),
    if_neg (by omega : ¬ b+i*(n-1)+j-1<b)]
  change Slot.horizontal ((b+i*(n-1)+j-1-b)/(n-1)) ((b+i*(n-1)+j-1-b)%(n-1)+1) = _
  rw [eq,Nat.add_sub_cancel_left]
  simp [quot less,Nat.mod_eq_of_lt less,
    Nat.sub_add_cancel hj]

private def atomOf : Wire → Option Nat
  | .bit _ => none
  | .lit l => some l.1
@[simp] private theorem atom_flip (w : Wire) : atomOf w.flip = atomOf w := by cases w <;> rfl

private theorem hitV {n i j v : Nat} (hi : i ≤ n+1) (hj : j<n)
    (h : atomOf (vertical n i j) = some v) : slotOf n v = .vertical i j := by
  unfold vertical at h; split at h <;> try contradiction
  split at h <;> try contradiction
  simp [Wire.atom,atomOf] at h; subst v; apply decodeV <;> omega

private theorem hitX {n i j v : Nat} (hi : i<n+1) (hj : j<n)
    (h : atomOf (place n i j) = some v) : slotOf n v = .placement i j := by
  simp [place,Wire.atom,atomOf] at h; subst v; exact decodeX hi hj

private theorem hitH {n i j v : Nat} (hj : j ≤ n)
    (h : atomOf (horiz n i j) = some v) : slotOf n v = .horizontal i j := by
  unfold horiz at h; split at h <;> try contradiction
  split at h <;> try contradiction
  simp [Wire.atom,atomOf] at h; subst v; exact decodeH (by omega) (by omega)

private def body (ws : List Wire) := (ws.filterMap Wire.asLit).toFinset
private def occOrder (n i j : Nat) := body [(vertical n i j).flip,vertical n (i+1) j]
private def occPos (n i j : Nat) := body [(place n i j).flip,vertical n (i+1) j]
private def occNeg (n i j : Nat) := body [(place n i j).flip,(vertical n i j).flip]
private def occRow (n i j : Nat) := body [(horiz n i j).flip,place n i j,horiz n i (j+1)]

private def candidates (n : Nat) : Slot → CNF Nat
  | .vertical i j => {occOrder n i j, occOrder n (i-1) j, occNeg n i j, occPos n (i-1) j}
  | .placement i j => {occPos n i j, occNeg n i j, occRow n i j}
  | .horizontal i j => {occRow n i j, occRow n i (j-1)}

private theorem hit {w : List Wire} {C : Clause Nat} {l : Literal Nat}
    (hc : C ∈ emit w) (hl : l ∈ C) : C = body w ∧ ∃ t ∈ w, atomOf t = some l.1 := by
  unfold emit at hc; split at hc
  · simp at hc
  · simp only [List.mem_singleton] at hc; subst C; refine ⟨rfl,?_⟩
    obtain ⟨t,hm,ht⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
    refine ⟨t,hm,?_⟩; cases t with
    | bit => simp [Wire.asLit] at ht
    | lit => simp [Wire.asLit] at ht; subst l; rfl

private theorem in_candidates {n i j : Nat} (hi : i<n+1) (hj : j<n) {C : Clause Nat}
    (hc : C ∈ cell n i j) {l : Literal Nat} (hl : l ∈ C) :
    C ∈ candidates n (slotOf n l.1) := by
  simp only [cell,List.mem_append] at hc
  rcases hc with ((h|h)|h)|h
  all_goals obtain ⟨rfl,t,ht,ha⟩ := hit h hl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  · rcases ht with rfl|rfl <;> try simp only [atom_flip] at ha
    · rw [hitV (by omega) hj ha]; simp [candidates,occOrder]
    · rw [hitV (by omega) hj ha]; simp [candidates,occOrder]
  · rcases ht with rfl|rfl <;> try simp only [atom_flip] at ha
    · rw [hitX hi hj ha]; simp [candidates,occPos]
    · rw [hitV (by omega) hj ha]; simp [candidates,occPos]
  · rcases ht with rfl|rfl <;> try simp only [atom_flip] at ha
    · rw [hitX hi hj ha]; simp [candidates,occNeg]
    · rw [hitV (by omega) hj ha]; simp [candidates,occNeg]
  · rcases ht with rfl|rfl|rfl <;> try simp only [atom_flip] at ha
    · rw [hitH (by omega) ha]; simp [candidates,occRow]
    · rw [hitX hi hj ha]; simp [candidates,occRow]
    · rw [hitH (by omega) ha]; simp [candidates,occRow]

theorem formula_occurrences (n v : Nat) :
    ((formula n).filter fun c => (v,true) ∈ c ∨ (v,false) ∈ c).card ≤ 4 := by
  apply le_trans (Finset.card_le_card (t:=candidates n (slotOf n v)) ?_)
  · cases slotOf n v <;> simp only [candidates]
    · exact Finset.card_le_four
    · exact Finset.card_le_three.trans (by decide)
    · exact Finset.card_le_two.trans (by decide)
  · intro c hc; obtain ⟨mem,lit⟩ := Finset.mem_filter.mp hc
    simp only [formula,inputs,List.mem_toFinset,List.mem_flatMap,List.mem_range] at mem
    obtain ⟨i,hi,j,hj,hc⟩ := mem
    rcases lit with h|h <;> exact in_candidates hi hj hc h

/-- Every original atom uses a valid one-based number in the three banks. -/
theorem input_number {n : Nat} {c : Clause Nat} (hc : c ∈ inputs n) {l : Literal Nat}
    (hl : l ∈ c) : 0 < l.1 ∧ l.1 ≤ base n := by
  simp only [inputs,List.mem_flatMap,List.mem_range] at hc
  obtain ⟨i,hi,j,hj,hc⟩ := hc
  have hV (a : Nat) (ha : a≤n+1) (h : atomOf (vertical n a j) = some l.1) :
      0 < l.1 ∧ l.1 ≤ base n := by
    unfold vertical at h; split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Wire.atom,atomOf,Option.some.injEq] at h
    have b := rect (m:=n) (by omega : a-1<n) hj
    unfold base; omega
  have hX (h : atomOf (place n i j) = some l.1) : 0 < l.1 ∧ l.1 ≤ base n := by
    simp [place,Wire.atom,atomOf] at h
    have b := rect hi hj
    unfold base; omega
  have hH (a : Nat) (ha : a≤n) (h : atomOf (horiz n i a) = some l.1) :
      0 < l.1 ∧ l.1 ≤ base n := by
    unfold horiz at h; split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Wire.atom,atomOf,Option.some.injEq] at h
    have b := rect hi (by omega : a-1 < n-1)
    unfold base; omega
  simp only [cell,List.mem_append] at hc
  rcases hc with ((h|h)|h)|h
  all_goals obtain ⟨_,w,hw,hw₁⟩ := hit h hl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  all_goals rcases hw with rfl|hw
  all_goals try (rcases hw with rfl|rfl)
  all_goals try simp only [atom_flip] at hw₁
  all_goals first | exact hX hw₁ | exact hV _ (by omega) hw₁ | exact hH _ (by omega) hw₁

end ChainSinz
