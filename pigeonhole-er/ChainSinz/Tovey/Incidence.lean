import ChainSinz.Tovey.Input

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics
inductive Family | old (s : Slot) | extra (i j k : Nat)
  deriving DecidableEq

def loc (n v : Nat) : Family :=
  if v≤base n then .old (slotOf n v) else
    let z := v-base n-1
    .extra ((z/3)/n+2) ((z/3)%n) (z%3)

theorem p_bounds {n i j} (lo : 0<i) (hi : i≤n) (hj : j<n) : 0<p n i j ∧ p n i j≤base n := by
  have := rect (m:=n) (by omega : i-1<n) hj; dsimp [p,base]; omega
theorem x_bounds {n i j} (hi : i≤n) (hj : j<n) : 0<x n i j ∧ x n i j≤base n := by
  have := rect (m:=n+1) (by omega : i<n+1) hj; dsimp [x,base]; omega
def hnum (n i j : Nat) := n*n+(n+1)*n+i*(n-1)+j
theorem h_bounds {n i j} (hi : i≤n) (lo : 0<j) (hj : j<n) : 0<hnum n i j ∧ hnum n i j≤base n := by
  have := rect (m:=n+1) (by omega : i<n+1) (by omega : j-1<n-1)
  dsimp [hnum,base]; omega
theorem copy_bounds {n i j k} (sp : interior n i) (hj : j<n) (hk : k<3) :
    base n<copy n i j k ∧ copy n i j k≤bound n := by
  rcases sp with ⟨lo,hi⟩
  have := rect (m:=n-2) (by omega : i-2<n-2) hj; dsimp [copy,bound,splits]; omega

theorem loc_p {n i j} (lo : 0<i) (hi : i≤n) (hj : j<n) :
    loc n (p n i j)=.old (.vertical i j) := by
  rw [loc,if_pos (p_bounds lo hi hj).2]; exact congrArg Family.old (decodeV lo hi hj)
theorem loc_x {n i j} (hi : i≤n) (hj : j<n) : loc n (x n i j)=.old (.placement i j) := by
  rw [loc,if_pos (x_bounds hi hj).2]; exact congrArg Family.old (decodeX (show i<n+1 by omega) hj)
theorem loc_h {n i j} (hi : i≤n) (lo : 0<j) (hj : j<n) : loc n (hnum n i j)=.old (.horizontal i j) := by
  rw [loc,if_pos (h_bounds hi lo hj).2]; exact congrArg Family.old (decodeH lo hj)
theorem loc_copy {n i j k} (sp : interior n i) (hj : j<n) (hk : k<3) :
    loc n (copy n i j k)=.extra i j k := by
  have lt := (copy_bounds sp hj hk).1
  rw [loc,if_neg (Nat.not_le.mpr lt)]
  let site := (i-2)*n+j
  have eq : copy n i j k-base n-1=3*site+k := by dsimp [copy,site]; omega
  have div : (3*site+k)/3=site := by omega
  have rem : (3*site+k)%3=k := by omega
  have lo := sp.1
  simp only [eq,div,rem,site,quot hj,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj,show i-2+2=i by omega]

def incident (n : Nat) : Family → Finset Label
  | .old (.vertical i j) =>
    if interior n i then {.pos (i-1) j,.ap i j,.pq i j}
    else {.pos (i-1) j,.negP i j, if i=1 then .ord i j else .ord (i-1) j}
  | .old (.placement i j) => {.pos i j,.negP i j,.row i j}
  | .old (.horizontal i j) => {.row i j,.row i (j-1)}
  | .extra i j k =>
    if k=0 then {.ord (i-1) j,.ap i j,.ba i j} else if k=1 then {.negP i j,.pq i j,.qb i j}
    else {.ord i j,.qb i j,.ba i j}

theorem incident_card (n : Nat) (f : Family) : (incident n f).card≤3 := by
  cases f with
  | old s => cases s <;> simp only [incident] <;> (try split_ifs) <;> first | exact Finset.card_le_three | exact Finset.card_le_two.trans (by decide)
  | extra => simp only [incident]; split_ifs <;> exact Finset.card_le_three

def ValidId (n v : Nat) := 0<v ∧ v≤bound n

private theorem vport {n i j k} (lo : 0<i) (hi : i≤n) (hj : j<n) (hk : k<3) :
    loc n (port n i j k)=(if interior n i then .extra i j k else .old (.vertical i j)) ∧
    ValidId n (port n i j k) := by
  by_cases sp : interior n i
  · have hb := copy_bounds sp hj hk; simp only [port,if_pos sp,loc_copy sp hj hk,true_and]; exact ⟨by omega,hb.2⟩
  · have hb := p_bounds lo hi hj; simp only [port,if_neg sp,loc_p lo hi hj,true_and]; exact ⟨hb.1,hb.2.trans (Nat.le_add_right ..)⟩

private theorem row_hit {n i j} (hi : i≤n) (hj : j<n) {l : Literal Nat} (hl : l∈rowBody n i j) :
    Label.row i j∈incident n (loc n l.1) ∧ ValidId n l.1 := by
  obtain ⟨w,hw,ew⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  have horizontal (k : Nat) (lo : 0<k) (hk : k<n) (adj : k=j ∨ k=j+1) (eq : l.1=hnum n i k) :
      Label.row i j∈incident n (loc n l.1) ∧ ValidId n l.1 := by
    rw [eq,loc_h hi lo hk]
    have hb := h_bounds hi lo hk
    refine ⟨?_,hb.1,hb.2.trans (Nat.le_add_right ..)⟩
    rcases adj with rfl|rfl <;> simp [incident]
  rcases hw with rfl|rfl|rfl
  · by_cases z : j=0
    · simp [horiz,z,Wire.flip,Wire.asLit] at ew
    · simp [horiz,z,show j≠n by omega,Wire.atom,Wire.flip,Wire.asLit] at ew
      exact horizontal j (by omega) hj (.inl rfl) (by rw [← ew]; rfl)
  · simp [place,Wire.atom,Wire.asLit] at ew; subst l
    change Label.row i j∈incident n (loc n (x n i j)) ∧ _
    rw [loc_x hi hj]; exact ⟨by simp [incident],(x_bounds hi hj).1,(x_bounds hi hj).2.trans (Nat.le_add_right ..)⟩
  · by_cases e : j+1=n
    · simp [horiz,e,show n≠0 by omega,Wire.asLit] at ew
    · simp [horiz,e,Wire.atom,Wire.asLit] at ew
      exact horizontal (j+1) (by omega) (by omega) (.inr rfl) (by rw [← ew]; rfl)

private theorem label_hit {n z l} (ok : Legal n z) (mem : l∈body n z) :
    z∈incident n (loc n l.1) ∧ ValidId n l.1 := by
  have pp (i j : Nat) (lo : 0<i) (hi : i≤n) (hj : j<n) :
      loc n (p n i j)=.old (.vertical i j) ∧ ValidId n (p n i j) :=
    ⟨loc_p lo hi hj,(p_bounds lo hi hj).1,(p_bounds lo hi hj).2.trans (Nat.le_add_right ..)⟩
  have xx (i j : Nat) (hi : i≤n) (hj : j<n) :
      loc n (x n i j)=.old (.placement i j) ∧ ValidId n (x n i j) :=
    ⟨loc_x hi hj,(x_bounds hi hj).1,(x_bounds hi hj).2.trans (Nat.le_add_right ..)⟩
  cases z with
  | row i j => exact row_hit ok.1 ok.2 mem
  | ord i j =>
    obtain ⟨lo,hi,hj⟩ := ok
    have src := vport (n:=n) (k:=2) lo (by omega : i≤n) hj (by decide)
    have dst := vport (n:=n) (k:=0) (by omega : 0<i+1) (by omega : i+1≤n) hj (by decide)
    simp only [body,edge,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · refine ⟨?_,src.2⟩; rw [src.1]; by_cases sp : interior n i
      · simp [sp,incident]
      · have e : i=1 := by dsimp [interior] at sp; omega
        subst i; simp [interior,incident]
    · refine ⟨?_,dst.2⟩; rw [dst.1]; by_cases sp : interior n (i+1) <;> simp [sp,incident,show i≠0 by omega]
  | pos i j =>
    obtain ⟨hi,hj⟩ := ok; have src := xx i j (by omega) hj; have dst := pp (i+1) j (by omega) (by omega) hj
    simp only [body,edge,Finset.mem_insert,Finset.mem_singleton] at mem; rcases mem with rfl|rfl
    · exact ⟨by rw [src.1]; simp [incident],src.2⟩
    · refine ⟨?_,dst.2⟩; rw [dst.1]; simp [incident]; split <;> simp
  | negP i j =>
    obtain ⟨lo,hi,hj⟩ := ok; have src := xx i j hi hj; have dst := vport (k:=1) lo hi hj (by decide)
    simp only [body,exclude,Finset.mem_insert,Finset.mem_singleton] at mem; rcases mem with rfl|rfl
    · exact ⟨by rw [src.1]; simp [incident],src.2⟩
    · refine ⟨?_,dst.2⟩; rw [dst.1]; by_cases sp : interior n i <;> simp [sp,incident]
  | ap i j | pq i j | qb i j | ba i j =>
    have sp : interior n i := ok.1; have hj : j<n := ok.2
    have aa := vport (n:=n) (j:=j) (k:=0) (by have := sp.1; omega : 0<i) (Nat.le_of_lt sp.2) hj (by decide)
    have qq := vport (n:=n) (j:=j) (k:=1) (by have := sp.1; omega : 0<i) (Nat.le_of_lt sp.2) hj (by decide)
    have bb := vport (n:=n) (j:=j) (k:=2) (by have := sp.1; omega : 0<i) (Nat.le_of_lt sp.2) hj (by decide)
    have pv := pp i j (by have := sp.1; omega) (Nat.le_of_lt sp.2) hj
    simp only [body,edge,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl <;> constructor
    all_goals first | (simp [a,q,b,aa.1,bb.1,qq.1,pv.1,sp,incident]; done) | exact aa.2 | exact qq.2 | exact bb.2 | exact pv.2

theorem input_number {n c l} (hc : c∈inputs n) (hl : l∈c) : ValidId n l.1 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc; exact (label_hit (in_labels.mp hz) hl).2

theorem formula_occurrences (n v : Nat) :
    ((formula n).filter fun c => (v,true)∈c ∨ (v,false)∈c).card≤3 := by
  apply le_trans (Finset.card_le_card (t:=(incident n (loc n v)).image (body n)) ?_)
    (Finset.card_image_le.trans (incident_card ..))
  intro c hc; obtain ⟨h,hv⟩ := Finset.mem_filter.mp hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rcases hv with pos|neg <;> exact Finset.mem_image.mpr ⟨z,(label_hit (in_labels.mp hz) (by assumption)).1,rfl⟩
end ChainSinz.Tovey
