import ChainSinz.OddEven

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization
variable {V : Type} [DecidableEq V]

namespace OddEven
def width (d : Nat) := 2^d
@[simp] theorem width_zero : width 0 = 1 := rfl
theorem width_succ (d : Nat) : width (d+1) = 2*width d := by simp [width,pow_succ,Nat.mul_comm]
theorem width_pos (d : Nat) : 0 < width d := Nat.two_pow_pos d
def even (xs : Boundary V) : Boundary V := fun i => xs (2*i)
def odd (xs : Boundary V) : Boundary V := fun i => xs (2*i+1)

inductive Merge (src : Array (Clause V)) : Nat → Boundary V → Boundary V → Boundary V → Prop
  | one {a b z} (high : OrGate src (a 0) (b 0) (z 0))
      (low : AndGate src (a 0) (b 0) (z 1)) : Merge src 0 a b z
  | join {d a b e o z} (em : Merge src d (even a) (even b) e)
      (om : Merge src d (odd a) (odd b) o)
      (layer : MergeLayer src (width (d+1)-1) e o z) : Merge src (d+1) a b z

def Rel (db : Array (Clause V)) (w k : Nat) (x y : Boundary V) :=
  ∀ i, i+k<w → Link db (x (i+k)) (y i)

theorem Rel.keep {db out : Array (Clause V)} {w k x y} (h : Rel db w k x y)
    (r : Segment db out t) : Rel out w k x y := fun i hi => (h i hi).keep r

theorem segment_le {db out : Array (Clause V)} {a b : Nat} (h : Segment db out a) (ab : a≤b) :
    Segment db out b := by obtain ⟨steps,len,run⟩ := h; exact ⟨steps,len.trans ab,run⟩

private theorem layer_point {src db : Array (Clause V)} {s} {ex ox zx ey oy zy : Boundary V}
    (x : MergeLayer src s ex ox zx) (y : MergeLayer src s ey oy zy) (prior : Segment src db t)
    (e : Rel db (s+1) 0 ex ey) (o : Rel db (s+1) 0 ox oy) :
    ∃ out, Segment db out (8*(s+1)) ∧ Rel out (2*(s+1)) 0 zx zy := by
  let P := fun i (m : Array (Clause V)) => Link m (zx (2*i)) (zy (2*i)) ∧
    Link m (zx (2*i+1)) (zy (2*i+1))
  obtain ⟨out,r,all⟩ := gather db (s+1) 8 P
    (by intro i a b c step h; exact ⟨h.1.keep step,h.2.keep step⟩) (by
      intro i hi mid k step
      have prev : Link db (before ox i) (before oy i) := by
        cases i with
        | zero => exact link_self .. 
        | succ j => exact o j (by omega)
      have later : Link db (ex (i+1)) (ey (i+1)) := by
        by_cases last : i=s
        · subst i; rw [x.stop,y.stop]; exact link_self ..
        · exact e (i+1) (by omega)
      obtain ⟨m₁,r₁,lo⟩ := monoAnd (x.lower i (by omega)) (y.lower i (by omega)) (prior.join step)
        ((e i hi).keep step) (prev.keep step)
      obtain ⟨m₂,r₂,up⟩ := monoOr (x.upper i (by omega)) (y.upper i (by omega))
        ((prior.join step).join r₁) (later.keep (step.join r₁)) ((o i hi).keep (step.join r₁))
      exact ⟨m₂,r₁.join r₂,lo.keep r₂,up⟩)
  refine ⟨out,r,?_⟩
  intro i hi; obtain ⟨ev,od⟩ := all (i/2) (by omega)
  by_cases h : i%2=0
  · simpa [show 2*(i/2)=i by omega] using ev
  · simpa [show 2*(i/2)+1=i by omega] using od

def pointCost : Nat → Nat
  | 0 => 8
  | d+1 => 2*pointCost d+8*width (d+1)
def shiftCost : Nat → Nat
  | 0 => 0
  | d+1 => pointCost d + shiftCost d + 8*(width (d+1)-1)

theorem pointwise {src db : Array (Clause V)} {d} {a b u c f v : Boundary V}
    (x : Merge src d a b u) (y : Merge src d c f v) (prior : Segment src db t)
    (ac : Rel db (width d) 0 a c) (bf : Rel db (width d) 0 b f) :
    ∃ out, Segment db out (pointCost d) ∧ Rel out (2*width d) 0 u v := by
  induction x generalizing c f v db t with
  | one xh xl =>
    cases y with
    | one yh yl =>
      obtain ⟨m,r,hi⟩ := monoOr xh yh prior (ac 0 (by decide)) (bf 0 (by decide))
      obtain ⟨out,l,lo⟩ := monoAnd xl yl (prior.join r) ((ac 0 (by decide)).keep r) ((bf 0 (by decide)).keep r)
      refine ⟨out,r.join l,?_⟩
      intro i h; rw [width_zero] at h
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact hi.keep l
      · exact lo
  | @join d a b ex ox u xE xO xL ihE ihO =>
    cases y with
    | @join _ _ _ ey oy _ yE yO yL =>
      have eq := width_succ d
      have sz : width (d+1)-1+1=width (d+1) := by have := width_pos (d+1); omega
      obtain ⟨m,e,edgeE⟩ := ihE yE prior (fun i hi => ac (2*i) (by omega))
        (fun i hi => bf (2*i) (by omega))
      obtain ⟨mid,o,edgeO⟩ := ihO yO (prior.join e) (fun i hi => (ac (2*i+1) (by omega)).keep e)
        (fun i hi => (bf (2*i+1) (by omega)).keep e)
      obtain ⟨out,layer,all⟩ := layer_point xL yL ((prior.join e).join o)
        (by simpa only [← eq,sz] using edgeE.keep o) (by simpa only [← eq,sz] using edgeO)
      refine ⟨out,?_,by simpa only [sz] using all⟩
      exact segment_le ((e.join o).join layer) (by simp only [pointCost,sz]; omega)

theorem shifted {src db : Array (Clause V)} {d} {a b u c f v : Boundary V}
    (x : Merge src d a b u) (y : Merge src d c f v) (prior : Segment src db t)
    (ac : Rel db (width d) 1 a c) (bf : Rel db (width d) 1 b f) :
    ∃ out, Segment db out (shiftCost d) ∧ Rel out (2*width d) 2 u v := by
  induction x generalizing c f v db t with
  | one =>
    exact ⟨db,.stay _ _,by intro i hi; rw [width_zero] at hi; omega⟩
  | @join d a b ex ox u xE xO xL ihE _ =>
    cases y with
    | @join _ _ _ ey oy _ yE yO yL =>
      have eq := width_succ d
      have w := width_pos (d+1)
      obtain ⟨m,e,p⟩ := pointwise xO yE prior (fun i hi => ac (2*i) (by omega))
        (fun i hi => bf (2*i) (by omega))
      obtain ⟨mid,r,sub⟩ := ihE yO (prior.join e)
        (fun i hi => by simpa [even,odd,Nat.mul_add] using (ac (2*i+1) (by omega)).keep e)
        (fun i hi => by simpa [even,odd,Nat.mul_add] using (bf (2*i+1) (by omega)).keep e)
      obtain ⟨out,layer,all⟩ := merge_shift_layer xL yL ((prior.join e).join r)
        (fun i hi => (p i (by omega)).keep r) (fun i hi => sub i (by omega))
      exact ⟨out,(e.join r).join layer,fun i hi => all i (by omega)⟩

end OddEven
end ChainSinz
