import ChainSinz.Merge

namespace ChainSinz.OddEven
open LeanCNF.ResolutionBasics Specialization Macros
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1600000

private def meetUpper : Template := ⟨[[-1,2,3],[-2,4],[-3,4],[-2,5],[-3,5],[6,-4,-5]],
  [(0,1,2),(6,2,3),(0,3,2),(8,4,3),(5,7,-4),(10,9,-5)],[[-1,6]]⟩
private theorem meetUpper_ok : meetUpper.valid = true := by decide +kernel

private theorem topBottom {src db : Array (Clause V)} {a b c d u v : Bit V}
    (hi : OrGate src a b u) (lo : AndGate src c d v) (r : Segment src db t)
    (ac : Link db a c) (bc : Link db b c) (ad : Link db a d) (bd : Link db b d) :
    ∃ out, Segment db out 6 ∧ Link out u v := by
  obtain ⟨out,run,h⟩ := usePorts meetUpper_ok [u,a,b,c,d,v] db (by
    intro z hz; simp only [meetUpper,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hi.elim.keep r
    · exact ac
    · exact bc
    · exact ad
    · exact bd
    · exact lo.intro.keep r)
  exact ⟨out,run,by simpa [Link,substPorts,lit] using h [-1,6] (by decide)⟩

private theorem layer_sorted {src db : Array (Clause V)} {s} {e o z : Boundary V}
    (l : MergeLayer src s e o z) (prior : Segment src db t)
    (se : Rel db (s+1) 1 e e) (so : Rel db (s+1) 1 o o)
    (point : Rel db (s+1) 0 o e) (shift : Rel db (s+1) 2 e o) :
    ∃ out, Segment db out (7*(s+1)) ∧ Rel out (2*(s+1)) 1 z z := by
  let P := fun i (m : Array (Clause V)) => Link m (z (2*i+1)) (z (2*i)) ∧
    (i<s → Link m (z (2*i+2)) (z (2*i+1)))
  obtain ⟨out,r,all⟩ := gather db (s+1) 7 P
    (by intro i a b c seg h; exact ⟨h.1.keep seg,fun lt => (h.2 lt).keep seg⟩) (by
      intro i hi mid k seg
      have fromFalse (a : Bit V) : Link db ff a := by
        unfold Link Available; left; exact ⟨ff,by simp,by simp⟩
      have toTrue (a : Bit V) : Link db a (neg ff) := by
        unfold Link Available; left; exact ⟨ff,by simp,by simp⟩
      have ac : Link db (e (i+1)) (e i) := by
        by_cases eq : i=s
        · rw [eq,l.stop]; exact fromFalse _
        · exact se i (by omega)
      have ad : Link db (e (i+1)) (before o i) := by
        cases i with
        | zero => exact toTrue _
        | succ j =>
          by_cases eq : j+1=s
          · rw [eq,l.stop]; exact fromFalse _
          · exact shift j (by omega)
      have bd : Link db (o i) (before o i) := by
        cases i with
        | zero => exact toTrue _
        | succ j => exact so j (by omega)
      have path := prior.join seg
      obtain ⟨m,r₁,first⟩ := topBottom (l.upper i (by omega)) (l.lower i (by omega)) path
        (ac.keep seg) ((point i hi).keep seg) (ad.keep seg) (bd.keep seg)
      by_cases lt : i<s
      · obtain ⟨m₂,r₂,second⟩ := link_step m ((l.lower (i+1) (by omega)).left.keep (path.join r₁))
          ((l.upper i (by omega)).left.keep (path.join r₁))
        exact ⟨m₂,r₁.join r₂,first.keep r₂,fun _ => by simpa [Nat.mul_add] using second⟩
      · exact ⟨m,segment_le r₁ (by decide),first,by intro h; contradiction⟩)
  refine ⟨out,r,?_⟩
  intro i hi; obtain ⟨ev,od⟩ := all (i/2) (by omega)
  by_cases h : i%2=0
  · simpa [show 2*(i/2)=i by omega] using ev
  · simpa [show 2*(i/2)+1=i by omega,show 2*(i/2)+2=i+1 by omega] using od (by omega)

private theorem skip_one {db : Array (Clause V)} {w} {a : Boundary V} (s : Rel db w 1 a a) :
    ∃ out, Segment db out w ∧ Rel out w 2 a a := by
  obtain ⟨out,r,h⟩ := gather db w 1 (fun i mid => i+2<w → Link mid (a (i+2)) (a i))
    (by intro i x y c seg h hi; exact (h hi).keep seg) (by
      intro i hi mid k step
      by_cases more : i+2<w
      · obtain ⟨out,r,h⟩ := link_step mid ((s (i+1) more).keep step) ((s i (by omega)).keep step)
        exact ⟨out,r,fun _ => h⟩
      · exact ⟨mid,.stay _ _,by intro h; contradiction⟩)
  exact ⟨out,by simpa using r,fun i hi => h i (by omega) hi⟩

def mergeProofCost : Nat → Nat
  | 0 => 1
  | d+1 => 2*width (d+1)+2*mergeProofCost d+pointCost d+shiftCost d+7*width (d+1)

theorem sorted_merge {src db : Array (Clause V)} {d} {a b z : Boundary V}
    (m : Merge src d a b z) (prior : Segment src db t)
    (sa : Rel db (width d) 1 a a) (sb : Rel db (width d) 1 b b) :
    ∃ out, Segment db out (mergeProofCost d) ∧ Rel out (2*width d) 1 z z := by
  induction m generalizing db t with
  | one hi lo =>
    obtain ⟨out,r,h⟩ := link_step db (lo.left.keep prior) (hi.left.keep prior)
    refine ⟨out,r,?_⟩; intro i hi; rw [width_zero] at hi
    have eq : i=0 := by omega
    simpa [eq] using h
  | @join d a b e o z em om layer ihe iho =>
    have eq := width_succ d
    have pos := width_pos (d+1)
    have sz : width (d+1)-1+1=width (d+1) := by omega
    obtain ⟨m₁,r₁,ha⟩ := skip_one sa
    obtain ⟨m₂,r₂,hb⟩ := skip_one (sb.keep r₁)
    let start := r₁.join r₂
    obtain ⟨m₃,r₃,se⟩ := ihe (prior.join start)
      (fun i hi => by simpa [even,Nat.mul_add] using (ha (2*i) (by omega)).keep r₂)
      (fun i hi => by simpa [even,Nat.mul_add] using hb (2*i) (by omega))
    let p₃ := start.join r₃
    obtain ⟨m₄,r₄,so⟩ := iho (prior.join p₃)
      (fun i hi => by simpa [odd,Nat.mul_add,Nat.add_assoc] using (ha (2*i+1) (by omega)).keep (r₂.join r₃))
      (fun i hi => by simpa [odd,Nat.mul_add,Nat.add_assoc] using (hb (2*i+1) (by omega)).keep r₃)
    let p₄ := p₃.join r₄
    obtain ⟨m₅,r₅,pt⟩ := pointwise om em (prior.join p₄)
      (fun i hi => (sa (2*i) (by omega)).keep p₄) (fun i hi => (sb (2*i) (by omega)).keep p₄)
    let p₅ := p₄.join r₅
    obtain ⟨m₆,r₆,sh⟩ := shifted em om (prior.join p₅)
      (fun i hi => by simpa [even,odd,Nat.mul_add] using (sa (2*i+1) (by omega)).keep p₅)
      (fun i hi => by simpa [even,odd,Nat.mul_add] using (sb (2*i+1) (by omega)).keep p₅)
    let p₆ := p₅.join r₆
    obtain ⟨out,r₇,sorted⟩ := layer_sorted layer (prior.join p₆)
      (by simpa only [← eq,sz] using se.keep ((r₄.join r₅).join r₆))
      (by simpa only [← eq,sz] using so.keep (r₅.join r₆))
      (by simpa only [← eq,sz] using pt.keep r₆) (by simpa only [← eq,sz] using sh)
    refine ⟨out,segment_le (p₆.join r₇) ?_,by simpa only [sz] using sorted⟩
    simp only [mergeProofCost,sz]; omega

inductive SortCircuit (src : Array (Clause V)) : Nat → Boundary V → Boundary V → Prop
  | singleton (a) : SortCircuit src 0 a a
  | halves {d a x y z} (left : SortCircuit src d a x) (right : SortCircuit src d (fun i => a (width d+i)) y)
      (merge : Merge src d x y z) : SortCircuit src (d+1) a z

def sortProofCost : Nat → Nat
  | 0 => 0
  | d+1 => 2*sortProofCost d+mergeProofCost d

/-- An ER certificate of sortedness for every fully wired dyadic odd-even
sorting circuit. The inputs are arbitrary and may include padding constants. -/
theorem sorted_network {src db : Array (Clause V)} {d} {a z : Boundary V}
    (s : SortCircuit src d a z) (prior : Segment src db t) :
    ∃ out, Segment db out (sortProofCost d) ∧ Rel out (width d) 1 z z := by
  induction s generalizing db t with
  | singleton => exact ⟨db,.stay _ _,by intro i hi; rw [width_zero] at hi; omega⟩
  | @halves d a x y z l r m ihL ihR =>
    obtain ⟨m₁,r₁,xs⟩ := ihL prior
    obtain ⟨m₂,r₂,ys⟩ := ihR (prior.join r₁)
    obtain ⟨out,r₃,h⟩ := sorted_merge m ((prior.join r₁).join r₂) (xs.keep r₂) ys
    exact ⟨out,segment_le ((r₁.join r₂).join r₃) (by simp only [sortProofCost]; omega),
      by simpa only [width_succ] using h⟩

end ChainSinz.OddEven
