import ChainSinz.Tovey.Codec
import ChainSinz.Tovey.Transfer
import ChainSinz.Asymptotic

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics

/-- Every original strict certificate lifts with the same gate definitions, in
the same order. Only the numbering above the enlarged input namespace changes. -/
theorem lift_certificate {n : Nat} {c : Certificate} (old : c.check n=true) :
    ∃ d : Certificate, check n d=true ∧
      d.gates=Array.ofFn (fun i : Fin c.gates.size => bumped (base n) (bound n) c.gates i) ∧
      d.steps.length≤c.steps.length+4*splits n := by
  obtain ⟨wf,accepted⟩ := Bool.and_eq_true_iff.mp old
  obtain ⟨ss,ok,cost⟩ := lift_program n (c.table n) (c.program n) accepted
  obtain ⟨same,legal⟩ := rebase_gates c wf
  rw [← same] at ok
  obtain ⟨d,good,gates,len⟩ := serialize legal ss ok
  exact ⟨d,good,gates,by simpa [len] using cost⟩

def totalLines (n : Nat) (c : Certificate) := (inputs n).length+3*c.gates.size+c.steps.length

/-- The finite-size transfer charges four ring axioms and at most four
resolutions for each of the S=n(n-2) interior thresholds (S=0 for n≤2). -/
theorem finite_bounds :
    ∃ gen : Nat→Certificate, ∀ n, 0<n → check n (gen n)=true ∧
      (gen n).steps.length ≤ 23*n^2+4*splits n+1323*Budget.remainder n ∧
      (gen n).gates.size ≤ 2*n^2+120*Budget.remainder n ∧
      totalLines n (gen n) ≤ 33*n^2+8*splits n+1683*Budget.remainder n := by
  classical
  obtain ⟨orig,all⟩ := coefficient23_explicit
  have family (n : Nat) (hn : 0<n) := lift_certificate (all n hn).1
  let gen := fun n => if h : 0<n then (family n h).choose else ⟨#[],[]⟩
  refine ⟨gen,fun n hn => ?_⟩
  obtain ⟨ok,gates,r⟩ := (family n hn).choose_spec
  obtain ⟨_,R,E,T⟩ := all n hn
  have eq := congrArg Array.size gates; rw [Array.size_ofFn] at eq
  simp only [gen,dif_pos hn]
  refine ⟨ok,by omega,by rw [eq]; exact E,?_⟩
  unfold ChainSinz.totalLines at T; unfold totalLines
  rw [inputs_length n hn,eq]; rw [ChainSinz.inputs_length n hn] at T; omega

theorem splits_le (n : Nat) : splits n≤n^2 := by
  simpa only [splits,pow_two] using Nat.mul_le_mul_right n (Nat.sub_le n 2)

/-- A single accepted family on the grouped occurrence-three input, for every
positive number of holes. R counts exact strict-width binary resolutions. -/
theorem coefficient27_explicit :
    ∃ gen : Nat→Certificate, ∀ n, 0<n → check n (gen n)=true ∧
      (gen n).steps.length ≤ 27*n^2+1323*Budget.remainder n ∧
      (gen n).gates.size ≤ 2*n^2+120*Budget.remainder n ∧
      totalLines n (gen n) ≤ 41*n^2+1683*Budget.remainder n := by
  obtain ⟨gen,spec⟩ := finite_bounds
  refine ⟨gen,fun n hn => ?_⟩
  obtain ⟨ok,r,e,t⟩ := spec n hn
  have := splits_le n; exact ⟨ok,by omega,e,by omega⟩

theorem coefficient27_eventually :
    ∃ gen : Nat → Certificate, (∀ n, 0<n → check n (gen n)=true) ∧ ∀ k : Nat, 0<k →
      ∃ N>0, ∀ n≥N, k*(gen n).steps.length ≤ (27*k+1)*n^2 ∧
        k*(gen n).gates.size ≤ (2*k+1)*n^2 ∧ k*totalLines n (gen n) ≤ (41*k+1)*n^2 := by
  obtain ⟨gen,spec⟩ := coefficient27_explicit
  refine ⟨gen,fun n hn => (spec n hn).1,fun k _ => ?_⟩
  obtain ⟨N,pos,bnd⟩ := Budget.remainder_eventually (k*1683)
  refine ⟨N,pos,fun n hn => ?_⟩
  obtain ⟨_,r,e,t⟩ := spec n (pos.trans_le hn)
  have atN := bnd n hn
  have scale {v b c : Nat} (h : v≤b*n^2+c*Budget.remainder n) (cap : c≤1683) :
      k*v ≤ (b*k+1)*n^2 := by
    calc _ ≤ k*(b*n^2+1683*Budget.remainder n) := Nat.mul_le_mul_left _ (h.trans
             (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _))
         _ = (b*k)*n^2+(k*1683)*Budget.remainder n := by ring
         _ ≤ (b*k)*n^2+n^2 := Nat.add_le_add_left atN _
         _ = _ := by ring
  exact ⟨scale r (by decide),scale e (by decide),scale t le_rfl⟩

theorem formula_unsat {n : Nat} (hn : 0<n) : ¬ Sat (formula n) := by
  obtain ⟨gen,spec⟩ := coefficient27_explicit
  exact er_refutation_sound (derives (spec n hn).1)
end ChainSinz.Tovey
