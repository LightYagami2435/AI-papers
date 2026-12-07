import ChainSinz.Assembly
import ChainSinz.Occurrence

namespace ChainSinz
open LeanCNF.ResolutionBasics

private def Valid {k : Nat} (n : Nat) (l : Literal (ExtVar Nat k)) : Prop :=
  match l.1 with
  | .inl v => 0 < v ∧ v ≤ base n
  | .inr _ => True

private theorem valid_neg {k n : Nat} {l : Literal (ExtVar Nat k)} :
    Valid n (neg l) ↔ Valid n l := Iff.rfl

private theorem valid_read {n k stage : Nat} (hs : stage ≤ k) {z : Int}
    (nz : z≠0) (hb : z.natAbs ≤ base n+stage) :
    Valid n (readAt (base n) stage hs z) := by
  by_cases h : base n < z.natAbs
  · simp [readAt,Valid,h,hb]
  · simp [readAt,Valid,h,Int.natAbs_pos.mpr nz,show z.natAbs ≤ base n by omega]

private theorem seed_valid (c : Certificate) (ok : c.wellFormed n = true) :
    ∀ a ∈ Seed n (c.table n), ∀ l ∈ a, Valid n l := by
  have gates := (Bool.and_eq_true_iff.mp ok).1
  intro a ha l hl
  simp only [Seed,axiomsFor,List.mem_toArray,List.mem_append,List.mem_flatMap,List.mem_map] at ha
  rcases ha with ⟨b,hb,rfl⟩ | ⟨i,_,hc⟩
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hl
    exact input_number hb hq
  · have good := List.all_eq_true.mp gates i (by simp)
    simp only [Bool.and_eq_true_iff,bne_iff_ne,decide_eq_true_eq] at good
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    have va : Valid n ((c.table n).left i) := by
      exact valid_read (Nat.le_of_lt i.isLt) good.1.1.1.1 good.1.2
    have vb : Valid n ((c.table n).right i) := by
      exact valid_read (Nat.le_of_lt i.isLt) good.1.1.1.2 good.2
    rcases hc with rfl|rfl|rfl <;> simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    · rcases hl with rfl|rfl; trivial; exact va
    · rcases hl with rfl|rfl; trivial; exact vb
    · rcases hl with rfl|rfl|rfl; trivial; exact valid_neg.mpr va; exact valid_neg.mpr vb

theorem pivot_valid {V : Type} [DecidableEq V] (P : Literal V → Prop)
    {db out : Array (Clause V)} {ss : List (Step V)} (avail : ∀ a ∈ db, ∀ l ∈ a, P l)
    (ok : replay db ss = some out) : ∀ s ∈ ss, P s.pivot := by
  induction ss generalizing db with
  | nil => simp
  | cons x xs ih =>
    cases next : extendLine db x with
    | none => simp [replay,next] at ok
    | some mid =>
      simp [replay,next] at ok
      obtain ⟨a,ha,b,hb,lp,_,_,rfl⟩ := extendLine_spec next
      intro s hs; rcases List.mem_cons.mp hs with rfl|hs
      · exact avail _ ha _ lp
      · apply ih (db:=db.push (signedResult a b x.pivot)) _ ok s hs
        intro c hc l hl; rcases Array.mem_push.mp hc with h|rfl
        · exact avail _ h _ hl
        · rcases Finset.mem_union.mp hl with h|h
          · exact avail _ ha _ (Finset.mem_of_mem_erase h)
          · exact avail _ hb _ (Finset.mem_of_mem_erase h)

private def number {k : Nat} (n : Nat) : ExtVar Nat k → Nat
  | .inl v => v
  | .inr i => base n+i.val+1

private def signed (b : Bool) (a : Nat) : Int := if b then Int.ofNat a else -(Int.ofNat a)
private theorem signed_abs (b : Bool) (a : Nat) : (signed b a).natAbs = a := by
  cases b <;> simp [signed]
private theorem signed_pol (b : Bool) {a : Nat} (h : 0<a) : decide (0<signed b a) = b := by
  cases b <;> simp [signed,h]
private def encode {k : Nat} (n : Nat) (l : Literal (ExtVar Nat k)) :=
  signed l.2 (number n l.1)

private theorem encode_spec {n k : Nat} {l : Literal (ExtVar Nat k)} (v : Valid n l) :
    readAt (base n) k (Nat.le_refl _) (encode n l) = l ∧
      encode n l ≠ 0 ∧ (encode n l).natAbs ≤ base n+k := by
  rcases l with ⟨x,b⟩
  have bounds : 0 < number n x ∧ number n x ≤ base n+k := by
    cases x with
    | inl j => obtain ⟨jpos,jle⟩ := v; dsimp [number]; omega
    | inr i => dsimp [number]; omega
  refine ⟨?_,Int.natAbs_pos.mp ((signed_abs b _).symm ▸ bounds.1),?_⟩
  · apply Prod.ext
    · simp only [readAt,encode,signed_abs]
      cases x with
      | inl j =>
        obtain ⟨_,jle⟩ := v
        simp [number,Nat.not_lt.mpr jle]
      | inr i =>
        simp only [number]
        rw [dif_pos (show base n < base n+i.val+1 ∧ base n+i.val+1 ≤ base n+k by constructor <;> omega)]
        congr 1; apply Fin.ext; dsimp; omega
    · exact signed_pol b bounds.1
  · simpa only [encode,signed_abs] using bounds.2

/-- Serializing a strict resolution DAG preserves every inference and the exact
length. No validity hypotheses on its pivots are needed. -/
theorem serialize (c : Certificate) (n : Nat) (gates : c.wellFormed n = true)
    (ss : List (Step (ExtVar Nat c.gates.size))) (accepted : accepts (inputs n) (c.table n) ss = true) :
    ∃ cert : Certificate, cert.check n = true ∧ cert.gates = c.gates ∧ cert.steps.length = ss.length := by
  obtain ⟨out,run⟩ : ∃ out, replay (Seed n (c.table n)) ss = some out := by
    cases run : replay (Seed n (c.table n)) ss with
    | none => simp [Seed] at run; simp [accepts,run] at accepted
    | some out => exact ⟨out,rfl⟩
  have valid := pivot_valid (Valid n) (seed_valid c gates) run
  let cert : Certificate := {c with steps := ss.map (fun s => (s.first,s.second,encode n s.pivot))}
  have table : cert.table n = c.table n := rfl
  have pg : cert.program n = ss := by
    unfold Certificate.program; simp only [cert,List.map_map]
    conv_rhs => rw [← List.map_id ss]
    apply List.map_congr_left
    intro s hs
    simp [(encode_spec (valid s hs)).1]
  have wf : cert.wellFormed n = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Bool.and_eq_true_iff.mp gates).1,?_⟩
    apply List.all_eq_true.mpr
    intro z hz; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,nz,le⟩ := encode_spec (valid s hs)
    simp [nz,le,cert]
  exact ⟨cert,by simp [Certificate.check,wf,pg,table,accepted],rfl,by simp [cert]⟩

/-- Assemble and serialize any uniform family of rank interfaces within the two budgets.
The concrete instance for the numbered Chain/Sinz inputs is supplied in Uniform.lean. -/
theorem coefficient23_of_rank_interface
    (bank : Nat → Certificate) (r e : Nat)
    (legal : ∀ n, 0<n → (bank n).wellFormed n = true)
    (rank : ∀ n, 0<n → RankInterface ((bank n).table n) (n:=n) (r*Budget.remainder n))
    (gcount : ∀ n, 0<n → (bank n).gates.size ≤ Budget.denseE n+e*Budget.remainder n) :
    Coefficient23 := by
  classical
  have ex (n : Nat) (hn : 0<n) : ∃ c : Certificate, c.check n = true ∧
      c.steps.length ≤ Budget.denseR n+r*Budget.remainder n ∧
      c.gates.size ≤ Budget.denseE n+e*Budget.remainder n := by
    obtain ⟨ss,a,size⟩ := assemble (rank n hn)
    obtain ⟨cert,ok,eq,len⟩ := serialize _ n (legal n hn) ss a
    exact ⟨cert,ok,len ▸ size,eq ▸ gcount n hn⟩
  let gen := fun n => if hn : 0<n then (ex n hn).choose else bank n
  have spec (n : Nat) (hn : 0<n) := (ex n hn).choose_spec
  apply of_phase_bounds gen r e <;> intro n hn
  · simpa [gen,hn] using (spec n hn).1
  · simpa [gen,hn] using (spec n hn).2.1
  · simpa [gen,hn] using (spec n hn).2.2

end ChainSinz
