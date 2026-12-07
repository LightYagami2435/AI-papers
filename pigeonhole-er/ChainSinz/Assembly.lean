import ChainSinz.InputBridge

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization

theorem empty_of_false {V : Type} [DecidableEq V] {db : Array (Clause V)}
    (h : Available db [ff]) : (∅ : Clause V) ∈ db := by
  have a : Ready db {ff} := by simpa [Available] using h
  rcases a with ⟨y,hy,ny⟩|⟨c,hc,sub⟩
  · simp only [Finset.mem_singleton] at hy ny
    subst y; exact (neg_ne _ ny).elim
  · have e : c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl; have := sub l hl
      simp [real,ff] at this
    rwa [e] at hc

/-- Stop at the first new occurrence of the selected goal. -/
theorem cut_at {V : Type} [DecidableEq V] (g : Clause V)
    {db out : Array (Clause V)} {ss : List (Step V)} (fresh : g ∉ db)
    (run : replay db ss = some out) (occurs : g ∈ out) :
    ∃ pre final, pre.length ≤ ss.length ∧ replay db pre = some final ∧ final.back? = some g := by
  induction ss generalizing db with
  | nil => simp [replay] at run; subst out; contradiction
  | cons x xs ih =>
    cases next : extendLine db x with
    | none => simp [replay,next] at run
    | some mid =>
      simp [replay,next] at run
      by_cases hm : g ∈ mid
      · obtain ⟨a,_,b,_,_,_,_,rfl⟩ := extendLine_spec next
        rcases Array.mem_push.mp hm with h|e
        · contradiction
        · subst g; exact ⟨[x],db.push (signedResult a b x.pivot),by simp,by simp [replay,next],by simp⟩
      · obtain ⟨pre,final,size,r,last⟩ := ih hm run
        exact ⟨x::pre,final,by simpa using size,by simp [replay,next,r],last⟩

private theorem omit_empty {l : Literal Nat} {ws : List Wire} (hit : Wire.lit l ∈ ws) :
    (∅ : Clause Nat) ∉ emit ws := by
  intro hc
  unfold emit at hc
  split at hc
  · simp at hc
  · have eq := List.mem_singleton.mp hc
    have mem : l ∈ (ws.filterMap Wire.asLit).toFinset :=
      List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)
    rw [← eq] at mem; exact Finset.notMem_empty _ mem

private theorem seed_nonempty {n k : Nat} (t : Table Nat k) :
    (∅ : Clause (ExtVar Nat k)) ∉ Seed n t := by
  intro h
  simp only [Seed,axiomsFor,List.mem_toArray,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨a,ha,e⟩|⟨i,_,e|e|e⟩
  · have ea : a = ∅ := by simpa [liftClause] using e
    subst a
    simp only [inputs,List.mem_flatMap,List.mem_range] at ha
    obtain ⟨i,hi,j,hj,hc⟩ := ha
    have h₀ : i ≠ n+1 := by omega
    simp only [cell,List.mem_append] at hc
    rcases hc with ((ord|pos)|anti)|row
    · by_cases top : i=0
      · simp [vertical,top,Wire.flip,emit] at ord
      · exact omit_empty (l:=neg ((i-1)*n+j+1,true))
          (ws:=[(vertical n i j).flip,vertical n (i+1) j])
          (by simp [vertical,top,h₀,Wire.atom,Wire.flip]) ord
    · exact omit_empty (l:=neg (n*n+i*n+j+1,true)) (ws:=[(place n i j).flip,vertical n (i+1) j])
        (by simp [place,Wire.atom,Wire.flip]) pos
    · exact omit_empty (l:=neg (n*n+i*n+j+1,true)) (ws:=[(place n i j).flip,(vertical n i j).flip])
        (by simp [place,Wire.atom,Wire.flip]) anti
    · exact omit_empty (l:=(n*n+i*n+j+1,true)) (ws:=[(horiz n i j).flip,place n i j,horiz n i (j+1)])
        (by simp [place,Wire.atom]) row
  all_goals
    first
    | have bad : (Sum.inr i,false) ∈ (∅ : Clause (ExtVar Nat k)) := by rw [e]; simp
      exact Finset.notMem_empty _ bad
    | have bad : (Sum.inr i,true) ∈ (∅ : Clause (ExtVar Nat k)) := by rw [e]; simp
      exact Finset.notMem_empty _ bad

/-- Obligations supplied by the rank and history construction after the forward
bisection. The two dense phases are generated and counted by the theorem below. -/
structure RankInterface {n k : Nat} (t : Table Nat k) (allowance : Nat) where
  tower : Stages (Seed n t) n n (physical n k)
  complete : ∀ mid, Segment (Seed n t) mid (Stages.cost n n) → tower.exports mid →
    ∃ pre u d rankCost, ∃ tree : ReturnTree pre n [] (neg ff) u d,
      Segment mid pre rankCost ∧ (∀ j < n, Flat pre (neg ff) (u j) (d j)) ∧
      tree.realLeaves ≤ n+1 ∧ tree.forks ≤ (Budget.heights n).sum ∧
      rankCost+tree.overhead ≤ allowance

/-- Given the rank interface, produce earlier-indexed strict-width instructions
with the empty clause last, for exactly the input and gate table supplied. -/
theorem assemble {n k a : Nat} {t : Table Nat k} (h : RankInterface t (n:=n) a) :
    ∃ ss, accepts (inputs n) t ss = true ∧ ss.length ≤ Budget.denseR n+a := by
  obtain ⟨mid,forward,exports⟩ := h.tower.forward_all _ (Segment.stay _ 0) (input_edges t)
  obtain ⟨pre,u,d,rankCost,tree,rank,flat,rows,forks,small⟩ := h.complete mid forward exports
  obtain ⟨out,back,dead⟩ := tree.close pre (Segment.stay _ 0) flat (by simp [Trail])
  rw [neg_neg] at dead
  obtain ⟨ss,bound,run⟩ := (forward.join rank).join back
  obtain ⟨prefixSteps,final,size,prefixRun,last⟩ := cut_at ∅ (seed_nonempty t) run (empty_of_false dead)
  refine ⟨prefixSteps,by simp [accepts,prefixRun,last,Seed] at *,?_⟩
  have hrow := Nat.mul_le_mul_left (4*n) rows
  have hfork := Nat.mul_le_mul_left (7*n) forks
  apply size.trans (bound.trans ?_)
  unfold Stages.cost Budget.denseR
  calc
    _ ≤ 12*n*(Budget.heights n).sum+4*n*(Budget.heights n).length+
        4*n*(n+1)+7*n*(Budget.heights n).sum+a := by omega
    _ = _ := by ring

end ChainSinz
