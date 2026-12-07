import ChainSinz.Dag

namespace ChainSinz
open LeanCNF.ResolutionBasics

variable {U V : Type} [DecidableEq U] [DecidableEq V]

theorem replay_append {d m e : Array (Clause V)} {s t : List (Step V)}
    (a : replay d s = some m) (b : replay m t = some e) :
    replay d (s++t) = some e := by
  induction s generalizing d with
  | nil => simp [replay] at a; subst m; exact b
  | cons x xs ih =>
    cases h : extendLine d x with
    | none => simp [replay,h] at a
    | some next =>
      simp [replay,h] at a ⊢
      exact ih a

/-- An actual replayable extension of an existing DAG with a resolution budget. -/
def Segment (d e : Array (Clause V)) (budget : Nat) : Prop :=
  ∃ ss : List (Step V), ss.length ≤ budget ∧ replay d ss = some e

namespace Segment
theorem stay (d : Array (Clause V)) (k : Nat) : Segment d d k := ⟨[],Nat.zero_le _,rfl⟩
theorem join {a b c : Array (Clause V)} {m n} (x : Segment a b m) (y : Segment b c n) :
    Segment a c (m+n) := by
  obtain ⟨s,hs,rs⟩ := x; obtain ⟨t,ht,rt⟩ := y
  exact ⟨s++t,by simpa using Nat.add_le_add hs ht,replay_append rs rt⟩
theorem keep {a b : Array (Clause V)} {k} (h : Segment a b k) {x} (hx : x ∈ a) : x ∈ b := by
  obtain ⟨ss,budget,ok⟩ := h
  clear budget
  induction ss generalizing a with
  | nil => simp [replay] at ok; simpa [← ok] using hx
  | cons s ss ih =>
    cases e : extendLine a s with
    | none => simp [replay,e] at ok
    | some next =>
      simp [replay,e] at ok
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := extendLine_spec e
      exact ih (Array.mem_push.mpr (.inl hx)) ok

theorem cut {d : Array (Clause V)} {a b : Clause V} {p : Literal V}
    (aD : a ∈ d) (bD : b ∈ d) (hp : p ∈ a) (hn : neg p ∈ b)
    (hw : (signedResult a b p).card ≤ 3)
    (nt : ∀ l ∈ signedResult a b p, neg l ∉ signedResult a b p) :
    Segment d (d.push (signedResult a b p)) 1 := by
  obtain ⟨i,hi⟩ := Array.getElem?_of_mem aD
  obtain ⟨j,hj⟩ := Array.getElem?_of_mem bD
  refine ⟨[⟨i,j,p⟩],by simp,?_⟩
  have valid := And.intro hp (And.intro hn (And.intro hw nt))
  simp only [replay, extendLine, hi,hj,
    bind, Option.bind, if_pos valid, pure, Pure.pure]
end Segment

namespace Specialization
/-- none is a fixed false atom. Including its positive literal in every shadow has the
effect of discarding false literals and treating true as a tautology. -/
def real (x : Literal V) : Literal (Option V) := (some x.1,x.2)
def ff : Literal (Option V) := (none,true)
-- The name ff denotes the literal which is false: the atom none is assigned false.
omit [DecidableEq V] in
@[simp] theorem neg_neg (l : Literal V) : neg (neg l) = l := by rcases l with ⟨v,b⟩; cases b <;> rfl
omit [DecidableEq V] in
@[simp] theorem real_neg (l : Literal V) : real (neg l) = neg (real l) := rfl
omit [DecidableEq V] in
theorem neg_ne (l : Literal V) : neg l ≠ l := by rcases l with ⟨v,b⟩; cases b <;> simp [neg]
omit [DecidableEq V] in
theorem real_inj : Function.Injective (@real V) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h; simpa [real] using h

def Clash (s : Clause (Option V)) := ∃ x ∈ s, neg x ∈ s
def Covers (c : Clause V) (s : Clause (Option V)) := ∀ l ∈ c, real l ∈ s
def Ready (db : Array (Clause V)) (s : Clause (Option V)) :=
  Clash s ∨ ∃ c ∈ db, Covers c s

omit [DecidableEq V] in
theorem clash_mono {s t : Clause (Option V)} (h : s ⊆ t) : Clash s → Clash t :=
  fun ⟨l,a,b⟩ => ⟨l,h a,h b⟩

omit [DecidableEq V] in
theorem ready_mono {db : Array (Clause V)} {s t : Clause (Option V)} (h : s ⊆ t) :
    Ready db s → Ready db t := by
  rintro (cl | ⟨c,hc,cov⟩)
  · exact .inl (clash_mono h cl)
  · exact .inr ⟨c,hc,fun l hl => h (cov l hl)⟩

theorem ready_keep {db out : Array (Clause V)} {k s} (h : Segment db out k) :
    Ready db s → Ready out s := by
  rintro (cl | ⟨c,hc,cov⟩)
  · exact .inl cl
  · exact .inr ⟨c,h.keep hc,cov⟩

private theorem clash_insert {s : Clause (Option V)} {p} (hn : ¬Clash s)
    (hc : Clash (insert p s)) : neg p ∈ s := by
  obtain ⟨l,hl,hr⟩ := hc
  rcases Finset.mem_insert.mp hl with heq|hl
  · subst l; exact (Finset.mem_insert.mp hr).resolve_left (neg_ne _)
  · rcases Finset.mem_insert.mp hr with heq|hr
    · rw [← heq, neg_neg]; exact hl
    · exact False.elim (hn ⟨l,hl,hr⟩)

private theorem take_step {db : Array (Clause V)} {s : Clause (Option V)} {q}
    (left : Ready db (insert q s)) (right : Ready db (insert (neg q) s))
    (narrow : ∀ c : Clause V, Covers c s → c.card ≤ 3) :
    ∃ out, Segment db out 1 ∧ Ready out s := by
  classical
  by_cases hs : Clash s
  · exact ⟨db,.stay _ _,.inl hs⟩
  rcases left with bad|⟨a,ha,ca⟩
  · have h := clash_insert hs bad
    exact ⟨db,.stay _ _,by simpa [Finset.insert_eq_of_mem h] using right⟩
  rcases right with bad|⟨b,hb,cb⟩
  · have h : q ∈ s := by simpa using clash_insert hs bad
    exact ⟨db,.stay _ _,.inr ⟨a,ha,by simpa [Finset.insert_eq_of_mem h] using ca⟩⟩
  by_cases ok : Covers a s
  · exact ⟨db,.stay _ _,.inr ⟨a,ha,ok⟩⟩
  obtain ⟨p,hp,miss⟩ : ∃ p ∈ a, real p ∉ s := by
    by_contra! h; exact ok (fun l hl => h l hl)
  have pq : real p = q := (Finset.mem_insert.mp (ca _ hp)).resolve_right miss
  subst q
  by_cases hn : neg p ∈ b
  · have cov : Covers (signedResult a b p) s := by
      intro l hl; rcases Finset.mem_union.mp hl with hl|hl
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hl
        exact (Finset.mem_insert.mp (ca l mem)).resolve_left (fun e => ne (real_inj e))
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hl
        exact (Finset.mem_insert.mp (cb l mem)).resolve_left (fun e => ne (real_inj e))
    have nt : ∀ l ∈ signedResult a b p, neg l ∉ signedResult a b p := by
      intro l hl hn; exact hs ⟨real l,cov _ hl,cov _ hn⟩
    exact ⟨_,Segment.cut ha hb hp hn (narrow _ cov) nt,
      .inr ⟨_,Array.mem_push.mpr (.inr rfl),cov⟩⟩
  · refine ⟨db,.stay _ _,.inr ⟨b,hb,?_⟩⟩
    intro l hl
    exact (Finset.mem_insert.mp (cb l hl)).resolve_left (fun e => hn ((real_inj (show real l = real (neg p) from e)) ▸ hl))

def shadow (f : Literal U → Literal (Option V)) (c : Clause U) : Clause (Option V) :=
  insert ff (c.image f)

omit [DecidableEq U] in
theorem shadow_width {f : Literal U → Literal (Option V)} {c : Clause U} {a : Clause V}
    (h : Covers a (shadow f c)) : a.card ≤ c.card := by
  have sub : a.image real ⊆ c.image f := by
    intro x hx; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_insert.mp (h _ hl)).resolve_left (by simp [real,ff])
  calc
    _ = (a.image real).card := (Finset.card_image_of_injective _ real_inj).symm
    _ ≤ _ := (Finset.card_le_card sub).trans Finset.card_image_le

/-- Replay a symbolic width-three fragment after arbitrary signed substitution,
including identified wires, complements and constants. A tautology, or a line
for which a stronger clause is already present, can cost zero resolutions. -/
theorem specialize_replay (f : Literal U → Literal (Option V))
    (dual : ∀ l, f (neg l) = neg (f l)) {before after : Array (Clause U)}
    {ss : List (Step U)} (ok : replay before ss = some after)
    (db : Array (Clause V)) (avail : ∀ c ∈ before, Ready db (shadow f c)) :
    ∃ out, Segment db out ss.length ∧ ∀ c ∈ after, Ready out (shadow f c) := by
  induction ss generalizing before db with
  | nil =>
    simp [replay] at ok; subst after; exact ⟨db,.stay _ _,avail⟩
  | cons st tail ih =>
    cases e : extendLine before st with
    | none => simp [replay,e] at ok
    | some temp =>
      simp [replay,e] at ok
      obtain ⟨a,ha,b,hb,_,_,hw,rfl⟩ := extendLine_spec e
      let s := shadow f (signedResult a b st.pivot)
      have parent {x : Clause U} {p : Literal U} (h : x.erase p ⊆ signedResult a b st.pivot) :
          shadow f x ⊆ insert (f p) s := by
        intro y hy; rcases Finset.mem_insert.mp hy with rfl|hy
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
        · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
          by_cases eq : l=p
          · subst l; exact Finset.mem_insert_self .. 
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (h (Finset.mem_erase.mpr ⟨eq,hl⟩))))
      have l := ready_mono (parent (x:=a) (p:=st.pivot) Finset.subset_union_left) (avail _ ha)
      have r := ready_mono (parent (x:=b) (p:=neg st.pivot) Finset.subset_union_right) (avail _ hb)
      rw [dual] at r
      obtain ⟨mid,step,hs⟩ := take_step l r (fun _ h => (shadow_width h).trans hw)
      obtain ⟨out,rest,done⟩ := ih ok mid (fun c hc => by
        rcases Array.mem_push.mp hc with hc|rfl
        · exact ready_keep step (avail _ hc)
        · exact hs)
      exact ⟨out,by simpa [Nat.add_comm] using step.join rest,done⟩

end Specialization
end ChainSinz
