import ResolutionBasics
import Mathlib.Data.Finset.Card

namespace ChainSinz
open LeanCNF.ResolutionBasics

/-- A zero-based pair of earlier line numbers and the signed pivot in the first parent. -/
structure Step (V : Type) where
  first : Nat
  second : Nat
  pivot : Literal V
  deriving DecidableEq, Repr

variable {V : Type} [DecidableEq V]
def signedResult (A B : Clause V) (p : Literal V) : Clause V :=
  A.erase p ∪ B.erase (neg p)

theorem deriveSigned {F : CNF V} {A B : Clause V} (p : Literal V)
    (ha : Res F A) (hb : Res F B) (hp : p ∈ A) (hn : neg p ∈ B) :
    Res F (signedResult A B p) := by
  obtain ⟨v,b⟩ := p
  cases b with
  | true => exact Res.step ha hb hp hn
  | false =>
    simpa [signedResult, neg, resolvent, Finset.union_comm] using
      (Res.step hb ha hn hp)

def extendLine (db : Array (Clause V)) (s : Step V) : Option (Array (Clause V)) := do
  let a ← db[s.first]?
  let b ← db[s.second]?
  let c := signedResult a b s.pivot
  if s.pivot ∈ a ∧ neg s.pivot ∈ b ∧ c.card ≤ 3 ∧
      (∀ l ∈ c, neg l ∉ c) then return db.push c else none

def replay (db : Array (Clause V)) : List (Step V) → Option (Array (Clause V))
  | [] => some db
  | s :: ss => (extendLine db s).bind (fun next => replay next ss)

theorem extendLine_spec {s : Step V} {db db' : Array (Clause V)}
    (h : extendLine db s = some db') :
    ∃ a ∈ db, ∃ b ∈ db, s.pivot ∈ a ∧ neg s.pivot ∈ b ∧
      (signedResult a b s.pivot).card ≤ 3 ∧
      db' = db.push (signedResult a b s.pivot) := by
  unfold extendLine at h
  cases ha : db[s.first]? with
  | none => simp [ha] at h
  | some a =>
    cases hb : db[s.second]? with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      exact ⟨a, Array.mem_of_getElem? ha, b, Array.mem_of_getElem? hb,
        h.1.1, h.1.2.1, h.1.2.2.1, h.2.symm⟩

/-- A reused line has the same ID and costs nothing. Each replayed instruction
appends exactly one legal, strict-width resolvent. -/
theorem replay_spec {F : CNF V} {ss : List (Step V)} {db out : Array (Clause V)}
    (init : ∀ c ∈ db, Res F c ∧ c.card ≤ 3) (ok : replay db ss = some out) :
    out.size = db.size + ss.length ∧ ∀ c ∈ out, Res F c ∧ c.card ≤ 3 := by
  induction ss generalizing db with
  | nil => simp [replay] at ok; subst out; exact ⟨by simp,init⟩
  | cons s ss ih =>
    cases e : extendLine db s with
    | none => simp [replay,e] at ok
    | some next =>
      simp [replay,e] at ok
      obtain ⟨a,ha,b,hb,hp,hn,hw,rfl⟩ := extendLine_spec e
      have inv : ∀ c ∈ db.push (signedResult a b s.pivot), Res F c ∧ c.card ≤ 3 := by
        intro c hc; rcases Array.mem_push.mp hc with old|rfl
        · exact init c old
        · exact ⟨deriveSigned _ (init _ ha).1 (init _ hb).1 hp hn,hw⟩
      obtain ⟨count,proof⟩ := ih inv ok
      exact ⟨by simp_all [Nat.add_comm, Nat.add_left_comm], proof⟩

/-- An extension table is available before the resolution steps. Each gate
has two earlier operands by the types in ResolutionBasics.Table. -/
def axiomsFor {k : Nat} (input : List (Clause V)) (t : Table V k) :
    Array (Clause (ExtVar V k)) :=
  ((input.map liftClause) ++ (List.finRange k).flatMap fun i =>
    let x : ExtVar V k := .inr i
    let a := t.left i
    let b := t.right i
    [ {(x,false),a}, {(x,false),b}, {(x,true),neg a,neg b} ]).toArray

theorem axiomsFor_mem {k : Nat} {input : List (Clause V)} {t : Table V k} {c} :
    c ∈ axiomsFor input t → c ∈ augment input.toFinset t := by
  simp only [axiomsFor, List.mem_toArray, List.mem_append, List.mem_map, List.mem_flatMap]
  rintro (⟨a,ha,rfl⟩ | ⟨i,_,hi⟩)
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa [andClauses] using hi

/-- The goal test demands that the empty clause is the final line. -/
def accepts {k : Nat} (input : List (Clause V)) (t : Table V k)
    (ss : List (Step (ExtVar V k))) : Bool :=
  let db := axiomsFor input t
  match replay db ss with
  | none => false
  | some out => decide (out.back? = some ∅)

theorem accepts_derives {k : Nat} {input : List (Clause V)} {t : Table V k}
    {ss : List (Step (ExtVar V k))} (width : ∀ c ∈ input, c.card ≤ 3)
    (ok : accepts input t ss = true) : ER input.toFinset t ∅ := by
  unfold accepts at ok
  cases e : replay (axiomsFor input t) ss with
  | none => simp [e] at ok
  | some out =>
    have last : out.back? = some ∅ := by simpa [e] using ok
    have inv : ∀ c ∈ axiomsFor input t, Res (augment input.toFinset t) c ∧ c.card ≤ 3 := by
      intro c hc; refine ⟨.hyp (axiomsFor_mem hc), ?_⟩
      simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_map,List.mem_flatMap] at hc
      rcases hc with ⟨a,ha,rfl⟩ | ⟨i,_,hi⟩
      · exact (Finset.card_image_le).trans (width _ ha)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl|rfl|rfl
        · exact Finset.card_le_two.trans (by decide)
        · exact Finset.card_le_two.trans (by decide)
        · exact Finset.card_le_three
    have hempty := Array.mem_of_back? last
    exact ((replay_spec inv e).2 _ hempty).1

end ChainSinz
