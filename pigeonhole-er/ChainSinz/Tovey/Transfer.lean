import ChainSinz.Tovey.Input
import ChainSinz.RankStep
import ChainSinz.Assembly

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics Specialization
abbrev DB (k : Nat) := Array (Clause (ExtVar Nat k))
def atom (k v : Nat) : Bit (ExtVar Nat k) := real (.inl v,true)

def Known (d : DB k) (c : Clause Nat) := Ready d (shadow real (liftClause c))
theorem Known.keep {d out : DB k} {c} (a : Known d c) (run : Segment d out t) : Known out c := ready_keep run a

private theorem shadow_mem {V : Type} [DecidableEq V] {d : Array (Clause V)} {c : Clause V} (h : c∈d) :
    Ready d (shadow real c) := .inr ⟨c,h,fun _ hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)⟩

private theorem source {n k} (t : Table Nat k) {l} (ok : Legal n l) : Known (axiomsFor (inputs n) t) (body n l) := by
  apply shadow_mem
  simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_map]
  exact Or.inl ⟨_,List.mem_map.mpr ⟨l,in_labels.mpr ok,rfl⟩,rfl⟩

private theorem known_edge (d : DB k) (u v) : Known d (edge u v) ↔ Link d (atom k u) (atom k v) := by
  simp [Known,shadow,liftClause,edge,Link,Available,atom,neg,real]

private theorem known_exclude (d : DB k) (u v) : Known d (exclude u v) ↔ Link d (atom k u) (neg (atom k v)) := by
  simp [Known,shadow,liftClause,exclude,Link,Available,atom,neg,real]

/-- Recover the outgoing and negative occurrences at every split site first.
Then one pass over incoming occurrences recovers the original order edges. -/
theorem representative_inputs (n : Nat) (t : Table Nat k) :
    ∃ out, Segment (axiomsFor (inputs n) t) out (4*splits n) ∧ ∀ c∈ChainSinz.inputs n, Known out c := by
  let d := axiomsFor (inputs n) t
  let A := atom k
  let P := fun (ij : Nat×Nat) (db : DB k) =>
    Link db (A (p n ij.1 ij.2)) (A (a n (ij.1+1) ij.2)) ∧
    Link db (A (x n ij.1 ij.2)) (neg (A (p n ij.1 ij.2)))
  obtain ⟨m,r,first⟩ := Bank.list_gather d (sites n) 3 P
    (fun _ _ _ _ s h => ⟨h.1.keep s,h.2.keep s⟩) (by
    rintro ⟨i,j⟩ he db cost prior
    obtain ⟨sp,hj⟩ := site_mem.mp he
    have pos : 0<i := by have := sp.1; omega
    have pq := (known_edge ..).mp (source t (l:=.pq i j) ⟨sp,hj⟩)
    have qb := (known_edge ..).mp (source t (l:=.qb i j) ⟨sp,hj⟩)
    have order := (known_edge ..).mp (source t (l:=.ord i j) ⟨pos,sp.2,hj⟩)
    have excl := (known_exclude ..).mp (source t (l:=.negP i j) ⟨pos,Nat.le_of_lt sp.2,hj⟩)
    obtain ⟨s,r₁,pb⟩ := link_step db (pq.keep prior) (qb.keep prior)
    obtain ⟨v,r₂,edge'⟩ := link_step s pb (order.keep (prior.join r₁))
    let path := (prior.join r₁).join r₂
    obtain ⟨out,r₃,anti⟩ := link_step v (excl.keep path) (link_contra.mpr (pq.keep path))
    exact ⟨out,(r₁.join r₂).join r₃,edge'.keep r₃,anti⟩)
  have left (i j : Nat) (lo : 0<i) (hi : i<n) (hj : j<n) :
      Link m (A (p n i j)) (A (a n (i+1) j)) := by
    by_cases sp : interior n i
    · exact (first (i,j) (site_mem.mpr ⟨sp,hj⟩)).1
    · simpa only [b,port,if_neg sp] using ((known_edge ..).mp (source t (l:=.ord i j) ⟨lo,hi,hj⟩)).keep r
  let Q := fun (ij : Nat×Nat) (db : DB k) => Link db (A (p n (ij.1-1) ij.2)) (A (p n ij.1 ij.2))
  obtain ⟨out,s,last⟩ := Bank.list_gather m (sites n) 1 Q (fun _ _ _ _ step h => h.keep step) (by
    rintro ⟨i,j⟩ he db cost prior
    obtain ⟨sp,hj⟩ := site_mem.mp he
    have lo := sp.1; have hi := sp.2
    have prev := left (i-1) j (by omega) (by omega) hj
    rw [show i-1+1=i by omega] at prev
    exact link_step db (prev.keep prior) (((known_edge ..).mp (source t (l:=.ap i j) ⟨sp,hj⟩)).keep (r.join prior)))
  refine ⟨out,?_,?_⟩
  · have h := r.join s; rw [sites_length] at h; convert h using 1; omega
  · intro c hc; rw [old_inputs] at hc; obtain ⟨l,mem,rfl⟩ := List.mem_map.mp hc
    have leg := in_labels.mp (List.mem_append_left _ mem : l∈labels n)
    have raw := (source t leg).keep (r.join s)
    cases l with
    | ord i j =>
      obtain ⟨lo,hi,hj⟩ := leg
      apply (known_edge ..).mpr
      by_cases sp : interior n (i+1)
      · simpa only [Q,Nat.add_sub_cancel] using last (i+1,j) (site_mem.mpr ⟨sp,hj⟩)
      · have h := (left i j lo hi hj).keep s
        change Link _ _ (A (a n (i+1) j)) at h
        simpa only [a,port,if_neg sp] using h
    | negP i j =>
      obtain ⟨lo,hi,hj⟩ := leg
      by_cases sp : interior n i
      · exact (known_exclude ..).mpr (((first (i,j) (site_mem.mpr ⟨sp,hj⟩)).2).keep s)
      · simpa only [original,body,q,port,if_neg sp] using raw
    | _ => exact raw

private theorem fresh_empty (n : Nat) (t : Table Nat k) : (∅ : Clause (ExtVar Nat k)) ∉ axiomsFor (inputs n) t := by
  intro h
  simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨c,hc,e⟩|⟨i,_,e|e|e⟩
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp hc
    have a : (body n l).Nonempty := body_nonempty n l
    obtain ⟨u,hu⟩ := a
    have h' : ((Sum.inl u.1,u.2) : Literal (ExtVar Nat k))∈liftClause (body n l) := Finset.mem_image_of_mem _ hu
    rw [e] at h'; exact Finset.notMem_empty _ h'
  all_goals have no := Finset.insert_ne_empty _ _ e.symm; exact no

/-- Lift any accepted strict refutation using exactly the same typed extension
table and at most four additional binary resolutions per split site. -/
theorem lift_program (n : Nat) (t : Table Nat k) (ss : List (Step (ExtVar Nat k)))
    (ok : accepts (ChainSinz.inputs n) t ss=true) :
    ∃ out, accepts (inputs n) t out=true ∧ out.length≤ss.length+4*splits n := by
  obtain ⟨m,r,recovered⟩ := representative_inputs n t
  unfold accepts at ok
  cases run : replay (axiomsFor (ChainSinz.inputs n) t) ss with
  | none => simp [run] at ok
  | some enddb =>
    have last : enddb.back?=some ∅ := by simpa [run] using ok
    obtain ⟨out,s,each⟩ := specialize_replay real (fun _ => rfl) run m (by
      intro c hc; simp only [axiomsFor,List.mem_toArray,List.mem_append,List.mem_map] at hc
      rcases hc with ⟨v,hv,rfl⟩|gate
      · exact recovered _ hv
      · apply shadow_mem; apply r.keep; apply List.mem_toArray.mpr; exact List.mem_append_right _ gate)
    have dead := each ∅ (Array.mem_of_back? last)
    have empty := empty_of_false (by simpa [shadow,Available] using dead)
    obtain ⟨prog,cost,rs⟩ := r.join s
    obtain ⟨cut,final,short,run',done⟩ := cut_at ∅ (fresh_empty n t) rs empty
    exact ⟨cut,by simp [accepts,run',done],by omega⟩
end ChainSinz.Tovey
