import ChainSinz.Tovey.Variables

namespace ChainSinz.Tovey
open LeanCNF.ResolutionBasics
private def Label.coords : Label→Nat×Nat
  | .ord i j | .pos i j | .negP i j | .row i j | .ap i j | .pq i j | .qb i j | .ba i j => (i,j)
private def Label.isRing : Label→Bool
  | .ap .. | .pq .. | .qb .. | .ba .. => true
  | _ => false

private theorem external_spec {n i j l} (hit : l∈external n i j) :
    l.coords=(i,j) ∧ l.isRing=false := by
  cases l <;> simp [external,List.mem_ite_nil_right,Label.coords,Label.isRing] at hit ⊢ <;> grind
private theorem cycle_spec {v l} (hit : l∈cycle v) : l.coords=v ∧ l.isRing=true := by
  simp only [cycle,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem disjoint_blocks {α β : Type} (xs : List α) (nx : xs.Nodup)
    (f : α→List β) (idx : β→α) (nf : ∀ x∈xs,(f x).Nodup) (unique : ∀ x∈xs, ∀ y∈f x, idx y=x) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nx
    refine ⟨nf _ (by simp),ih nd (fun a ha => nf _ (by simp [ha])) (fun a ha => unique _ (by simp [ha])),?_⟩
    intro u hu v hv eq; subst v
    obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hv
    have a := unique x (by simp) u hu; have b := unique y (by simp [hy]) u mem
    exact absent ((a ▸ b).symm ▸ hy)

theorem labels_nodup (n : Nat) : (labels n).Nodup := by
  have siteNd : (sites n).Nodup := by
    apply disjoint_blocks (List.range (n-2)) List.nodup_range _ (fun v : Nat×Nat => v.1-2)
    · intro i _; exact List.nodup_range.map (by intro a b h; exact (Prod.mk.inj h).2)
    · intro i _ v hv; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv; simp
  have rowNd (i j : Nat) : (external n i j).Nodup := by
    unfold external; split_ifs <;> simp
  have colNd (i : Nat) : ((List.range n).flatMap (external n i)).Nodup :=
    disjoint_blocks _ List.nodup_range _ (fun l => l.coords.2) (fun j _ => rowNd i j)
      (fun j _ l hl => congrArg Prod.snd (external_spec hl).1)
  apply List.nodup_append.mpr
  refine ⟨disjoint_blocks _ List.nodup_range _ (fun l => l.coords.1) (fun i _ => colNd i) ?_,
    disjoint_blocks _ siteNd _ Label.coords (by intro v _; simp [cycle]) (fun _ _ _ hl => (cycle_spec hl).1),?_⟩
  · intro i _ l h; obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h; exact congrArg Prod.fst (external_spec hj).1
  · intro a ha b hb eq; subst b
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h; obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hb
    have l := (external_spec hj).2; have r := (cycle_spec inside).2; simp_all

private inductive Kind | ord (i j : Nat) | pos (i j : Nat) | anti (i j : Nat) | row (i j : Nat) | ring (i j : Nat)
  deriving DecidableEq

private def kind : Label→Kind
  | .ord i j => .ord i j | .pos i j => .pos i j | .negP i j => .anti i j | .row i j => .row i j
  | .ap i j | .pq i j | .qb i j | .ba i j => .ring i j

private def pair : Kind → Literal Slot × Literal Slot
  | .ord i j => ((.vertical i j,false),(.vertical (i+1) j,true))
  | .pos i j => ((.placement i j,false),(.vertical (i+1) j,true))
  | .anti i j => ((.placement i j,false),(.vertical i j,false))
  | .row i j => ((.placement i j,true),(.placement i j,true))
  | .ring i j => ((.vertical i j,false),(.vertical i j,true))

private def origin (n v : Nat) := match loc n v with
  | .old s => s
  | .extra i j _ => Slot.vertical i j
private def visible : Slot → Bool
  | .horizontal .. => false
  | _ => true

private def semantic (n : Nat) (c : Clause Nat) : Clause Slot :=
  (c.image fun l => (origin n l.1,l.2)).filter fun l => visible l.1 = true

private theorem origin_port {n i j k} (lo : 0<i) (hi : i≤n) (hj : j<n) (hk : k<3) :
    origin n (port n i j k)=.vertical i j := by
  by_cases sp : interior n i
  · simp [origin,port,sp,loc_copy sp hj hk]
  · simp [origin,port,sp,loc_p lo hi hj]

private theorem origin_p {n i j} (lo : 0<i) (hi : i≤n) (hj : j<n) :
    origin n (p n i j)=.vertical i j := by simp [origin,loc_p lo hi hj]

private theorem origin_x {n i j} (hi : i≤n) (hj : j<n) :
    origin n (x n i j)=.placement i j := by simp [origin,loc_x hi hj]

private theorem semantic_body {n l} (ok : Legal n l) :
    semantic n (body n l)={(pair (kind l)).1,(pair (kind l)).2} := by
  cases l with
  | ord i j | pos i j | negP i j | ap i j | pq i j | qb i j | ba i j =>
    simp only [Legal,interior] at ok
    simp (disch := omega) [body,semantic,edge,exclude,Finset.filter_insert,
      Finset.filter_singleton,kind,pair,a,b,q,origin_port,origin_p,origin_x,visible]
  | row i j =>
    obtain ⟨hi,hj⟩ := ok
    have origH (k : Nat) (lo : 0<k) (cap : k<n) :
        origin n (hnum n i k)=.horizontal i k := by simp [origin,loc_h hi lo cap]
    have lhs : horiz n i j = (if j=0 then .bit true else Wire.atom (hnum n i j)) := by
      simp [horiz,hnum,show j≠n by omega]
    have rhs : horiz n i (j+1) = (if j+1=n then .bit false else Wire.atom (hnum n i (j+1))) := by
      simp [horiz,hnum]
    simp only [body,rowBody,lhs,rhs,show place n i j=Wire.atom (x n i j) from rfl]
    split_ifs <;> simp (disch := omega) [semantic,Wire.atom,Wire.flip,Wire.asLit,neg,kind,pair,
      List.filterMap_cons,List.filterMap_nil,origin_x hi hj,origH,visible,Finset.filter_insert,Finset.filter_singleton]
    all_goals ext l; simp

private theorem pair_cases {α : Type} [DecidableEq α] {a b c d : α} (eq : ({a,b} : Finset α)={c,d}) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : ∀ x, (x=a ∨ x=b) ↔ (x=c ∨ x=d) := by intro x; simpa using (Finset.ext_iff.mp eq x)
  have A := (h a).mp (Or.inl rfl); have B := (h b).mp (Or.inr rfl)
  have C := (h c).mpr (Or.inl rfl); have D := (h d).mpr (Or.inr rfl)
  grind

private theorem kind_inj {a b : Kind} (h : ({(pair a).1,(pair a).2} : Clause Slot)={(pair b).1,(pair b).2}) : a=b := by
  have h := pair_cases h
  cases a <;> cases b <;> simp [pair] at h ⊢ <;> omega

private theorem edge_first {a b c d} (h : edge a b=edge c d) : a=c := by
  have hh := pair_cases h; simp at hh; exact hh.1

theorem body_injective {n u v} (a₀ : Legal n u) (b₀ : Legal n v) (eq : body n u=body n v) : u=v := by
  have hh := congrArg (semantic n) eq
  rw [semantic_body a₀,semantic_body b₀] at hh
  have same := kind_inj hh
  cases u <;> cases v <;> simp only [kind,reduceCtorEq,Kind.ord.injEq,Kind.pos.injEq,Kind.anti.injEq,Kind.row.injEq,Kind.ring.injEq] at same
  all_goals obtain ⟨rfl,rfl⟩ := same
  all_goals first | rfl | skip
  all_goals
    have sp : interior n _ := a₀.1
    have hj := a₀.2
    have e := congrArg (loc n) (edge_first eq)
    simp only [a,q,b,port,if_pos sp,loc_copy sp hj (by decide : 0<3),
      loc_copy sp hj (by decide : 1<3),loc_copy sp hj (by decide : 2<3),
      loc_p (Nat.lt_of_lt_of_le (by decide : 0<2) sp.1) (Nat.le_of_lt sp.2) hj] at e
    simp at e

theorem inputs_nodup (n : Nat) : (inputs n).Nodup :=
  (labels_nodup n).map_on (fun _ ha _ hb eq => body_injective (in_labels.mp ha) (in_labels.mp hb) eq)

theorem formula_card (n : Nat) (hn : 0<n) : (formula n).card=4*n^2+4*splits n := by
  rw [formula,List.toFinset_card_of_nodup (inputs_nodup n),inputs_length n hn]
end ChainSinz.Tovey
