import ChainSinz.Endpoint
import ChainSinz.World

namespace ChainSinz.Bank
noncomputable section
open Book

/-- A chronological list partitions the integer interval, allowing zero lengths. -/
inductive Partition : Nat → Nat → List Book.Entry → Prop
  | nil (a) : Partition a a []
  | cons {a z e es} (start : e.start=a) (rest : Partition (a+e.live) z es) : Partition a z (e::es)

theorem Partition.grow {a z es} (p : Partition a z es) (k : Nat) (s : Expr) :
    Partition a z (es.flatMap (Book.children k s)) := by
  induction p with
  | nil => exact .nil _
  | @cons a z e es eq rest ih =>
    change Partition _ _ (e.left k s :: e.right k s :: _)
    apply Partition.cons (e:=e.left k s) eq
    apply Partition.cons (by dsimp [Entry.right,Entry.left]; omega)
    simpa only [Entry.left,Entry.right,show a+min e.live k+(e.live-k)=a+e.live by omega] using ih

theorem Partition.find {a z es} (h : Partition a z es) (small : ∀ e∈es, e.live≤1)
    (i : Nat) (lo : a≤i) (hi : i<z) : ∃ e∈es, e.start=i := by
  induction h with
  | nil => omega
  | @cons a z e es head tail ih =>
    by_cases inside : i<a+e.live
    · have := small e (by simp); exact ⟨e,by simp,by omega⟩
    · obtain ⟨x,hx,eq⟩ := ih (fun x hx => small x (by simp [hx])) (by omega) hi
      exact ⟨x,by simp [hx],eq⟩

theorem end_geometry (n q : Nat) (v : Mat) {d} (h : Book d) (g : Expr) (u : h.Uniform)
    (p : Partition 0 (n+1) (h.entries g)) (small : ∀ e∈h.entries g, e.live≤q+1) :
    let endp := endpoint n q v h
    endp.h.Uniform ∧ Partition 0 (n+1) (endp.h.entries g) ∧ ∀ e∈endp.h.entries g, e.live≤1 := by
  by_cases z : q=0
  · subst q; rw [endpoint,if_pos rfl]; exact ⟨u,p,small⟩
  · rw [endpoint,if_neg z]
    apply end_geometry
    · exact h.uniform_grow u _ _
    · rw [Book.grow_entries]; exact p.grow .. 
    · intro e he; rw [Book.grow_entries] at he
      obtain ⟨x,hx,hit⟩ := List.mem_flatMap.mp he
      have := small x hx
      simp only [Book.children,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl <;> simp only [Entry.left,Entry.right,half] <;> omega
termination_by q
decreasing_by omega

theorem physical_geometry (n : Nat) :
    let p := physicalEnd n
    p.h.Uniform ∧ Partition 0 (n+1) (p.h.entries Expr.bot.inv) ∧ ∀ e∈p.h.entries Expr.bot.inv, e.live≤1 :=
  end_geometry n n _ (.leaf 0 (n+1)) _ trivial (.cons rfl (by change Partition (0+(n+1)) (n+1) []; rw [Nat.zero_add]; exact .nil _))
    (by intro e he; rcases List.mem_singleton.mp he with rfl; exact le_rfl)

end
end ChainSinz.Bank
