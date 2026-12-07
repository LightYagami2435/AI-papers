import ChainSinz.BookProof
namespace ChainSinz.Bank.Book
open LeanCNF.ResolutionBasics Specialization
noncomputable section
abbrev World := Nat → Bool
def tail (ω : World) : World := fun i => ω (i+1)
def pick (g : Expr) (ω : World) : {d : Nat} → Book d → Entry
  | _,.leaf a t => ⟨g,a,t⟩
  | _,.fork s l r => if ω 0 then r.pick (g.meet s) (tail ω) else l.pick (g.meet s.inv) (tail ω)

theorem pick_mem {d} (h : Book d) (g ω) : pick g ω h ∈ h.entries g := by
  induction h generalizing g ω with
  | leaf => simp [pick,entries]
  | fork s l r il ir => cases k : ω 0 <;> simp [pick,entries,k,il,ir]

def push (b : Bool) (ω : World) : World
  | 0 => b
  | i+1 => ω i

theorem exists_pick {d} (h : Book d) (g e) (he : e∈h.entries g) : ∃ ω, pick g ω h=e := by
  induction h generalizing g with
  | leaf => rcases List.mem_singleton.mp he with rfl; exact ⟨fun _ => false,rfl⟩
  | fork s l r il ir =>
    rcases List.mem_append.mp he with p|p
    · obtain ⟨ω,hw⟩ := il _ p; exact ⟨push false ω,hw⟩
    · obtain ⟨ω,hw⟩ := ir _ p; exact ⟨push true ω,hw⟩

theorem grow_choices {d} (h : Book d) (k s) : (h.grow k s).choices=h.choices++[s] := by
  induction h with
  | leaf => rfl
  | fork _ _ _ il _ => simp [grow,choices,il]

def Uniform : {d : Nat} → Book d → Prop
  | _,.leaf .. => True
  | _,.fork _ l r => l.choices=r.choices ∧ l.Uniform ∧ r.Uniform

theorem uniform_grow {d} (h : Book d) (u : h.Uniform) (k s) : (h.grow k s).Uniform := by
  induction h with
  | leaf => exact ⟨rfl,trivial,trivial⟩
  | fork b l r il ir => exact ⟨by simp [grow_choices,u.1],il u.2.1,ir u.2.2⟩

theorem pick_grow_live {d} (h : Book d) (g ω k s) :
    ((h.grow k s).pick g ω).live =
      if ω d then (h.pick g ω).live-k else min (h.pick g ω).live k := by
  induction h generalizing g ω with
  | leaf => cases eq : ω 0 <;> simp [grow,pick,eq]
  | @fork d b l r il ir =>
    cases eq : ω 0 <;> simp only [grow,pick,eq,Bool.false_eq_true,if_false,if_true]
    · exact il _ (tail ω)
    · exact ir _ (tail ω)

def signed (s : Expr) (choice : Bool) := if choice then s else s.inv
def Follows {n : Nat} {G : Requests} (db : Array (Clause (BankVars n G))) (f : World → Bit (BankVars n G)) (ss : List Expr) :=
  ∀ (ω : World) (i : Nat) (s : Expr), ss[i]?=some s → Link db (f ω) (wire n G (signed s (ω i)))

theorem follows {n G d} (h : Book d) (g) {db} (u : h.Uniform) (side : h.Sides n G db g) :
    Follows db (fun ω => wire n G (h.pick g ω).guard) h.choices := by
  induction h generalizing g with
  | leaf => intro ω i s hs; simp [choices] at hs
  | fork b l r il ir =>
    intro ω i s hs
    cases i with
    | zero =>
      simp only [choices,List.getElem?_cons_zero,Option.some.injEq] at hs
      subst s; cases eq : ω 0
      · simpa [pick,eq,signed] using side.1 _ (l.pick_mem (g.meet b.inv) (tail ω))
      · simpa [pick,eq,signed] using side.2.1 _ (r.pick_mem (g.meet b) (tail ω))
    | succ i =>
      simp only [choices,List.getElem?_cons_succ] at hs
      cases eq : ω 0
      · simpa only [pick,eq,Bool.false_eq_true,if_false,tail] using il (g.meet b.inv) u.2.1 side.2.2.1 (tail ω) i s hs
      · simpa only [pick,eq,if_true,tail] using ir (g.meet b) u.2.2 side.2.2.2 (tail ω) i s (u.1 ▸ hs)

end
end ChainSinz.Bank.Book
