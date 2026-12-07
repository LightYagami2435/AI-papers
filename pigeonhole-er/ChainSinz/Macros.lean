import ChainSinz.Specialize

namespace ChainSinz
open LeanCNF.ResolutionBasics Specialization

namespace Macros
def lit (z : Int) : Literal Nat := (z.natAbs, decide (0 < z))
def clause (xs : List Int) : Clause Nat := (xs.map lit).toFinset

/-- A template names its available clauses, its exact steps and every exported clause. -/
structure Template where
  given : List (List Int)
  script : List (Nat × Nat × Int)
  exports : List (List Int)

def Template.seed (t : Template) := (t.given.map clause).toArray
def Template.code (t : Template) : List (Step Nat) :=
  t.script.map fun (i,j,p) => ⟨i,j,lit p⟩
def Template.valid (t : Template) : Bool :=
  match replay t.seed t.code with
  | none => false
  | some out => t.exports.all (fun c => decide (clause c ∈ out))

theorem Template.use {V : Type} [DecidableEq V] {t : Template} (ok : t.valid = true)
    (f : Literal Nat → Literal (Option V)) (dual : ∀ l, f (neg l) = neg (f l))
    (db : Array (Clause V)) (given : ∀ c ∈ t.given, Ready db (shadow f (clause c))) :
    ∃ out, Segment db out t.script.length ∧ ∀ c ∈ t.exports, Ready out (shadow f (clause c)) := by
  unfold valid at ok
  cases eq : replay t.seed t.code with
  | none => simp [eq] at ok
  | some full =>
    simp [eq,List.all_eq_true] at ok
    obtain ⟨out,count,got⟩ := specialize_replay f dual eq db (fun c hc => by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hc)
      exact given l hl)
    exact ⟨out,by simpa [code] using count,fun c hc => got _ (ok c hc)⟩

def transitive : Template := ⟨[[-1,2],[-2,3]],[(0,1,2)],[[-1,3]]⟩

/-- Variables a,b,s,t,z = 1,2,3,4,5. The last six premises define
t = s AND b and z = a OR t (a negated AND output may instantiate z). -/
def selector : Template := ⟨
  [[-1,2],[-4,3],[-4,2],[4,-3,-2],[-1,5],[-4,5],[-5,1,4]],
  [(6,1,4),(3,5,4),(6,2,4),(9,0,1)],
  [[-1,5],[-5,2],[-5,1,3],[-3,-2,5]]⟩

/-- U,D,s and the two raw edges a→b, c→d. Unconditional projections
supply one end of each branch. -/
def forward : Template := ⟨
  [[-1,4,3],[-4,5],[-5,2],[-1,6],[-6,7],[-3,-7,2]],
  [(0,1,4),(6,2,5),(3,4,6),(8,5,7),(7,9,3)], [[-1,2]]⟩

/-- First child A=G AND NOT s. The parent flatness clause is G AND D → U. -/
def firstChild : Template := ⟨
  [[-1,-3,2],[-4,1],[-4,-5],[-2,6,5],[-7,3]],
  [(1,0,1),(2,3,-5),(4,5,3),(7,6,2)], [[-4,-7,6]]⟩

/-- Once the first child has been refuted, G → s holds for every column. -/
def survivor : Template := ⟨
  [[-1,-3,2],[-1,5],[-5,-7,3],[-2,6]],
  [(1,2,5),(4,0,3),(5,3,2)], [[-1,-7,6]]⟩

def discharge : Template := ⟨[[4,-1,5],[-4]],[(0,1,4)],[[-1,5]]⟩

/-- From guard G, endpoints U,D, placement x and boundaries L,H, obtain G → H. -/
def rowCell : Template := ⟨
  [[-1,-3,2],[-4,3],[-4,-2],[-5,4,6],[-1,5]],
  [(0,1,-3),(5,2,2),(6,3,-4),(7,4,-5)], [[-1,6]]⟩

theorem transitive_ok : transitive.valid = true := by decide +kernel
theorem selector_ok : selector.valid = true := by decide +kernel
theorem forward_ok : forward.valid = true := by decide +kernel
theorem firstChild_ok : firstChild.valid = true := by decide +kernel
theorem survivor_ok : survivor.valid = true := by decide +kernel
theorem discharge_ok : discharge.valid = true := by decide +kernel
theorem rowCell_ok : rowCell.valid = true := by decide +kernel

theorem costs :
    (transitive.script.length,selector.script.length,forward.script.length,
      firstChild.script.length,survivor.script.length,discharge.script.length,rowCell.script.length) =
    (1,4,5,4,3,1,4) := rfl

end Macros
end ChainSinz
