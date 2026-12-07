import ChainSinz.SortDiagram
import ChainSinz.ZeroLanes
import ChainSinz.Labels
import ChainSinz.SortCost
import ChainSinz.Lookup
import ChainSinz.InputBridge

namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven
noncomputable section

/-- Every leaf is an absolute starting rank and a remaining live interval length.
The index counts the selectors already fixed, in chronological order. -/
inductive Book : Nat → Type
  | leaf (a t : Nat) : Book 0
  | fork {d} (s : Expr) (l r : Book d) : Book (d+1)

namespace Book
def grow (k : Nat) (s : Expr) : {d : Nat} → Book d → Book (d+1)
  | _, .leaf a t => .fork s (.leaf a (min t k)) (.leaf (a+min t k) (t-k))
  | _, .fork b l r => .fork b (grow k s l) (grow k s r)

def select (f : Nat → Nat → Expr) : {d : Nat} → Book d → Circuit Expr
  | _, .leaf a t => ⟨f a t,∅⟩
  | _, .fork b l r =>
    let l' := select f l; let r' := select f r
    let x := b.inv.meet l'.out; let y := b.meet r'.out
    ⟨x.join y,(l'.need ∪ r'.need) ∪ {x,y,joinKey x y}⟩

theorem select_size {d} (h : Book d) (f) : (h.select f).need.card+3 ≤ 3*2^d := by
  induction h with
  | leaf => simp [select]
  | fork b l r ih₁ ih₂ =>
    dsimp only [select]
    have t := Finset.card_union_le (l.select f).need (r.select f).need
    have small (a b c : Expr) : ({a,b,c} : Requests).card≤3 :=
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ Finset.card_le_two)
    apply (Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add t (small ..))) _).trans
    rw [pow_succ]; omega

def guards (g : Expr) : {d : Nat} → Book d → Requests
  | _, .leaf .. => ∅
  | _, .fork b l r =>
    let x := g.meet b.inv; let y := g.meet b
    ({x,y} ∪ l.guards x) ∪ r.guards y

theorem guards_size {d} (h : Book d) (g) : (h.guards g).card+2 ≤ 2*2^d := by
  induction h generalizing g with
  | leaf => simp [guards]
  | fork b l r ih₁ ih₂ =>
    dsimp only [guards]
    apply (Nat.add_le_add_right ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add_right Finset.card_le_two _)) _)) _).trans
    have a := ih₁ (g.meet b.inv); have z := ih₂ (g.meet b); rw [pow_succ]; omega
structure Entry where
  guard : Expr
  start : Nat
  live : Nat
  deriving DecidableEq

def entries (g : Expr) : {d : Nat} → Book d → List Entry
  | _, .leaf a t => [⟨g,a,t⟩]
  | _, .fork s l r => l.entries (g.meet s.inv) ++ r.entries (g.meet s)

theorem entries_size {d} (h : Book d) (g) : (h.entries g).length = 2^d := by
  induction h generalizing g with
  | leaf => rfl
  | fork s l r il ir => rw [entries,List.length_append,il,ir,pow_succ]; omega

def choices : {d : Nat} → Book d → List Expr
  | _, .leaf .. => []
  | _, .fork s l _ => s :: l.choices
@[simp] theorem choices_length {d} (h : Book d) : h.choices.length=d := by
  induction h with
  | leaf => rfl
  | fork s l r il ir => simp [choices,il]
end Book

def trim (n : Nat) (v : Vec) : Vec := fun j => if j<n then v j else .bot
def ranked (n : Nat) (v : Vec) (r : Nat) : Expr :=
  if r=0 then Expr.bot.inv else if r≤n then (sorter (Budget.L n) (trim n v)).out (r-1) else .bot
def initial (n : Nat) : Mat := fun i j =>
  if i=0 then .bot else if i=n+1 then Expr.bot.inv else .input ((i-1)*n+j+1)
def old (q : Nat) (v : Mat) (i : Nat) := v (min i (q+1))
def term (q : Nat) (s : Expr) (v : Mat) : Mat := fun i j => s.meet (old q v (half q+i) j)
def nextMat (q : Nat) (s : Expr) (v : Mat) : Mat := fun i j => (old q v i j).join (term q s v i j)
def cells (n q : Nat) (s : Expr) (v : Mat) : Requests :=
  tab n fun j => tab (half q+1) fun i => {term q s v i j, joinKey (old q v i j) (term q s v i j)}

theorem cells_size (n q s v) : (cells n q s v).card ≤ 2*n*(half q+1) := by
  exact (tab_size n _ _ (fun _ _ => tab_size _ 2 _ (fun _ _ => Finset.card_le_two))).trans (by ring_nf; rfl)

def hop (n : Nat) (g : Expr) (a b : Vec) :=
  (sortedNet (Budget.L n) (trim n a) (trim n b)).plan.req g

theorem hop_size (n g a b) : (hop n g a b).card ≤ 6*sortCount (Budget.L n) :=
  (Diagram.req_size ..).trans (Nat.mul_le_mul_left 6 (Net.cost _))

def extra (n q : Nat) (s : Expr) (v w : Mat) : Requests :=
  let k := half q
  ((hop n (.inv .bot) (v 0) (w 0) ∪ hop n (.inv .bot) (w k) (v (q+1))) ∪
    hop n s (v k) (w 0)) ∪ hop n s.inv (w k) (v k)

theorem extra_size (n q s v w) : (extra n q s v w).card ≤ 24*sortCount (Budget.L n) := by
  unfold extra
  apply (Finset.card_union_le ..).trans
  apply (Nat.add_le_add (Finset.card_union_le ..) (hop_size ..)).trans
  apply (Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le ..) (hop_size ..)) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (hop_size ..) (hop_size ..)) _) _).trans
  omega

def selector (n q : Nat) (v : Mat) {d} (h : Book d) :=
  h.select fun a t => ranked n (v (half q)) (a + min t (half q))

def suffixKeys (g : Expr) : List Expr → Requests
  | [] => ∅
  | s::ss => insert (g.meet s.inv) (suffixKeys (g.meet s.inv) ss ∪ suffixKeys g ss)

theorem suffix_size (g : Expr) (ss : List Expr) : (suffixKeys g ss).card+1 ≤ 2^ss.length := by
  induction ss generalizing g with
  | nil => simp [suffixKeys]
  | cons s ss ih =>
    simp only [suffixKeys,List.length_cons,pow_succ]
    apply (Nat.add_le_add_right ((Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _).trans
    have l := ih (g.meet s.inv); have r := ih g; omega

def scanKeys (a : Expr) : List Book.Entry → Requests
  | [] => ∅
  | e::es => insert (joinKey a e.guard) (scanKeys (a.join e.guard) es)
theorem scan_size (a : Expr) (es : List Book.Entry) : (scanKeys a es).card≤es.length := by
  induction es generalizing a with
  | nil => simp [scanKeys]
  | cons e es ih => exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (ih _))

def historyKeys {d} (h : Book d) := suffixKeys Expr.bot.inv h.choices.reverse ∪ scanKeys .bot (h.entries Expr.bot.inv)
theorem history_size {d} (h : Book d) : (historyKeys h).card ≤ 2*2^d := by
  apply (Finset.card_union_le ..).trans
  have s := suffix_size Expr.bot.inv h.choices.reverse
  have p := scan_size .bot (h.entries Expr.bot.inv)
  rw [List.length_reverse,Book.choices_length] at s; rw [Book.entries_size] at p
  omega

def finishKeys (n : Nat) (v : Mat) :=
  (hop n (.inv .bot) (v 0) (v 1) ∪ (sorter (Budget.L n) (trim n (v 0))).need) ∪
    (sorter (Budget.L n) (trim n (v 1))).need

/-- One global gate request set for all selectors, guarded rank transfers,
history guards, bisection cells and both terminal sorted boundaries. -/
def allKeys (n q : Nat) (v : Mat) {d : Nat} (h : Book d) : Requests :=
  let g := h.guards (.inv .bot)
  if q=0 then (g ∪ historyKeys h) ∪ finishKeys n v else
    let sel := selector n q v h
    let w := nextMat q sel.out v
    (((g ∪ sel.need) ∪ cells n q sel.out v) ∪ extra n q sel.out v w) ∪
      allKeys n (q/2) w (h.grow (half q) sel.out)
termination_by q
decreasing_by omega

def Agrees (n q : Nat) (G : Requests) (v : Mat) (w : Matrix (BankVars n G)) :=
  ∀ i≤q+1, ∀ j<n, wire n G (v i j)=w i j

theorem initial_agrees (n : Nat) (G : Requests) :
    Agrees n n G (initial n) (physical n (build n G).gates.size) := by
  intro i hi j hj
  by_cases z : i=0
  · simp [initial,physical,vertical,z,wireBit]
  by_cases e : i=n+1
  · simp [initial,physical,vertical,e,wireBit]
  let id := (i-1)*n+j+1
  have mul := Nat.mul_le_mul_right n (show i-1+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at mul
  have pos : 0<id := by dsimp [id]; omega
  have lim : id≤base n := by unfold base; dsimp [id]; omega
  simp [initial,physical,vertical,z,e,wireBit,Wire.atom,wire,eval,← show id=(i-1)*n+j+1 from rfl,pos,lim,liftRaw,varAt,show ¬base n<id by omega]

def tower (n q : Nat) (v : Mat) {d} (h : Book d) (G : Requests) (need : allKeys n q v h ⊆ G)
    (w : Matrix (BankVars n G)) (same : Agrees n q G v w) : Stages (seed n G) n q w := by
  by_cases stop : q=0
  · subst q; exact .last w
  · let s := (selector n q v h).out
    let z := nextMat q s v
    rw [allKeys,if_neg stop] at need
    have has : cells n q s v ⊆ G := Finset.subset_union_right.trans
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans need))
    have localKeys (j : Nat) (hj : j<n) (i : Nat) (hi : i≤half q) :=
      (tab_sub (Nat.lt_succ_of_le hi) (fun i => ({term q s v i j,joinKey (old q v i j) (term q s v i j)} : Requests))).trans
        ((tab_sub hj _).trans has)
    have oldEq (i j : Nat) (hj : j<n) : wire n G (old q v i j) = pad q w i j :=
      same _ (Nat.min_le_right ..) j hj
    apply Stages.layer stop (wire n G s) (fun i => readVec n G (z i)) (fun i => readVec n G (term q s v i))
    · intro j hj i hi; rw [← oldEq _ j hj]; apply wire_meet; apply localKeys j hj i hi; simp [term,old]
    · intro j hj i hi; rw [← oldEq _ j hj]; apply wire_join; apply localKeys j hj i hi; simp [joinKey]
    · exact tower n (q/2) z (h.grow (half q) s) G (Finset.subset_union_right.trans need)
        _ (fun _ _ _ _ => rfl)
termination_by q
decreasing_by omega

def requests (n : Nat) := allKeys n n (initial n) (.leaf 0 (n+1))
def bank (n : Nat) := build n (requests n)
def physicalTower (n : Nat) : Stages (seed n (requests n)) n n (physical n (bank n).gates.size) :=
  tower n n (initial n) (.leaf 0 (n+1)) _ (Finset.Subset.refl _) _ (initial_agrees n _)

end
end ChainSinz.Bank
