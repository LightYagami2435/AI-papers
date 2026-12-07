import ChainSinz.Forward

namespace ChainSinz
open LeanCNF.ResolutionBasics Macros Specialization
variable {V : Type} [DecidableEq V]
set_option maxHeartbeats 1600000

/-- The common high and low comparison of one step, on two aligned runs.
Wires are a,b,c,d, hi,lo, Hi,Lo in that order. -/
def cmpForward : Template := ⟨
  [[-1,3],[-2,4],[-5,1,2],[-3,7],[-4,7],[-6,1],[-6,2],[8,-3,-4]],
  [(0,3,3),(1,4,4),(2,8,1),(10,9,2),(5,0,1),(6,1,2),(7,12,-3),(14,13,-4)],
  [[-5,7],[-6,8]]⟩

def cmpReverse : Template := ⟨
  [[-1,3],[-2,4],[-7,5],[-8,6],[-5,1,2],[8,-3,-4],[-3,7],[-4,7],[-6,1],[-6,2]],
  [(2,4,5),(5,3,8),(6,10,7),(12,1,2),(13,11,4),(14,8,6),
   (7,10,7),(16,0,1),(17,11,3),(18,9,6)], [[-3,1],[-4,2]]⟩
theorem cmpForward_ok : cmpForward.valid = true := by decide +kernel
theorem cmpReverse_ok : cmpReverse.valid = true := by decide +kernel

abbrev Lane (V : Type) := Bit V × Bit V
def Ordered (db : Array (Clause V)) (l : Lane V) := Link db l.1 l.2
def Back (db : Array (Clause V)) (l : Lane V) := Link db l.2 l.1

structure Cmp (src : Array (Clause V)) (x y hi lo : Lane V) : Prop where
  highLeft : OrGate src x.1 y.1 hi.1
  lowLeft : AndGate src x.1 y.1 lo.1
  highRight : OrGate src x.2 y.2 hi.2
  lowRight : AndGate src x.2 y.2 lo.2

theorem Cmp.fwd {src db : Array (Clause V)} {k} {x y h l : Lane V} (c : Cmp src x y h l)
    (r : Segment src db k) (hx : Ordered db x) (hy : Ordered db y) :
    ∃ out, Segment db out 8 ∧ Ordered out h ∧ Ordered out l := by
  obtain ⟨out,run,goal⟩ := usePorts cmpForward_ok [x.1,y.1,x.2,y.2,h.1,l.1,h.2,l.2] db (by
    intro a ha; simp only [cmpForward,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact c.highLeft.elim.keep r
    · exact c.highRight.left.keep r
    · exact c.highRight.right.keep r
    · exact c.lowLeft.left.keep r
    · exact c.lowLeft.right.keep r
    · exact c.lowRight.intro.keep r)
  exact ⟨out,run,by simpa [Ordered,Link,substPorts,lit] using goal [-5,7] (by decide),
    by simpa [Ordered,Link,substPorts,lit] using goal [-6,8] (by decide)⟩

theorem Cmp.rev {src db : Array (Clause V)} {k} {x y h l : Lane V} (c : Cmp src x y h l)
    (r : Segment src db k) (hx : Ordered db x) (hy : Ordered db y)
    (hh : Back db h) (hl : Back db l) :
    ∃ out, Segment db out 10 ∧ Back out x ∧ Back out y := by
  obtain ⟨out,run,goal⟩ := usePorts cmpReverse_ok [x.1,y.1,x.2,y.2,h.1,l.1,h.2,l.2] db (by
    intro a ha; simp only [cmpReverse,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hh
    · exact hl
    · exact c.highLeft.elim.keep r
    · exact c.lowRight.intro.keep r
    · exact c.highRight.left.keep r
    · exact c.highRight.right.keep r
    · exact c.lowLeft.left.keep r
    · exact c.lowLeft.right.keep r)
  exact ⟨out,run,by simpa [Back,Link,substPorts,lit] using goal [-3,1] (by decide),
    by simpa [Back,Link,substPorts,lit] using goal [-4,2] (by decide)⟩

/-- A shared comparator schedule. Routing a lane is pure reindexing. Arbitrary
permutations may occur between comparator applications. -/
inductive Network (src : Array (Clause V)) : List (Lane V) → List (Lane V) → Nat → Prop
  | stop (xs) : Network src xs xs 0
  | route {xs ys zs k} (perm : xs.Perm ys) (rest : Network src ys zs k) :
      Network src xs zs k
  | compare {x y hi lo tail out k} (c : Cmp src x y hi lo)
      (rest : Network src (hi::lo::tail) out k) : Network src (x::y::tail) out (k+1)

/-- Establish all forward comparisons and retain enough for the backwards pass:
given reverse comparisons on the final lanes later in the DAG, recover reverse
comparisons on every original lane in ten resolutions per comparator. -/
theorem Network.transport {src db : Array (Clause V)} {xs ys : List (Lane V)} {count p}
    (net : Network src xs ys count) (prior : Segment src db p)
    (hin : ∀ x ∈ xs, Ordered db x) :
    ∃ mid, Segment db mid (8*count) ∧ (∀ y ∈ ys, Ordered mid y) ∧
      ∀ later q, Segment mid later q → (∀ y ∈ ys, Back later y) →
        ∃ final, Segment later final (10*count) ∧ ∀ x ∈ xs, Back final x := by
  induction net generalizing db p with
  | stop xs => exact ⟨db,.stay _ _,hin,fun later _ _ h => ⟨later,.stay _ _,h⟩⟩
  | route perm _ ih =>
    obtain ⟨mid,r,h,f⟩ := ih prior (fun x hx => hin x (perm.mem_iff.mpr hx))
    refine ⟨mid,r,h,?_⟩
    intro later q rl hr
    obtain ⟨out,last,back⟩ := f later q rl hr
    exact ⟨out,last,fun x hx => back x (perm.mem_iff.mp hx)⟩
  | @compare x y hi lo tail out count c rest ih =>
    have hx := hin x (by simp)
    have hy := hin y (by simp)
    obtain ⟨after,one,hHi,hLo⟩ := c.fwd prior hx hy
    obtain ⟨mid,r,sorted,ret⟩ := ih (prior.join one) (fun z hz => by
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hHi
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hLo
      · exact (hin z (by simp [hz])).keep one)
    have forwardRun := one.join r
    refine ⟨mid,by simpa [Nat.mul_succ,Nat.add_comm] using forwardRun,sorted,?_⟩
    intro later q rl hr
    obtain ⟨rear,last,back⟩ := ret later q rl hr
    let path := (forwardRun.join rl).join last
    obtain ⟨final,fin,bx,by'⟩ := c.rev (prior.join path) (hx.keep path) (hy.keep path)
      (back hi (by simp)) (back lo (by simp))
    refine ⟨final,by simpa [Nat.mul_succ] using last.join fin,?_⟩
    intro z hz; rcases List.mem_cons.mp hz with rfl|hz
    · exact bx
    rcases List.mem_cons.mp hz with rfl|hz
    · exact by'
    · exact (back z (by simp [hz])).keep fin

end ChainSinz
