import ChainSinz.Schedule

namespace ChainSinz.Bank
open OddEven
noncomputable section
def ports (k : Nat) (a b : Vec) : Ports := (Finset.range k).image fun i => (a i,b i)
@[simp] theorem in_ports {k a b q} : q∈ports k a b ↔ ∃ i<k, (a i,b i)=q := by simp [ports]

private def bunch (k : Nat) (f : Nat → Ports) : Ports := (Finset.range k).biUnion f
@[simp] private theorem in_bunch {k f q} : q∈bunch k f ↔ ∃ i<k, q∈f i := by simp [bunch]
private theorem bunch_succ (k : Nat) (f : Nat → Ports) : bunch (k+1) f = bunch k f ∪ f k := by
  ext x; simp only [in_bunch,Finset.mem_union]; constructor
  · rintro ⟨i,hi,h⟩; by_cases eq : i=k; subst i; exact Or.inr h; exact Or.inl ⟨i,by omega,h⟩
  · rintro (⟨i,hi,h⟩|h); exact ⟨i,by omega,h⟩; exact ⟨k,by omega,h⟩

structure Net (xs ys : Ports) (k : Nat) where
  plan : Diagram xs ys
  cost : plan.count ≤ k

namespace Net
def idle (x : Ports) : Net x x 0 := ⟨.idle x,le_rfl⟩
def route (p : Net x y k) (eq : x=u) (eq' : y=v) : Net u v k := ⟨.route p.plan eq eq',p.cost⟩
def seq (p : Net x y k) (q : Net y z l) : Net x z (k+l) := ⟨.seq p.plan q.plan,Nat.add_le_add p.cost q.cost⟩
def par (p : Net x y k) (q : Net u v l) : Net (x∪u) (y∪v) (k+l) := ⟨.par p.plan q.plan,Nat.add_le_add p.cost q.cost⟩
def family (k : Nat) (f h : Nat → Ports) (p : ∀ i, Net (f i) (h i) 1) : Net (bunch k f) (bunch k h) k :=
  match k with
  | 0 => (idle ∅).route (by simp [bunch]) (by simp [bunch])
  | k+1 => ((family k f h p).par (p k)).route (bunch_succ k f).symm (bunch_succ k h).symm
end Net

private theorem stride (k : Nat) (a b : Vec) :
    ports (2*k) a b = ports k (fun i => a (2*i)) (fun i => b (2*i)) ∪
      ports k (fun i => a (2*i+1)) (fun i => b (2*i+1)) := by
  ext x; simp only [in_ports,Finset.mem_union]; constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases eq : i%2=0
    · exact Or.inl ⟨i/2,by omega,by rw [show 2*(i/2)=i by omega]⟩
    · exact Or.inr ⟨i/2,by omega,by rw [show 2*(i/2)+1=i by omega]⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩); exact ⟨2*i,by omega,rfl⟩; exact ⟨2*i+1,by omega,rfl⟩

private def wovenNet (m : Nat) (hm : 0<m) (e o f q : Vec) :
    Net (ports m e f ∪ ports m o q) (ports (2*m) (weave m e o).out (weave m f q).out) (m-1) := by
  let x := fun i => (e (i+1), f (i+1))
  let y := fun i => (o i,q i)
  let ends : Ports := {(e 0,f 0), y (m-1)}
  let P := Net.family (m-1) (fun i => {x i,y i}) (fun i => {hi (x i) (y i),lo (x i) (y i)})
    (fun i => ⟨.compare _ _,le_rfl⟩)
  have p := (Net.idle ends).par P
  rw [Nat.zero_add] at p
  apply p.route
  · ext z; simp only [ends,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,in_bunch,in_ports]
    constructor
    · rintro ((rfl|rfl)|⟨i,ih,rfl|rfl⟩)
      · exact Or.inl ⟨0,hm,rfl⟩
      · exact Or.inr ⟨m-1,by omega,rfl⟩
      · exact Or.inl ⟨i+1,by omega,rfl⟩
      · exact Or.inr ⟨i,by omega,rfl⟩
    · rintro (⟨i,ih,rfl⟩|⟨i,ih,rfl⟩)
      · cases i with
        | zero => exact Or.inl (Or.inl rfl)
        | succ i => exact Or.inr ⟨i,by omega,Or.inl rfl⟩
      · by_cases eq : i=m-1
        · subst i; exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨i,by omega,Or.inr rfl⟩
  · ext z; simp only [ends,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,in_bunch,in_ports]
    constructor
    · rintro ((rfl|rfl)|⟨i,ih,rfl|rfl⟩)
      · exact ⟨2*0,by omega,by simp [weave,show ¬2*m≤0 by omega]⟩
      · exact ⟨2*(m-1)+1,by omega,by simp [weave_odd hm (show m-1<m by omega),y]⟩
      · exact ⟨2*i+1,by omega,by simp [weave_odd hm (show i<m by omega),show i≠m-1 by omega,hi,x,y]⟩
      · exact ⟨2*(i+1),by omega,by simp [weave_even hm (show i+1<m by omega),lo,x,y]⟩
    · rintro ⟨i,ih,rfl⟩
      let j := i/2
      have jh : j<m := by dsimp [j]; omega
      by_cases par : i%2=0
      · rw [show i=2*j by dsimp [j]; omega,weave_even hm jh,weave_even hm jh]
        by_cases zero : j=0
        · simp [zero]
        · exact Or.inr ⟨j-1,by omega,Or.inr (by simp [zero,lo,x,y,show j-1+1=j by omega])⟩
      · rw [show i=2*j+1 by dsimp [j]; omega,weave_odd hm jh,weave_odd hm jh]
        by_cases last : j=m-1
        · left; right; simp [last,y]
        · exact Or.inr ⟨j,by omega,Or.inl (by simp [last,x,y,hi])⟩

def mergedNet (d : Nat) (a b c f : Vec) : Net (ports (width d) a c ∪ ports (width d) b f)
    (ports (2*width d) (merge d a b).out (merge d c f).out) (mergeCount d) := by
  induction d generalizing a b c f with
  | zero =>
    let x := (a 0,c 0); let y := (b 0,f 0)
    apply (show Net {x,y} {hi x y,lo x y} 1 from ⟨.compare _ _,le_rfl⟩).route
    · ext z; simp [ports,x,y]
    · ext z; simp [ports,Finset.range_add_one,merge,cmp0,hi,lo,x,y,or_comm]
  | succ d ih =>
    let ev := fun (s : Vec) (i : Nat) => s (2*i)
    let od := fun (s : Vec) (i : Nat) => s (2*i+1)
    let s := (ih (ev a) (ev b) (ev c) (ev f)).par (ih (od a) (od b) (od c) (od f))
    let next := wovenNet (width (d+1)) (width_pos _) (merge d (ev a) (ev b)).out (merge d (od a) (od b)).out
      (merge d (ev c) (ev f)).out (merge d (od c) (od f)).out
    have seed := s.route (u:=ports (width (d+1)) a c ∪ ports (width (d+1)) b f) (by
      rw [width_succ,stride _ a c,stride _ b f]; dsimp only [ev,od]; ac_rfl) (v:=ports (width (d+1)) (merge d (ev a) (ev b)).out (merge d (ev c) (ev f)).out ∪ ports (width (d+1)) (merge d (od a) (od b)).out (merge d (od c) (od f)).out) (by rw [width_succ])
    simpa only [mergeCount,two_mul] using seed.seq next

def sortedNet (d : Nat) (a b : Vec) : Net (ports (width d) a b) (ports (width d) (sorter d a).out (sorter d b).out) (sortCount d) := by
  induction d generalizing a b with
  | zero => exact Net.idle _
  | succ d ih =>
    let c := fun i => a (width d+i); let f := fun i => b (width d+i)
    let halves := (ih a b).par (ih c f)
    let join := mergedNet d (sorter d a).out (sorter d c).out (sorter d b).out (sorter d f).out
    have p := halves.seq join
    have s := p.route (u:=ports (width (d+1)) a b) (by
      ext z; simp only [Finset.mem_union,in_ports]; rw [width_succ]
      constructor
      · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨width d+i,by omega,rfl⟩
      · rintro ⟨i,hi,rfl⟩; by_cases lo : i<width d
        · exact Or.inl ⟨i,lo,rfl⟩
        · exact Or.inr ⟨i-width d,by omega,by simp [c,f,show width d+(i-width d)=i by omega]⟩)
      (v:=ports (width (d+1)) (sorter (d+1) a).out (sorter (d+1) b).out) (by rw [width_succ]; rfl)
    simpa only [sortCount,two_mul] using s

end
end ChainSinz.Bank
