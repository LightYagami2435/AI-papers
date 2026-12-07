import ChainSinz.Partition
import ChainSinz.Cover
import ChainSinz.Terminal
namespace ChainSinz.Bank
open LeanCNF.ResolutionBasics Specialization OddEven Macros
noncomputable section
set_option maxHeartbeats 700000

theorem rank_adjacent {n G v db} (hn : 0<n)
    (adj : Rel db (width (Budget.L n)) 1 (readVec n G (sorter (Budget.L n) (trim n v)).out)
      (readVec n G (sorter (Budget.L n) (trim n v)).out)) (i : Nat) :
    Link db (wire n G (ranked n v (i+1))) (wire n G (ranked n v i)) := by
  by_cases z : i=0
  · subst i; simp only [ranked,if_true,wire_inv,wire_bot]; left; exact ⟨ff,by simp,by simp⟩
  by_cases inside : i+1≤n
  · have b := (padded_width n hn).1
    have eq : i-1+1=i := by omega
    simpa only [ranked,show i+1≠0 by omega,z,if_false,if_pos inside,if_pos (show i≤n by omega),
      Nat.add_sub_cancel,readVec,eq] using adj (i-1) (by omega)
  · simp only [ranked,show i+1≠0 by omega,if_false,if_neg inside,wire_bot]
    left; exact ⟨ff,by simp,by simp⟩

theorem interval_scan {n G u v a z es db} (part : Partition a z es)
    (small : ∀ e∈es,e.live≤1)
    (U : ∀ i, Link db (wire n G (ranked n u (i+1))) (wire n G (ranked n u i)))
    (D : ∀ i, Link db (wire n G (ranked n v (i+1))) (wire n G (ranked n v i)))
    (good : ∀ e∈es, Good n G db u v e) (acc : Expr) (need : scanKeys acc es ⊆ G)
    (prior : Segment (seed n G) db t)
    (start : Link db (wire n G acc) (neg (wire n G (ranked n v a))))
    (cover : Available db [wire n G (fullPrefix acc es)]) :
    ∃ out, Segment db out (7*es.length) ∧ Available out [wire n G acc,wire n G (ranked n u a)] ∧
      ∀ e∈es, Link out (wire n G (ranked n v e.start)) (wire n G (ranked n u e.start)) := by
  induction part generalizing acc db t with
  | nil =>
    exact ⟨db,.stay _ _,ready_mono (by intro x hx; simp at hx ⊢; tauto) cover,by simp⟩
  | @cons a z e es eq rest ih =>
    let next := acc.join e.guard
    let g := wire n G e.guard; let p := wire n G acc; let p' := wire n G next
    let up := fun i => wire n G (ranked n u i); let dn := fun i => wire n G (ranked n v i)
    let b := a+e.live
    have gate := wire_join (n:=n) (G:=G) (a:=acc) (b:=e.guard) (need (by simp [scanKeys,joinKey]))
    have low := (good e (by simp)).1; have high := (good e (by simp)).2
    rw [eq] at low high
    have stp (v : Nat → Bit (BankVars n G)) (h : ∀ i, Link db (v (i+1)) (v i)) : Link db (v b) (v a) := by
      have := small e (by simp)
      rcases (show e.live=0 ∨ e.live=1 by omega) with z|o
      · simp only [b,z,Nat.add_zero]; exact link_self ..
      · simpa only [b,o] using h a
    obtain ⟨m,r,push⟩ := usePorts prefixStep_ok [p,dn a,dn b,p',g] db (by
      intro c hc; simp only [prefixStep,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl
      · exact start
      · exact stp dn D
      · exact gate.elim.keep prior
      · exact high)
    have H : Link m p' (neg (dn b)) := by simpa [Link,substPorts,lit] using push [-4,-3] (by decide)
    obtain ⟨mid,s,here,tail⟩ := ih (fun x hx => small x (by simp [hx])) (fun i => (U i).keep r) (fun i => (D i).keep r)
      (fun x hx => (good x (by simp [hx])).keep r) next ((Finset.subset_insert ..).trans need)
      (prior.join r) H (cover.keep r)
    let path := r.join s
    obtain ⟨out,f,goals⟩ := usePorts returnStep_ok [p,up b,up a,p',g,dn a] mid (by
      intro c hc; simp only [returnStep,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl
      · exact here
      · exact (stp up U).keep path
      · exact gate.elim.keep (prior.join path)
      · exact low.keep path
      · exact start.keep path)
    refine ⟨out,segment_le (path.join f) ?_,by simpa [substPorts,lit] using goals [1,3] (by decide),?_⟩
    · change 3+7*es.length+4≤7*(es.length+1); omega
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · rw [eq]; simpa [Link,substPorts,lit] using goals [-6,3] (by decide)
      · exact (tail x hx).keep f

theorem sorted_pad {n G v} (hn : 0<n) (need : (sorter (Budget.L n) (trim n v)).need ⊆ G)
    (i : Nat) (lo : n≤i) (hi : i<width (Budget.L n)) :
    wire n G ((sorter (Budget.L n) (trim n v)).out i)=ff := by
  have z := sorter_zero n (Budget.L n) G (trim n v) n (Nat.le_of_lt (padded_width n hn).1) need
    (fun j hj _ => by simp only [trim,if_neg (show ¬ j<n by omega)]; rfl) i lo hi
  unfold wire; rw [z,lift_ff]

private theorem dead_row {V : Type} [DecidableEq V] {db : Array (Clause V)} {g a b : Bit V}
    (lo : Link db g a) (ord : Link db a b) (hi : Link db g (neg b)) :
    ∃ out, Segment db out 2 ∧ Available out [neg g] := by
  obtain ⟨m,r,gb⟩ := link_step db lo ord
  obtain ⟨out,s,dead⟩ := link_step m gb (c:=neg g) (by simpa only [Specialization.neg_neg] using link_contra.mpr (hi.keep r))
  refine ⟨out,r.join s,?_⟩
  simpa [Link,Available] using dead

def scanCost (n d : Nat) := 1024*Budget.remainder n + 18*sortCount (Budget.L n)+(2*d+14)*2^d

/-- Terminal rank histories yield literal-level flatness and reject every zero-length interval. -/
theorem terminal_flat {n G d} (hn : 0<n) (v : Mat) (h : Book d) (gkeys : h.guards Expr.bot.inv ⊆ G)
    (scan : scanKeys .bot (h.entries Expr.bot.inv) ⊆ G) (keys : finishKeys n v⊆G)
    (part : Partition 0 (n+1) (h.entries Expr.bot.inv)) (small : ∀ e∈h.entries Expr.bot.inv,e.live≤1)
    {db} (prior : Segment (seed n G) db t) (ord : ∀ j<n, Link db (wire n G (v 0 j)) (wire n G (v 1 j)))
    (good : ∀ e∈h.entries Expr.bot.inv, Good n G db (v 0) (v 1) e) :
    ∃ out, Segment db out (scanCost n d) ∧
      (∀ j<n, Flat out (neg ff) (wire n G (v 0 j)) (wire n G (v 1 j))) ∧
      (∀ e∈h.entries Expr.bot.inv, e.live=0 → Available out [neg (wire n G e.guard)]) ∧
      h.Sides n G out Expr.bot.inv := by
  let a := trim n (v 0); let b := trim n (v 1); let L := Budget.L n
  let x := (sorter L a).out; let y := (sorter L b).out; let P := sortedNet L a b
  have ax : (sorter L a).need⊆G := Finset.subset_union_right.trans (Finset.subset_union_left.trans keys)
  have ay : (sorter L b).need⊆G := Finset.subset_union_right.trans keys
  have ap : P.plan.req Expr.bot.inv ⊆ G := Finset.subset_union_left.trans (Finset.subset_union_left.trans keys)
  obtain ⟨m,r,rankOrd,back⟩ := P.plan.transport ap prior (by
    intro p hp; obtain ⟨i,_,rfl⟩ := in_ports.mp hp; by_cases hi : i<n
    · simpa only [Ordered,Diagram.lane,a,b,trim,if_pos hi] using ord i hi
    · simp only [Ordered,Diagram.lane,a,b,trim,if_neg hi]; exact link_self ..)
  obtain ⟨m₁,r₁,adjA⟩ := padded_sort_certificate hn (sorter_wire n L G a ax) (prior.join r)
  obtain ⟨m₂,r₂,adjB⟩ := padded_sort_certificate hn (sorter_wire n L G b ay) ((prior.join r).join r₁)
  let run := (r.join r₁).join r₂
  obtain ⟨m₃,c,covered⟩ := book_covered h gkeys scan (prior.join run)
  let p := run.join c
  obtain ⟨m₄,f,_,fl⟩ := interval_scan part small
    (fun i => (rank_adjacent hn adjA i).keep (r₂.join c)) (fun i => (rank_adjacent hn adjB i).keep c)
    (fun e he => (good e he).keep p) .bot scan (prior.join p) (by
      left; exact ⟨ff,by simp,by simp⟩) covered
  let thenRun := ((r₁.join r₂).join c).join f
  obtain ⟨m₅,s,raw⟩ := back m₄ _ thenRun (by
    intro q hq; obtain ⟨i,hi,rfl⟩ := in_ports.mp hq
    by_cases live : i<n
    · obtain ⟨e,he,idx⟩ := part.find small (i+1) (by omega) (by omega)
      have flat := fl e he
      simpa only [idx,ranked,show i+1≠0 by omega,if_false,if_pos (show i+1≤n by omega),Nat.add_sub_cancel]
        using flat
    · change Link _ (wire n G (y i)) (wire n G (x i))
      rw [sorted_pad hn ay i (by omega) hi,sorted_pad hn ax i (by omega) hi]; exact link_self ..)
  let path := (p.join f).join s
  obtain ⟨m₆,j,dead⟩ := list_gather m₅ (h.entries Expr.bot.inv) 2 (fun e later => e.live=0 → Available later [neg (wire n G e.guard)])
    (fun _ _ _ _ rr imp eq => (imp eq).keep rr) (by
      intro e he later cost rr; by_cases pad : e.live=0
      · let chain := path.join rr
        have ga := (good e he).keep chain
        have negD := ga.2; rw [pad,Nat.add_zero] at negD
        have ords : Link m (wire n G (ranked n (v 0) e.start)) (wire n G (ranked n (v 1) e.start)) := by
          by_cases z : e.start=0
          · simp only [ranked,if_pos z]; exact link_self ..
          by_cases real : e.start≤n
          · simp only [ranked,if_neg z,if_pos real]
            have upper := (padded_width n hn).1
            exact rankOrd (x (e.start-1),y (e.start-1)) ((in_ports (k:=width L) (a:=x) (b:=y)).mpr ⟨_,by dsimp [L]; omega,rfl⟩)
          · simp only [ranked,if_neg z,if_neg real]; exact link_self ..
        obtain ⟨o,t,ans⟩ := dead_row ga.1 (ords.keep ((thenRun.join s).join rr)) negD
        exact ⟨o,t,fun _ => ans⟩
      · exact ⟨later,.stay _ _,fun z => (pad z).elim⟩)
  obtain ⟨out,u,side⟩ := h.proveSides _ gkeys (prior.join (path.join j))
  refine ⟨out,segment_le ((path.join j).join u) ?_,?_,fun e he eq => (dead e he eq).keep u,side⟩
  · rw [Book.entries_size]; unfold scanCost
    have pc := P.cost; dsimp [L] at pc; change 8*_+512*_+512*_+5*_+7*_+10*_+2*_+2*d*_≤_
    nlinarith only [pc]
  · intro i hi
    have r := raw (a i,b i) ((in_ports (k:=width L) (a:=a) (b:=b)).mpr ⟨i,hi.trans (padded_width n hn).1,rfl⟩)
    simpa only [Flat,Back,Link,Available,Specialization.neg_neg,List.toFinset_cons,Finset.insert_idem,Diagram.lane,a,b,trim,if_pos hi] using r.keep (j.join u)

end
end ChainSinz.Bank
