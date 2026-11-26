import Graffiti183.Polygon

namespace Graffiti183.Graph
variable {G : Graph n}

theorem inc_iff (hi : i<k) (ht : t<k) : inc k i t ↔ i=t ∨ t+1=i ∨ (i=0 ∧ t+1=k) := by
  unfold inc nextNode
  split <;> omega

theorem around {P : Nat → Prop} (ho : o<k) (start : P o)
    (succ : ∀ i, i<k → P i → P (nextNode k i)) : ∀ j, j<k → P j := by
  have all (m : Nat) (hm : m<k) : P (turn k o m) := by
    induction m with
    | zero => simpa [turn_zero ho] using start
    | succ m ih =>
      have h := succ _ (turn_lt ho (show m<k by omega)) (ih (by omega))
      rw [←turn_next ho (show m<k by omega)] at h
      simpa [nextNode,show m+1≠k by omega] using h
  intro j hj
  simpa [turn_offset ho hj] using all _ (offset_lt ho hj)

theorem claw_steps (cf : G.ClawFree) {u a b c : Fin n} (ua : G.Step u a)
    (ub : G.Step u b) (uc : G.Step u c) (ab : ¬G.Step a b)
    (ac : ¬G.Step a c) (bc : ¬G.Step b c) : False := by
  rcases ua with rfl | ua
  · exact ab ub
  rcases ub with rfl | ub
  · exact bc uc
  rcases uc with rfl | uc
  · exact ac (.inr (G.symm ua))
  exact cf _ _ _ _ ua ub uc (fun h => ab (.inl h)) (fun h => ac (.inl h))
    (fun h => bc (.inl h)) (fun h => ab (.inr h)) (fun h => ac (.inr h)) (fun h => bc (.inr h))

theorem Cycle.step_iff (C : G.Cycle k) (hi : i<k) (hj : j<k) :
    G.Step (C.pt i) (C.pt j) ↔ i=j ∨ near k i j := by
  unfold Step
  rw [C.edge _ _ hi hj]
  exact or_congr ⟨C.inj _ _ hi hj,congrArg C.pt⟩ Iff.rfl

def Cycle.Rep (C : G.Cycle k) (y : Fin n) (i j : Nat) :=
  ∀ t, t<k → (G.Step y (C.pt t) ↔ inc k i t ∨ inc k j t)

def Cycle.Present (C : G.Cycle k) (i j : Nat) := ∃ y, C.Rep y i j

theorem Cycle.Rep.swap {C : G.Cycle k} (r : C.Rep y i j) : C.Rep y j i :=
  fun t ht => (r t ht).trans or_comm

theorem Cycle.rep_rotate (C : G.Cycle k) (ho : o<k) (hi : i<k) (hj : j<k) :
    (C.rotate o ho).Rep y i j ↔ C.Rep y (turn k o i) (turn k o j) := by
  constructor
  · intro r t ht
    have q := r _ (offset_lt ho ht)
    have t' := turn_offset ho ht
    change G.Step y (C.pt (turn k o (offset k o t))) ↔ _ at q
    rw [←t',inc_rotate ho hi (offset_lt ho ht),inc_rotate ho hj (offset_lt ho ht)]
    exact q
  · intro r t ht
    exact (r _ (turn_lt ho ht)).trans (or_congr (inc_rotate ho hi ht) (inc_rotate ho hj ht))

theorem Cycle.present_rotate (C : G.Cycle k) (ho : o<k) (hi : i<k) (hj : j<k) :
    (C.rotate o ho).Present i j ↔ C.Present (turn k o i) (turn k o j) :=
  exists_congr fun _ => C.rep_rotate ho hi hj

theorem Cycle.rep_cycle (C : G.Cycle k) (hi : i<k) : C.Rep (C.pt i) i (nextNode k i) := by
  intro t ht
  rw [C.step_iff hi ht,inc_iff hi ht,inc_iff (next_lt hi) ht]
  unfold nextNode near consecutive
  split <;> omega

def Cycle.Represented (C : G.Cycle k) :=
  ∀ y, ∃ i, i<k ∧ ∃ j, j<k ∧ i≠j ∧ C.Rep y i j

theorem Cycle.represented_rotate (C : G.Cycle k) (all : C.Represented) (ho : o<k) :
    (C.rotate o ho).Represented := by
  intro y
  obtain ⟨i,hi,j,hj,ne,r⟩ := all y
  refine ⟨_,offset_lt ho hi,_,offset_lt ho hj,?_,(C.rep_rotate ho (offset_lt ho hi) (offset_lt ho hj)).mpr ?_⟩
  · intro e
    apply ne
    simpa [turn_offset ho hi,turn_offset ho hj] using congrArg (turn k o) e
  · simpa [turn_offset ho hi,turn_offset ho hj] using r

theorem Cycle.outside_step (C : G.Cycle k) (fr : ¬C.sites x) (ht : t<k) :
    G.Step x (C.pt t) ↔ G.Adj (C.pt t) x := by
  constructor
  · rintro (e|e)
    · exact (fr (e.symm ▸ C.mem ht)).elim
    · exact G.symm e
  · exact fun e => .inr (G.symm e)

private theorem trace_from_start (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (maximal : ∀ {j}, G.Line j → j<k) (fr : ¬C.sites x)
    (first : G.Step x (C.pt 0)) (last : ¬G.Step x (C.pt (k-1))) :
    ∃ j, j<k ∧ 1≠j ∧ C.Rep x 1 j := by
  let R := fun i => G.Step x (C.pt i)
  have triple {a b c} (ha : a<k) (hb : b<k) (hc : c<k)
      (ra : R a) (rb : R b) (rc : R c) (ab : ¬(a=b ∨ near k a b))
      (ac : ¬(a=c ∨ near k a c)) (bc : ¬(b=c ∨ near k b c)) : False :=
    claw_steps cf ra rb rc (fun e => ab ((C.step_iff ha hb).mp e))
      (fun e => ac ((C.step_iff ha hc).mp e)) (fun e => bc ((C.step_iff hb hc).mp e))
  have neighbor {i a b} (hi : i<k) (ha : a<k) (hb : b<k) (ri : R i)
      (ia : near k i a) (ib : near k i b) (ab : ¬(a=b ∨ near k a b)) : R a ∨ R b := by
    apply Classical.byContradiction
    intro h
    exact claw_steps cf ri.rev ((C.step_iff hi ha).mpr (.inr ia)) ((C.step_iff hi hb).mpr (.inr ib))
      (fun e => h (.inl e)) (fun e => h (.inr e)) (fun e => ab ((C.step_iff ha hb).mp e))
  have one : R 1 := (neighbor (i:=0) (a:=k-1) (b:=1) (by omega) (by omega) (by omega)
    first (by unfold near consecutive; omega) (by unfold near consecutive; omega)
    (by unfold near consecutive; omega)).resolve_left last
  by_cases two : R 2
  · have block (t) (ht : t<k) (r : R t) : t≤3 := by
      apply Nat.le_of_not_gt; intro h
      have nt : t≠k-1 := fun e => last (e ▸ r)
      exact triple (a:=0) (b:=2) (by omega) (by omega) ht first two r
        (by unfold near consecutive; omega) (by unfold near consecutive; omega) (by unfold near consecutive; omega)
    by_cases three : R 3
    · refine ⟨3,by omega,by omega,?_⟩
      intro t ht
      rw [inc_iff (by omega) ht,inc_iff (by omega) ht]
      change R t ↔ _
      exact ⟨fun r => by have := block t ht r; omega,fun h => by
        have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> assumption⟩
    · refine ⟨2,by omega,by omega,?_⟩
      intro t ht
      rw [inc_iff (by omega) ht,inc_iff (by omega) ht]
      change R t ↔ _
      exact ⟨fun r => by have := block t ht r; have nt : t≠3 := fun e => three (e ▸ r); omega,fun h => by
        have : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases this with rfl|rfl|rfl <;> assumption⟩
  · have ex : ∃ j, 3≤j ∧ j<k ∧ R j := by
      apply Classical.byContradiction
      intro h
      apply C.no_pair (o:=1) (by omega) maximal fr
        ⟨0,by omega,(C.outside_step fr (by omega)).mp first⟩ (by omega)
      intro t ht e
      have r : R t := (C.outside_step fr ht).mpr e
      have a : t<3 := by apply Nat.lt_of_not_ge; intro hh; exact h ⟨t,hh,ht,r⟩
      have b : t≠2 := fun e => two (e ▸ r)
      rw [inc_iff (by omega) ht]; omega
    obtain ⟨j,⟨lo,hj,rj⟩,least⟩ := exists_least ex
    have nj : j≠k-1 := fun e => last (e ▸ rj)
    have prev : ¬R (j-1) := by
      intro r
      by_cases h : j-1=2
      · exact two (h ▸ r)
      · have := least (j-1) ⟨by omega,by omega,r⟩; omega
    have rnext : R (j+1) := (neighbor (i:=j) (a:=j-1) (b:=j+1) hj (by omega) (by omega) rj
      (by unfold near consecutive; omega) (by unfold near consecutive; omega)
      (by unfold near consecutive; omega)).resolve_left prev
    refine ⟨j+1,by omega,by omega,?_⟩
    intro t ht
    rw [inc_iff (by omega) ht,inc_iff (by omega) ht]
    change R t ↔ _
    constructor
    · intro rt
      have nt : t≠k-1 := fun e => last (e ▸ rt)
      have nt2 : t≠2 := fun e => two (e ▸ rt)
      by_cases big : 3≤t
      · have := least t ⟨big,ht,rt⟩
        by_cases b : t≤j+1
        · omega
        · exact (triple (a:=0) (b:=j) (by omega) hj ht first rj rt
            (by unfold near consecutive; omega) (by unfold near consecutive; omega) (by unfold near consecutive; omega)).elim
      · omega
    · intro h
      have : t=0 ∨ t=1 ∨ t=j ∨ t=j+1 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> assumption

theorem Cycle.touching_rep (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (maximal : ∀ {j}, G.Line j → j<k) (fr : ¬C.sites x) (touch : G.closed C.sites x) :
    ∃ i, i<k ∧ ∃ j, j<k ∧ i≠j ∧ C.Rep x i j := by
  let R := fun i => G.Step x (C.pt i)
  obtain ⟨_,⟨t,_,ht,rfl⟩,s⟩ := touch
  have someR : R t := s.rev
  have gap : ∃ i, i<k ∧ ¬R i := by
    apply Classical.byContradiction
    intro h
    have each (i) (hi : i<k) : R i := Classical.byContradiction (fun no => h ⟨i,hi,no⟩)
    exact claw_steps cf (each 0 (by omega)) (each 2 (by omega)) (each 4 (by omega))
      (by rw [C.step_iff (by omega) (by omega)]; unfold near consecutive; omega)
      (by rw [C.step_iff (by omega) (by omega)]; unfold near consecutive; omega)
      (by rw [C.step_iff (by omega) (by omega)]; unfold near consecutive; omega)
  obtain ⟨i,hi,no,yes⟩ : ∃ i, i<k ∧ ¬R i ∧ R (nextNode k i) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,g⟩ := gap
    exact around (P:=fun j => ¬R j) hi g (fun j hj hj' e => h ⟨j,hj,hj',e⟩) t (by omega) someR
  let o := nextNode k i
  have ho : o<k := next_lt hi
  have back : turn k o (k-1)=i := by dsimp [o,turn,nextNode]; split <;> split <;> omega
  obtain ⟨j,hj,ne,r⟩ := trace_from_start (C.rotate o ho) hk cf maximal
    (by simpa [C.sites_rotate ho] using fr) (by simpa [Cycle.rotate,turn_zero ho] using yes)
    (by simpa [Cycle.rotate,back] using no)
  exact ⟨_,turn_lt ho (by omega),_,turn_lt ho hj,fun e => ne (turn_inj ho (by omega) hj e),
    (C.rep_rotate ho (by omega) hj).mp r⟩

private theorem separated_zero (hk : 7≤k) (hh : h<k) (ne : 0≠h) :
    ∃ a, a<k ∧ ∃ b, b<k ∧ (inc k 0 a ∨ inc k h a) ∧ (inc k 0 b ∨ inc k h b) ∧
      ¬(a=b ∨ near k a b) := by
  by_cases e : h=1
  · refine ⟨k-1,by omega,1,by omega,?_,?_,?_⟩
    · exact .inl ((inc_iff (by omega) (by omega)).mpr (by omega))
    · exact .inr (.inl e)
    · unfold near consecutive; omega
  by_cases f : h=k-1
  · refine ⟨0,by omega,k-2,by omega,.inl (.inl rfl),.inr ?_,?_⟩
    · rw [inc_iff hh (by omega)]; omega
    · unfold near consecutive; omega
  exact ⟨0,by omega,h,hh,.inl (.inl rfl),.inr (.inl rfl),by unfold near consecutive; omega⟩

theorem Cycle.Rep.separated {C : G.Cycle k} (hk : 7≤k) (hi : i<k) (hj : j<k)
    (ne : i≠j) (r : C.Rep x i j) :
    ∃ a b, C.sites a ∧ C.sites b ∧ G.Step x a ∧ G.Step x b ∧ ¬G.Step a b := by
  let h := offset k i j
  have hh : h<k := offset_lt hi hj
  have back : turn k i h=j := turn_offset hi hj
  have hn : 0≠h := fun e => ne (by rw [←back,←e,turn_zero hi])
  let D := C.rotate i hi
  have rr : D.Rep x 0 h := (C.rep_rotate hi (by omega) hh).mpr (by simpa [turn_zero hi,back] using r)
  obtain ⟨a,ha,b,hb,aa,bb,no⟩ := separated_zero hk hh hn
  refine ⟨D.pt a,D.pt b,C.mem (turn_lt hi ha),C.mem (turn_lt hi hb),
    (rr a ha).mpr aa,(rr b hb).mpr bb,fun e => no ((D.step_iff ha hb).mp e)⟩

theorem Cycle.represented (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (maximal : ∀ {j}, G.Line j → j<k) (con : G.Connected) : C.Represented := by
  have dom : G.Dominates C.sites := by
    intro z
    apply Classical.byContradiction
    intro missed
    obtain ⟨v,w,_,cv,_,nw,vw⟩ := con.boundary (a:=C.pt 0) (b:=z) trivial trivial
      (closed_self (C.mem (show 0<k by omega))) missed
    have fv : ¬C.sites v := fun m => nw ⟨v,m,.inr vw⟩
    obtain ⟨i,hi,j,hj,ne,r⟩ := C.touching_rep hk cf maximal fv cv
    obtain ⟨a,b,ha,hb,va,vb,ab⟩ := r.separated hk hi hj ne
    exact claw_steps cf va vb (.inr vw) ab (fun e => nw ⟨_,ha,e⟩) (fun e => nw ⟨_,hb,e⟩)
  intro x
  by_cases m : C.sites x
  · obtain ⟨i,_,hi,rfl⟩ := m
    have hi' : i<k := by omega
    exact ⟨i,hi',_,next_lt hi',by unfold nextNode; split <;> omega,C.rep_cycle hi'⟩
  · exact C.touching_rep hk cf maximal m (dom x)

theorem Cycle.dom_lower (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (dc : G.Conn D) (dd : G.Dominates D) : k ≤ card D + 2 := by
  let P := C.part 0 (k-1) (by omega) (by omega)
  have bp := P.bip.le_number
  rw [P.cardSites] at bp
  have := leaves_of_dominating dc dd
  have := crit.wall
  omega

end Graffiti183.Graph
