import Graffiti183.Bags

namespace Graffiti183.Graph
variable {G : Graph n}

/-- A shortcut over one bag makes a connected dominating set with at most k−3 vertices. -/
private theorem no_two_zero (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (maximal : ∀ {j}, G.Line j → j<k) (cover : C.BagCover)
    (a : C.Bag 0 x) (b : C.Bag 2 y) (xy : G.Step x y) : False := by
  let A := segment C.pt 3 (k-5)
  let D := ins x (ins y A)
  have mem (t) (lo : 3≤t) (hi : t+2<k) : A (C.pt t) := ⟨_,lo,by omega,rfl⟩
  have ca : G.Conn A := C.subconn (by omega) (by omega)
  have cy := ca.add_step (mem 3 (by omega) (by omega))
    ((b 3 (by omega)).mpr (by unfold near consecutive; omega)).rev
  have cd : G.Conn D := cy.add_step (show ins y A y from .inl rfl) xy.rev
  have dom : G.Dominates D := by
    intro z
    obtain ⟨h,hh,r⟩ := cover z
    by_cases close : 0=h ∨ near k 0 h
    · exact ⟨x,.inl rfl,C.bags_close hk crit.clawfree maximal (by omega) hh a r close⟩
    by_cases two : h=2
    · exact ⟨y,.inr (.inl rfl),C.bags_close hk crit.clawfree maximal (by omega) hh b r (.inl two.symm)⟩
    by_cases end' : h+2=k
    · exact ⟨C.pt (h-1),.inr (.inr (mem _ (by omega) (by omega))),
        ((r _ (by omega)).mpr (by unfold near consecutive; omega)).rev⟩
    · unfold near consecutive at close
      exact ⟨C.pt h,.inr (.inr (mem _ (by omega) (by omega))),((r _ hh).mpr (.inl rfl)).rev⟩
  have low := C.dom_lower hk crit cd dom
  have h1 : card D ≤ card (ins y A)+1 := card_ins_le _ _
  have h2 := card_ins_le y A
  have h3 : card A=k-5 := C.subcard (by omega)
  omega

theorem Cycle.no_two (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (maximal : ∀ {j}, G.Line j → j<k) (cover : C.BagCover) (hi : i<k)
    (a : C.Bag i x) (b : C.Bag (turn k i 2) y) (e : G.Step x y) : False :=
  no_two_zero (C.rotate i hi) hk crit maximal (C.bagCover_rotate hi cover)
    ((C.bag_rotate hi (by omega)).mpr (by simpa [turn_zero hi] using a))
    ((C.bag_rotate hi (by omega)).mpr b) e

private theorem no_distant_zero (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (lo : 3≤h) (hi : h+3≤k) (a : C.Bag 0 x) (b : C.Bag h y) (xy : G.Step x y) : False := by
  have left := (a (k-1) (by omega)).mpr (by unfold near consecutive; omega)
  have right := (a 1 (by omega)).mpr (by unfold near consecutive; omega)
  apply claw_steps cf left right xy
  · rw [C.step_iff (by omega) (by omega)]; unfold near consecutive; omega
  · intro e
    have := (b (k-1) (by omega)).mp e.rev
    unfold near consecutive at this; omega
  · intro e
    have := (b 1 (by omega)).mp e.rev
    unfold near consecutive at this; omega

theorem Cycle.bag_edges (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (maximal : ∀ {j}, G.Line j → j<k) (cover : C.BagCover)
    (hi : i<k) (hj : j<k) (a : C.Bag i x) (b : C.Bag j y) (xy : G.Step x y) :
    i=j ∨ near k i j := by
  let h := offset k i j
  let D := C.rotate i hi
  have hh : h<k := offset_lt hi hj
  have back : turn k i h=j := turn_offset hi hj
  have a' : D.Bag 0 x := (C.bag_rotate hi (by omega)).mpr (by simpa [turn_zero hi] using a)
  have b' : D.Bag h y := (C.bag_rotate hi hh).mpr (by simpa [back] using b)
  have cov := C.bagCover_rotate hi cover
  by_cases e : h=2
  · exact (no_two_zero D hk crit maximal cov a' (e ▸ b') xy).elim
  by_cases f : h+2=k
  · have z : turn k h 2=0 := by unfold turn; split <;> omega
    exact (D.no_two hk crit maximal cov hh b' (z ▸ a') xy.rev).elim
  by_cases d : 3≤h ∧ h+3≤k
  · exact (no_distant_zero D hk crit.clawfree d.1 d.2 a' b' xy).elim
  have near' : 0=h ∨ near k 0 h := by unfold near consecutive; omega
  rcases near' with z|z
  · exact .inl (by rw [←back,←z,turn_zero hi])
  · exact .inr (by simpa [turn_zero hi,back] using (near_rotate hi (show 0<k by omega) hh).mpr z)

/-- In a cycle of bags the vertices three sides to either side give two distinct far vertices. -/
theorem critical_impossible (con : G.Connected) (crit : G.Critical) : False := by
  obtain ⟨k,h6,⟨C⟩,maximal⟩ := longest_cycle con crit
  have odd := C.odd_of_wall h6 maximal con crit
  have hk : 7≤k := by omega
  have cover := C.bag_cover hk crit (C.represented hk crit.clawfree maximal con)
  obtain ⟨v,z,_,unique⟩ := crit.uniqueFar
  obtain ⟨i,hi,bag⟩ := cover v
  let D := C.rotate i hi
  have bv : D.Bag 0 v := (C.bag_rotate hi (by omega)).mpr (by simpa [turn_zero hi] using bag)
  have cov : D.BagCover := C.bagCover_rotate hi cover
  have far (t) (ht : t=3 ∨ t=k-3) : ¬G.Steps v 2 (D.pt t) := by
    intro p
    obtain ⟨w,vw,wt⟩ := steps_two.mp p
    obtain ⟨j,hj,bw⟩ := cov w
    have l := D.bag_edges hk crit maximal cov (by omega) hj bv bw vw
    have r := D.bag_edges hk crit maximal cov hj (by omega) bw (D.bag_cycle (show t<k by omega)) wt
    unfold near consecutive at l r; omega
  have e := ((unique _).mp (far 3 (.inl rfl))).trans ((unique _).mp (far (k-3) (.inr rfl))).symm
  have := D.inj _ _ (by omega) (by omega) e
  omega

end Graffiti183.Graph
