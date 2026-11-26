import Graffiti183.Crossings

namespace Graffiti183.Graph
variable {G : Graph n}

theorem claw_join (cf : G.ClawFree) {u x y z : Fin n}
    (ux : G.Step u x) (uy : G.Step u y) (uz : G.Step u z) (xz : ¬G.Step x z) (yz : ¬G.Step y z) :
    G.Step x y := Classical.byContradiction fun no => claw_steps cf ux uy uz no xz yz

private theorem incident_zero (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (hj : j<k) (hh : h<k) (lo : 3≤j) (hi : j+3≤k)
    (rx : C.Rep x 0 j) (ry : C.Rep y 0 h) : G.Step x y := by
  have noX (t) (pos : t=1 ∨ t=k-2) : ¬G.Step x (C.pt t) := by
    rw [rx _ (by omega),inc_iff (by omega) (by omega),inc_iff hj (by omega)]; omega
  have flank : ¬G.Step y (C.pt 1) ∨ ¬G.Step y (C.pt (k-2)) := by
    rw [ry _ (by omega),ry _ (by omega),inc_iff (i:=0) (by omega) (show 1<k by omega),
      inc_iff hh (show 1<k by omega),inc_iff (i:=0) (by omega) (show k-2<k by omega),
      inc_iff hh (show k-2<k by omega)]
    omega
  have common {t} (ht : t<k) (it : inc k 0 t) :
      G.Step (C.pt t) x ∧ G.Step (C.pt t) y :=
    ⟨((rx _ ht).mpr (.inl it)).rev,((ry _ ht).mpr (.inl it)).rev⟩
  rcases flank with m|m
  · obtain ⟨a,b⟩ := common (t:=0) (by omega) (.inl rfl)
    exact claw_join cf a b ((C.step_iff (by omega) (by omega)).mpr (by unfold near consecutive; omega))
      (noX _ (.inl rfl)) m
  · obtain ⟨a,b⟩ := common (t:=k-1) (by omega) ((inc_iff (by omega) (by omega)).mpr (by omega))
    exact claw_join cf a b ((C.step_iff (by omega) (by omega)).mpr (by unfold near consecutive; omega))
      (noX _ (.inr rfl)) m

theorem Cycle.incident (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (hi : i<k) (hj : j<k) (hh : h<k) (len : long k i j)
    (rx : C.Rep x i j) (ry : C.Rep y i h) : G.Step x y := by
  apply incident_zero (C.rotate i hi) hk cf (offset_lt hi hj) (offset_lt hi hh) len.1 len.2
  · exact (C.rep_rotate hi (by omega) (offset_lt hi hj)).mpr (by simpa [turn_zero hi,turn_offset hi hj] using rx)
  · exact (C.rep_rotate hi (by omega) (offset_lt hi hh)).mpr (by simpa [turn_zero hi,turn_offset hi hh] using ry)

theorem Cycle.no_diagonal (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical) (all : C.Represented)
    (hi : i<k) (hj : j<k) (ne : i≠j) (p : C.Present i j) : near k i j := by
  apply Classical.byContradiction
  intro diag
  have every := C.all_long hk crit all hi hj ne diag p
  obtain ⟨y,far⟩ := crit.noCenter (C.pt 0)
  obtain ⟨u,hu,v,hv,_,ry⟩ := all y
  apply far
  apply steps_two.mpr
  have through (t) (ht : t<k) (prox : 0=t ∨ near k 0 t) (inc' : inc k u t) :
      ∃ z, G.Step (C.pt 0) z ∧ G.Step z y :=
    ⟨_,(C.step_iff (by omega) ht).mpr prox,((ry _ ht).mpr (.inl inc')).rev⟩
  by_cases e : u≤1
  · exact through 0 (by omega) (.inl rfl) ((inc_iff hu (by omega)).mpr (by omega))
  by_cases f : u=2
  · exact through 1 (by omega) (by unfold near consecutive; omega) ((inc_iff hu (by omega)).mpr (by omega))
  by_cases last : u+1=k
  · exact through (k-1) (by omega) (by unfold near consecutive; omega) ((inc_iff hu (by omega)).mpr (by omega))
  have chord (a) (ha : a<k) (end' : inc k a 0) (len : long k a u) :
      ∃ z, G.Step (C.pt 0) z ∧ G.Step z y := by
    obtain ⟨x,rx⟩ := every a u ha hu len
    exact ⟨x,((rx 0 (by omega)).mpr (.inl end')).rev,
      C.incident hk crit.clawfree hu ha hv ((long_rev ha hu).mp len) rx.swap ry⟩
  by_cases b : u+3≤k
  · exact chord 0 (by omega) (.inl rfl) (by unfold long offset; simp; omega)
  · apply chord 1 (by omega) ((inc_iff (by omega) (by omega)).mpr (by omega))
    unfold long offset
    split <;> omega

end Graffiti183.Graph
