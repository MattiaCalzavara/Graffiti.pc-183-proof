import Graffiti183.Paths

namespace Graffiti183.Graph
variable {G : Graph n}

theorem apart_facts {x y : Fin n} (h : ¬G.Steps x 2 y) :
    x ≠ y ∧ ¬G.Adj x y ∧ ∀ u, G.Adj x u → ¬G.Adj u y := by
  refine ⟨fun e => h (e ▸ steps_refl _ _ _),fun e => h ((steps_one.mpr (.inr e)).mono (by decide)),?_⟩
  exact fun u h₁ h₂ => h (steps_two.mpr ⟨u,.inr h₁,.inr h₂⟩)

theorem Critical.five (crit : G.Critical) (con : G.Connected) : Nonempty (G.Line 5) := by
  obtain ⟨v,z,dz,far⟩ := crit.uniqueFar
  have path : G.Steps v (1+2) z := by simpa [dz] using dist_steps con v z
  obtain ⟨a,va,az⟩ := steps_add_iff.mp path
  obtain ⟨t,at',tz⟩ := steps_two.mp az
  have va' := steps_one.mp va
  obtain ⟨w,hw⟩ := crit.noCenter a
  have wne : w ≠ z := fun e => hw (e ▸ az)
  have vw : G.Steps v 2 w := Classical.byContradiction fun h => wne ((far w).mp h)
  obtain ⟨c,vc,cw⟩ := steps_two.mp vw
  obtain ⟨nz,navz,svz⟩ := apart_facts ((far z).mpr rfl)
  obtain ⟨nw,naw,saw⟩ := apart_facts hw
  have sy : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ => G.symm
  have ir := G.loopless
  have eva : G.Adj v a := by unfold Step at va' at' tz; grind
  have eat : G.Adj a t := by unfold Step at at' tz; grind
  have etz : G.Adj t z := by unfold Step at tz; grind
  have evc : G.Adj v c := by unfold Step at vc cw; grind
  have ecw : G.Adj c w := by unfold Step at vc cw; grind
  have ntc : ¬G.Adj t c := by
    intro h
    apply crit.clawfree t z a c etz (G.symm eat) h <;> grind
  let f := fun i : Nat => if i=0 then z else if i=1 then t else if i=2 then a else if i=3 then v else c
  have five (i : Nat) (hi : i<5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  refine ⟨⟨f,?_,?_⟩⟩
  · intro i j hi hj
    rcases five i hi with rfl|rfl|rfl|rfl|rfl <;> rcases five j hj with rfl|rfl|rfl|rfl|rfl <;>
      simp [f] <;> grind
  · intro i j hi hj
    rcases five i hi with rfl|rfl|rfl|rfl|rfl <;> rcases five j hj with rfl|rfl|rfl|rfl|rfl <;>
      simp [f,consecutive] <;> grind

def nextNode (k i : Nat) := if i+1=k then 0 else i+1
def near (k i j : Nat) := consecutive i j ∨ (i=0 ∧ j+1=k) ∨ (j=0 ∧ i+1=k)

structure Cycle (G : Graph n) (k : Nat) where
  pt : Nat → Fin n
  inj : ∀ i j, i < k → j < k → pt i = pt j → i = j
  edge : ∀ i j, i < k → j < k → (G.Adj (pt i) (pt j) ↔ near k i j)

def Cycle.sites (C : G.Cycle k) := segment C.pt 0 k

theorem Cycle.mem (C : G.Cycle k) (h : i < k) : C.sites (C.pt i) :=
  ⟨i,by omega,by omega,rfl⟩

theorem Cycle.cardSites (C : G.Cycle k) : card C.sites = k :=
  segment_card (fun _ _ _ hi _ hj => C.inj _ _ (by omega) (by omega))

theorem Cycle.subconn (C : G.Cycle k) (bound : a+len ≤ k) (pos : 0 < len) :
    G.Conn (segment C.pt a len) :=
  segment_conn pos (fun i _ hi => (C.edge _ _ (by omega) (by omega)).mpr (.inl (.inl rfl)))

theorem Cycle.subcard (C : G.Cycle k) (bound : a+len ≤ k) : card (segment C.pt a len) = len :=
  segment_card (fun _ _ _ hi _ hj => C.inj _ _ (by omega) (by omega))

theorem Cycle.bip_even (C : G.Cycle k) (even : k%2=0) : G.Bip C.sites := by
  classical
  let col := fun v => decide (∃ i, i < k ∧ C.pt i = v ∧ i%2=0)
  have atPt (i) (hi : i < k) : col (C.pt i) = decide (i%2=0) := by
    dsimp [col]; congr 1; apply propext
    refine ⟨?_,fun h => ⟨i,hi,rfl,h⟩⟩
    rintro ⟨j,hj,e,h⟩
    exact (C.inj _ _ hj hi e) ▸ h
  refine ⟨col,?_⟩
  rintro _ _ ⟨i,_,hi,rfl⟩ ⟨j,_,hj,rfl⟩ e
  simp at hi hj
  rw [atPt i hi,atPt j hj]
  have h := (C.edge _ _ hi hj).mp e
  unfold near consecutive at h
  by_cases h₀ : i%2=0 <;> by_cases h₁ : j%2=0 <;> simp_all <;> omega

theorem longest_cycle (con : G.Connected) (crit : G.Critical) :
    ∃ k, 6 ≤ k ∧ Nonempty (G.Cycle k) ∧ ∀ {j}, G.Line j → j < k := by
  obtain ⟨five⟩ := crit.five con
  let P := fun k => Nonempty (G.Line k)
  let p := maximum P n
  have high {j} (line : G.Line j) : j ≤ p := le_maximum (p:=P) ⟨line⟩ line.bound
  have hp := high five
  obtain ⟨L⟩ := maximum_mem (p:=P) (j:=5) ⟨five⟩ five.bound
  change G.Line p at L
  let d := segment L.pt 1 (p-2)
  have dh : G.Conn d := L.subconn (by omega) (by omega)
  have dcard : card d = p-2 := L.subcard (by omega)
  have uncover : ¬Sub (G.closed L.sites) (G.closed d) := by
    intro h
    have h' := local_bound con L.bip dh h
    rw [L.cardSites,dcard] at h'
    have := crit.wall
    omega
  obtain ⟨x, hx⟩ := Classical.not_forall.mp uncover
  obtain ⟨hn,hnd⟩ := Classical.not_imp.mp hx
  have inner (i) (hi : 0<i) (hj : i+1<p) : d (L.pt i) := ⟨i,by omega,by omega,rfl⟩
  have noinner (i) (hi : 0<i) (hj : i+1<p) : ¬G.Step (L.pt i) x :=
    fun h => hnd ⟨_,inner _ hi hj,h⟩
  have fresh : ¬L.sites x := by
    rintro ⟨i,_,hi,rfl⟩
    change i<0+p at hi
    by_cases h₀ : i=0
    · subst i
      exact noinner 1 (by omega) (by omega) (.inr ((L.edge _ _ (by omega) (by omega)).mpr (.inr rfl)))
    by_cases hl : i+1=p
    · exact noinner (i-1) (by omega) (by omega)
        (.inr ((L.edge _ _ (by omega) (by omega)).mpr (.inl (by omega))))
    exact noinner i (by omega) (by omega) (.inl rfl)
  have onlyEnds (i) (hi : i<p) (e : G.Adj (L.pt i) x) : i=0 ∨ i+1=p := by
    by_cases h : i=0
    · exact .inl h
    refine .inr (Classical.byContradiction fun hh => noinner i (by omega) (by omega) (.inr e))
  obtain ⟨u,⟨i,_,hi,hui⟩,e⟩ := hn
  subst u
  change i<0+p at hi
  have et : G.Adj (L.pt i) x := e.elim (fun eq => (fresh (eq ▸ L.mem (by omega))).elim) id
  have loc := onlyEnds i (by omega) et
  have ⟨notLast,notFirst⟩ := L.no_single_end high fresh
  have firstEdge : G.Adj (L.pt 0) x := by
    apply Classical.byContradiction
    intro hf
    apply notLast
    intro j hj
    constructor
    · intro e; rcases onlyEnds j hj e with rfl|h; contradiction; exact h
    · intro h
      rcases loc with rfl|h'
      · contradiction
      · exact (show i=j by omega) ▸ et
  have lastEdge : G.Adj (L.pt (p-1)) x := by
    apply Classical.byContradiction
    intro hl
    apply notFirst
    intro j hj
    refine ⟨fun ej => ?_,fun h => h ▸ firstEdge⟩
    rcases onlyEnds j hj ej with h|h
    · exact h
    · exact (hl ((show j=p-1 by omega) ▸ ej)).elim
  let f := fun i => if i=p then x else L.pt i
  have max' {j} (line : G.Line j) : j<p+1 := by have := high line; omega
  refine ⟨p+1,by omega,⟨⟨f,?_,?_⟩⟩,max'⟩
  · intro i j hi hj
    by_cases h : i=p <;> by_cases h' : j=p <;> simp [f,h,h'] <;>
      first | trivial | exact L.inj _ _ (by omega) (by omega)
            | exact fun e => (fresh (e.symm ▸ L.mem (by omega))).elim
            | exact fun e => (fresh (e ▸ L.mem (by omega))).elim
  · intro i j hi hj
    have ends (l) (hl : l<p) : G.Adj (L.pt l) x ↔ l=0 ∨ l+1=p := by
      refine ⟨onlyEnds l hl,?_⟩
      rintro (rfl | h); exact firstEdge; exact (show p-1=l by omega) ▸ lastEdge
    by_cases h : i=p <;> by_cases h' : j=p <;> simp only [f,h,h',ite_true,ite_false]
    · simp [near,consecutive,G.loopless]; omega
    · rw [show G.Adj x (L.pt j) ↔ G.Adj (L.pt j) x from ⟨G.symm,G.symm⟩,ends _ (by omega)]
      unfold near consecutive; omega
    · rw [ends _ (by omega)]; unfold near consecutive; omega
    · rw [L.edge _ _ (by omega) (by omega)]; unfold near consecutive; omega

end Graffiti183.Graph
