import Graffiti183.Trees

namespace Graffiti183.Graph

variable {G : Graph n} {A B D S : VSet n} {f : Fin n → Bool} {a : Fin n}

theorem ColorOK.addVertex (hf : G.ColorOK B f) (ha : ¬B a) (c : Bool)
    (h : ∀ v, B v → G.Adj v a → f v ≠ c) : G.Bip (ins a B) := by
  classical
  refine ⟨fun v => if v = a then c else f v, ?_⟩
  rintro u v (rfl | hu) (rfl | hv) e
  · exact (G.loopless _ e).elim
  · have hn : v ≠ u := fun he => ha (he ▸ hv)
    simpa [hn] using Ne.symm (h v hv (G.symm e))
  · have hn : u ≠ v := fun he => ha (he ▸ hu)
    simpa [hn] using h u hu e
  · have h₁ : u ≠ a := fun he => ha (he ▸ hu)
    have h₂ : v ≠ a := fun he => ha (he ▸ hv)
    simpa [h₁,h₂] using hf u v hu hv e

def Saturated (G : Graph n) (A B : VSet n) (f : Fin n → Bool) :=
  ∀ x, A x → ¬B x → (∃ v, B v ∧ G.Adj v x) →
  ∀ c, ∃ v, B v ∧ G.Adj v x ∧ f v = c

theorem maximal_bipartite (sub : Sub S A) (hc : G.Conn S) (hb : G.Bip S) :
    ∃ B f, Sub S B ∧ Sub B A ∧ G.Conn B ∧ G.ColorOK B f ∧ G.Saturated A B f := by
  let P := fun t => Sub S t ∧ Sub t A ∧ G.Conn t ∧ G.Bip t
  have init : P S := ⟨fun _ h => h, sub, hc, hb⟩
  obtain ⟨B, ⟨hs, hA, hB, f, hf⟩, hm⟩ :=
    bounded_argmax (P := P) card n (fun _ _ => card_le _) ⟨S, init⟩
  refine ⟨B,f,hs,hA,hB,hf,?_⟩
  intro x ha hn ⟨v,hv,e⟩ c
  apply Classical.byContradiction
  intro h
  have hb' := hf.addVertex hn c (fun u hu e' hh => h ⟨u, hu, e', hh⟩)
  have hp : P (ins x B) := by
    refine ⟨fun u h => .inr (hs u h), ?_, hB.adjoin hv e, hb'⟩
    rintro u (rfl | h); exact ha; exact hA _ h
  have bound := hm _ hp
  rw [card_ins hn] at bound
  omega

/-- A vertex blocked by a saturated component still sees it after deleting one vertex. -/
theorem Saturated.keep (h : G.Saturated A B f) (ha : A a) (hn : ¬B a)
    (htouch : ∃ v, B v ∧ G.Adj v a) (t : Fin n) :
    ∃ v, erase B t v ∧ G.Adj v a := by
  obtain ⟨v, hv, e, hcol⟩ := h a ha hn htouch (!(f t))
  refine ⟨v, ⟨hv, ?_⟩, e⟩
  intro he
  subst v
  cases hft : f t <;> simp_all

/-- One augmentation in the bipartite/connected-domination argument. -/
theorem augment (con : G.Connected) (bs : G.Bip S) (cd : G.Conn D)
    (cover : Sub (G.closed S) (G.closed D)) (unfinished : ¬G.Dominates D) :
    ∃ S' D', G.Bip S' ∧ G.Conn D' ∧ Sub (G.closed S') (G.closed D') ∧
      card S + card D' ≤ card S' + card D ∧ card (G.closed D) < card (G.closed D') := by
  classical
  obtain ⟨r,hr,_⟩ := cd
  have hcd : G.Conn D := ⟨r, hr, by assumption⟩
  have hz : ∃ z, ¬G.closed D z := Classical.not_forall.mp unfinished
  obtain ⟨z, hz⟩ := hz
  obtain ⟨y,x,_,hy,_,hx,edge⟩ := con.boundary (a := r) (b := z) (t := G.closed D)
    True.intro True.intro (closed_self hr) hz
  obtain ⟨d,hd,hsdy⟩ := hy
  have hny : ¬D y := fun h => hx ⟨y,h,.inr edge⟩
  have ed : G.Adj d y := hsdy.elim (fun h => (hny (h ▸ hd)).elim) id
  let U := fun v => ¬G.closed D v
  obtain ⟨B,f,hxB,hBU,hconn,hcol,hsat⟩ :=
    maximal_bipartite (A := U) (S := single x) (by rintro _ rfl; exact hx)
      (conn_single G x) (bip_single G x)
  have hBx := hxB x rfl
  have dis : ∀ v, S v → ¬B v := fun v hv hb => hBU v hb (cover v (closed_self hv))
  have sep : ∀ v w, S v → B w → ¬G.Adj v w :=
    fun v w hv hw e => hBU w hw (cover w ⟨v,hv,.inr e⟩)
  have hBip := bs.union (show G.Bip B from ⟨f,hcol⟩) dis sep
  obtain ⟨t,ht,hrest⟩ : ∃ t, B t ∧ ((∀ v, ¬erase B t v) ∨ (erase B t x ∧ G.Conn (erase B t))) := by
    by_cases he : ∃ v, B v ∧ v ≠ x
    · obtain ⟨t,ht,hn,hc⟩ := hconn.removable hBx he
      exact ⟨t,ht,.inr ⟨⟨hBx,Ne.symm hn⟩,hc⟩⟩
    · exact ⟨x,hBx,.inl (fun v hv => he ⟨v,hv⟩)⟩
  let D' := union (ins y D) (erase B t)
  have base := hcd.adjoin hd ed
  have conn' : G.Conn D' := by
    rcases hrest with h | ⟨h,hc⟩
    · have heq : D' = ins y D := setext fun v => by simp [D',union,h v]
      rw [heq]; exact base
    · exact base.join hc (a := y) (b := x) (.inl rfl) h (.inr edge)
  have subD : Sub D D' := fun _ h => .inl (.inr h)
  have subR : Sub (erase B t) D' := fun _ h => .inr h
  have xcovered : G.closed D' x := ⟨y,.inl (.inl rfl),.inr edge⟩
  have Bcovered : ∀ v, B v → G.closed D' v := by
    intro v hv
    by_cases hvt : v = t
    · subst v
      rcases hrest with hempty | ⟨hxr,_⟩
      · have hh : t = x := Classical.byContradiction fun hh => hempty x ⟨hBx, Ne.symm hh⟩
        simpa [hh] using xcovered
      · obtain ⟨u,v,hu,hur,hv,hvr,e⟩ := hconn.boundary hBx ht hxr (show ¬erase B t t by simp [erase])
        have he : v = t := Classical.byContradiction fun hh => hvr ⟨hv,hh⟩
        exact ⟨u,subR u hur,.inr (he ▸ e)⟩
    · exact closed_self (subR v ⟨hv,hvt⟩)
  have cov' : Sub (G.closed (union S B)) (G.closed D') := by
    rintro v ⟨u,(hs | hb),step⟩
    · exact closed_mono subD v (cover v ⟨u,hs,step⟩)
    · by_cases hv : G.closed D v
      · exact closed_mono subD v hv
      by_cases hh : B v
      · exact Bcovered v hh
      rcases step with rfl | e
      · contradiction
      obtain ⟨w,hw,ew⟩ := hsat.keep hv hh ⟨u,hb,e⟩ t
      exact ⟨w,subR w hw,.inr ew⟩
  have dd : ∀ v, ins y D v → ¬erase B t v := by
    rintro v (rfl | hD) hb
    · exact hBU _ hb.1 ⟨d,hd,.inr ed⟩
    · exact hBU _ hb.1 (closed_self hD)
  have sizes := card_erase (a := t) ht
  refine ⟨_,D',hBip,conn',cov',?_,card_strict (closed_mono subD) xcovered hx⟩
  simp only [D', card_union dd, card_union dis, card_ins hny]
  omega

/-- The extension lemma, in a form that supplies the two witnesses and avoids subtraction. -/
theorem extension (con : G.Connected) (bs : G.Bip S) (cd : G.Conn D)
    (cover : Sub (G.closed S) (G.closed D)) :
    ∃ B T, G.Bip B ∧ G.Conn T ∧ G.Dominates T ∧ card S + card T ≤ card B + card D := by
  let P := fun pair : VSet n × VSet n => G.Bip pair.1 ∧ G.Conn pair.2 ∧
    Sub (G.closed pair.1) (G.closed pair.2) ∧ card S + card pair.2 ≤ card pair.1 + card D
  have hi : P (S,D) := ⟨bs,cd,cover,Nat.le_refl _⟩
  obtain ⟨⟨s,t⟩, ⟨hs,ht,hc,hk⟩, hm⟩ := bounded_argmax (P := P)
    (fun pair => card (G.closed pair.2)) n (fun _ _ => card_le _) ⟨_,hi⟩
  by_cases hd : G.Dominates t
  · exact ⟨s,t,hs,ht,hd,hk⟩
  · obtain ⟨s',t',bs',ct',c',k',hlt⟩ := augment con hs ht hc hd
    change card S + card t ≤ card s + card D at hk
    change card s + card t' ≤ card s' + card t at k'
    have hp : P (s',t') := ⟨bs',ct',c',by dsimp; omega⟩
    exact (Nat.not_lt_of_ge (hm _ hp) hlt).elim

theorem local_bound (con : G.Connected) (bs : G.Bip S) (cd : G.Conn D)
    (cover : Sub (G.closed S) (G.closed D)) :
    n + card S ≤ G.leafNumber + G.bipartiteNumber + card D := by
  obtain ⟨B,T,hb,ht,hd,h⟩ := extension con bs cd cover
  have := leaves_of_dominating ht hd
  have := hb.le_number
  omega

end Graffiti183.Graph
