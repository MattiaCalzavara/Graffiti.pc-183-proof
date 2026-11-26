import Graffiti183.Domination

namespace Graffiti183.Graph

variable {G : Graph n} {B : VSet n}

theorem adj_ne {a b : Fin n} (h : G.Adj a b) : a ≠ b := fun e => G.loopless b (e ▸ h)

theorem reachTrim {B D : VSet n} {f : Fin n → Bool} (sat : G.Saturated full B f)
    (covered : Sub B (G.closed D)) (c : Bool) (kept : ∀ v, B v → f v = c → D v) :
    Sub (G.closed B) (G.closed D) := by
  rintro x ⟨u,hu,hs⟩
  by_cases hb : B x
  · exact covered x hb
  rcases hs with rfl | e
  · contradiction
  obtain ⟨w,hw,ew,col⟩ := sat x True.intro hb ⟨u,hu,e⟩ c
  exact ⟨w, kept w hw col, .inr ew⟩

theorem different_vertex (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, b ≠ a := by
  by_cases h : a.val = 0
  · exact ⟨⟨1,by omega⟩, fun e => by have := congrArg Fin.val e; simp_all⟩
  · exact ⟨⟨0,by omega⟩, fun e => h (congrArg Fin.val e).symm⟩

theorem baseline (con : G.Connected) (hn : 2 ≤ n) :
    n + 1 ≤ G.leafNumber + G.bipartiteNumber := by
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨z,hz⟩ := different_vertex hn a
  obtain ⟨u,b,_,hu,_,hb,e⟩ := con.boundary (a := a) (b := z) (t := single a)
    True.intro True.intro rfl hz
  change u = a at hu
  subst u
  let E := ins b (single a)
  have haE : E a := .inr rfl
  have hbE : E b := .inl rfl
  have ebip : G.Bip E := by
    let col := fun v : Fin n => decide (v = a)
    refine ⟨col, ?_⟩
    rintro u v (rfl | rfl) (rfl | rfl) h <;> simp_all [col,single, G.loopless]
  obtain ⟨B,f,hsub,_,hc,hcol,sat⟩ := maximal_bipartite (A := full) (fun _ _ => trivial)
      ((conn_single G a).adjoin (a := a) rfl e) ebip
  obtain ⟨t,ht,_,hd⟩ := hc.removable (hsub a haE) ⟨b,hsub b hbE,hb⟩
  have hsurv : ∃ v, erase B t v := by obtain ⟨v,hv,_⟩ := hd; exact ⟨v,hv⟩
  have coverB : Sub B (G.closed (erase B t)) := by
    intro v hv
    by_cases h : v = t
    · subst v
      obtain ⟨u,hr⟩ := hsurv
      obtain ⟨w,z,_,hw,hz,hn,e⟩ := hc.boundary hr.1 ht hr (t := erase B t) (by simp [erase])
      have heq : z = t := Classical.byContradiction fun hh => hn ⟨hz,hh⟩
      exact ⟨w,hw,.inr (heq ▸ e)⟩
    · exact closed_self ⟨hv,h⟩
  have cover := reachTrim sat coverB (!(f t)) (by
    intro v hv h; refine ⟨hv,?_⟩; rintro rfl; cases hh : f v <;> simp_all)
  have := local_bound con ⟨f,hcol⟩ hd cover
  have := card_erase ht
  omega

def trim (s : VSet n) (a b : Fin n) := erase (erase s a) b

/-- Three distinct extremities, any two of which may be deleted together. -/
structure Tips (G : Graph n) (s : VSet n) where
  v : Fin 3 → Fin n
  inj : Function.Injective v
  mem : ∀ i, s (v i)
  conn : ∀ i j, i ≠ j → G.Conn (trim s (v i) (v j))
  cover : ∀ i j, i ≠ j → Sub s (G.closed (trim s (v i) (v j)))

private theorem tips_extend {s : VSet n} (T : G.Tips s) {u y : Fin n} (hu : s u)
    (hy : ¬s y) (e : G.Adj u y) : Nonempty (G.Tips (ins y s)) := by
  let v := fun i => if T.v i = u then y else T.v i
  have memy : ∀ i, T.v i ≠ y := fun i h => hy (h ▸ T.mem i)
  have inj : Function.Injective v := by
    intro i j h
    simp only [v] at h
    split at h <;> split at h <;> apply T.inj <;> grind
  have mem : ∀ i, ins y s (v i) := by
    intro i; dsimp [v]; split <;> first | exact .inl rfl | exact .inr (T.mem _)
  suffices main : ∀ i j, i ≠ j → G.Conn (trim (ins y s) (v i) (v j)) ∧
      Sub (ins y s) (G.closed (trim (ins y s) (v i) (v j))) from
    ⟨⟨v,inj,mem,fun i j h => (main i j h).1,fun i j h => (main i j h).2⟩⟩
  intro i j ij
  let d := trim s (T.v i) (T.v j)
  have hc := T.conn i j ij
  have cover := T.cover i j ij
  by_cases hit : T.v i = u ∨ T.v j = u
  · have he : trim (ins y s) (v i) (v j) = ins u d := by
      apply setext; intro z; simp only [v,trim,erase,ins,d]
      by_cases h₁ : T.v i = u <;> by_cases h₂ : T.v j = u <;> simp [h₁,h₂] <;>
        grind [T.inj]
    rw [he]
    obtain ⟨w,hw,step⟩ := cover u hu
    have hwu : w ≠ u := by dsimp [trim,erase] at hw; grind
    have ew := step.elim (fun hh => (hwu hh).elim) id
    refine ⟨hc.adjoin hw ew, ?_⟩
    rintro z (rfl | hz)
    · exact ⟨u,.inl rfl,.inr e⟩
    · exact closed_mono (t := ins u d) (fun _ hh => .inr hh) z (cover z hz)
  · have h₁ : T.v i ≠ u := fun h => hit (.inl h)
    have h₂ : T.v j ≠ u := fun h => hit (.inr h)
    have he : trim (ins y s) (v i) (v j) = ins y d := by
      apply setext; intro z; simp only [v,h₁,h₂,ite_false,trim,erase,ins,d]; grind
    rw [he]
    have hud : d u := ⟨⟨hu,Ne.symm h₁⟩,Ne.symm h₂⟩
    refine ⟨hc.adjoin hud e, ?_⟩
    rintro z (rfl | hz)
    · exact closed_self (.inl rfl)
    · exact closed_mono (t := ins y d) (fun _ hh => .inr hh) z (cover z hz)

private theorem equal_colors (f : Fin 3 → Bool) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_cases h₁ : f 0 = f 1
  · exact ⟨0,1,by decide,h₁⟩
  by_cases h₂ : f 0 = f 2
  · exact ⟨0,2,by decide,h₂⟩
  exact ⟨1,2,by decide,by cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp_all⟩

theorem claw_bound (con : G.Connected) (claw : ¬G.ClawFree) :
    n + 2 ≤ G.leafNumber + G.bipartiteNumber := by
  classical
  simp only [ClawFree, Classical.not_forall, not_false_eq_true] at claw
  obtain ⟨x,a,b,c, ea,eb,ec,ab,ac,bc,nab,nac,nbc,_⟩ := claw
  let v : Fin 3 → Fin n := fun i => if i = 0 then a else if i = 1 then b else c
  have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have vi : Function.Injective v := by
    intro i j he
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> simp_all [v,eq_comm]
  have edges : ∀ i, G.Adj x (v i) := by intro i; rcases cases3 i with rfl|rfl|rfl <;> simp_all [v]
  have nv : ∀ i, v i ≠ x := fun i => Ne.symm (adj_ne (edges i))
  let s := fun z => z = x ∨ ∃ i, z = v i
  have cs : G.Conn s := by
    refine ⟨x,.inl rfl,?_⟩
    rintro _ (rfl | ⟨i,rfl⟩)
    · exact .refl (.inl rfl)
    · exact (Reach.refl (.inl rfl)).tail (edges i) (.inr ⟨i,rfl⟩)
  have independent : ∀ i j, ¬G.Adj (v i) (v j) := by
    intro i j
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      simp only [v] <;> first | exact G.loopless _ | assumption | exact fun h => nab (G.symm h)
                               | exact fun h => nac (G.symm h) | exact fun h => nbc (G.symm h)
  have bs : G.Bip s := by
    refine ⟨fun z => decide (z = x), ?_⟩
    rintro z w (rfl | ⟨i,rfl⟩) (rfl | ⟨j,rfl⟩) e
    · exact (G.loopless _ e).elim
    · simp [nv]
    · simp [nv]
    · exact (independent i j e).elim
  have ts : G.Tips s := by
    have keepx (i j : Fin 3) : trim s (v i) (v j) x := ⟨⟨.inl rfl,Ne.symm (nv i)⟩,Ne.symm (nv j)⟩
    refine ⟨v,vi,fun i => .inr ⟨i,rfl⟩,?_,?_⟩
    · intro i j _
      refine ⟨x,keepx i j,?_⟩
      intro z hz
      rcases hz.1.1 with rfl | ⟨l,rfl⟩
      · exact .refl hz
      · exact (Reach.refl (keepx i j)).tail (edges l) hz
    · intro i j _ z hz
      rcases hz with rfl | ⟨l,rfl⟩
      · exact closed_self (keepx i j)
      · exact ⟨x,keepx i j,.inr (edges l)⟩
  obtain ⟨B,f,sub,_,hc,col,sat⟩ := maximal_bipartite (A := full) (fun _ _ => trivial) cs bs
  have hTs := hc.growFrom (a := x) (base := s) (Or.inl rfl) sub
    (fun t => Nonempty (G.Tips t)) ⟨ts⟩ (by
      rintro t u y _ _ ⟨T⟩ hu _ hn e; exact tips_extend T hu hn e)
  obtain ⟨T⟩ := hTs
  obtain ⟨i,j,ij,hcol⟩ := equal_colors (fun l => f (T.v l))
  let d := trim B (T.v i) (T.v j)
  have cov : Sub (G.closed B) (G.closed d) := by
    apply reachTrim sat (T.cover i j ij) (!(f (T.v i)))
    intro z hz he
    have neg (b : Bool) : b ≠ !b := by cases b <;> decide
    change f (T.v i) = f (T.v j) at hcol
    exact ⟨⟨hz,fun e => neg _ (e ▸ he)⟩,fun e => neg _ (hcol.trans (e ▸ he))⟩
  have h := local_bound con ⟨f,col⟩ (T.conn i j ij) cov
  have h₁ := card_erase (T.mem i)
  have h₂ := card_erase (s := erase B (T.v i)) (a := T.v j) ⟨T.mem j,fun e => ij (T.inj e.symm)⟩
  unfold trim at h
  omega

end Graffiti183.Graph
