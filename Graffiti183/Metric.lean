import Graffiti183.Graph

namespace Graffiti183.Graph
variable {G : Graph n} {a b c : Fin n}

-- Reflexive steps allow padding. Thus Steps k means distance at most k.
inductive Steps (G : Graph n) (a : Fin n) : Nat → Fin n → Prop
  | zero : Steps G a 0 a
  | next {k : Nat} {b c : Fin n} (p : Steps G a k b) (e : G.Step b c) : Steps G a (k+1) c

theorem steps_zero : G.Steps a 0 b ↔ a = b := ⟨by rintro h; cases h; rfl, by rintro rfl; exact .zero⟩
theorem steps_one : G.Steps a 1 b ↔ G.Step a b := by
  constructor
  · intro h; cases h with | next p e => cases p; exact e
  · exact fun h => Steps.zero.next h

theorem Steps.add (p : G.Steps a i b) (q : G.Steps b j c) : G.Steps a (i+j) c := by
  induction q with
  | zero => exact p
  | next _ e ih => exact ih.next e

theorem Steps.rev (p : G.Steps a i b) : G.Steps b i a := by
  induction p with
  | zero => exact .zero
  | next _ e ih => simpa [Nat.add_comm] using (steps_one.mpr e.rev).add ih

theorem steps_refl (G : Graph n) (a : Fin n) (k : Nat) : G.Steps a k a := by
  induction k with
  | zero => exact .zero
  | succ _ ih => exact ih.next (.inl rfl)

theorem Steps.mono (p : G.Steps a i b) (h : i ≤ j) : G.Steps a j b := by
  have := p.add (steps_refl G b (j-i))
  simpa [show i+(j-i)=j by omega] using this

theorem steps_add_iff : G.Steps a (i+j) c ↔ ∃ b, G.Steps a i b ∧ G.Steps b j c := by
  refine ⟨?_,fun ⟨_,p,q⟩ => p.add q⟩
  induction j generalizing c with
  | zero => exact fun p => ⟨_,p,.zero⟩
  | succ j ih =>
    intro h
    cases h with
    | next p e =>
      obtain ⟨w,h₁,h₂⟩ := ih p
      exact ⟨w,h₁,h₂.next e⟩

theorem steps_two : G.Steps a 2 b ↔ ∃ u, G.Step a u ∧ G.Step u b := by
  exact (steps_add_iff (i:=1) (j:=1)).trans (by simp only [steps_one])

theorem square_step : G.square.Step a b ↔ G.Steps a 2 b := by
  constructor
  · rintro (rfl | ⟨_,h⟩); exact steps_refl _ _ _; exact steps_two.mpr h
  · intro h; by_cases e : a = b
    · exact .inl e
    · exact .inr ⟨e, steps_two.mp h⟩

theorem square_steps : G.square.Steps a k b ↔ G.Steps a (2*k) b := by
  induction k generalizing a b with
  | zero => simp [steps_zero]
  | succ k ih =>
    rw [Nat.mul_succ,steps_add_iff (i:=2*k) (j:=2),
        steps_add_iff (i:=k) (j:=1)]
    simp only [ih, steps_one, square_step]

theorem Reach.steps {s} (h : G.Reach s a b) : ∃ k, G.Steps a k b := by
  induction h with
  | refl => exact ⟨0,.zero⟩
  | tail _ e _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,hk.next (.inr e)⟩

noncomputable def least (p : Nat → Prop) : Nat := by
  classical exact if h : ∃ k, p k then (exists_least h).choose else 0

theorem least_spec {p : Nat → Prop} (h : ∃ k, p k) : p (least p) ∧ ∀ j, p j → least p ≤ j := by
  classical simpa [least, h] using (exists_least h).choose_spec

noncomputable def dist (G : Graph n) (a b : Fin n) := least (fun k => G.Steps a k b)

theorem dist_steps (con : G.Connected) (a b : Fin n) : G.Steps a (G.dist a b) b :=
  (least_spec ((con.between (a:=a) (b:=b) True.intro True.intro).steps)).1

theorem Steps.dist_le (p : G.Steps a k b) : G.dist a b ≤ k :=
  (least_spec (p := fun j => G.Steps a j b) ⟨k,p⟩).2 k p

theorem steps_iff_dist (con : G.Connected) : G.Steps a k b ↔ G.dist a b ≤ k :=
  ⟨Steps.dist_le,fun h => (dist_steps con a b).mono h⟩

noncomputable def radius (G : Graph n) := least (fun k => ∃ a, ∀ b, G.Steps a k b)
noncomputable def degree (G : Graph n) (v : Fin n) := card (G.Adj v)
noncomputable def maxDegree (G : Graph n) := maximum (fun k => ∃ a, G.degree a = k) n

theorem radius_le {k} {a : Fin n} (h : ∀ b, G.Steps a k b) : G.radius ≤ k :=
  (least_spec (p := fun j => ∃ v, ∀ w, G.Steps v j w) ⟨k,a,h⟩).2 k ⟨a,h⟩

theorem max_degree_attained (a : Fin n) : ∃ v, G.degree v = G.maxDegree :=
  maximum_mem (p := fun k => ∃ v, G.degree v = k) (j:=G.degree a) ⟨a,rfl⟩ (card_le _)

theorem number_max (f : Fin n → Nat) (a : Fin n) : ∃ b, ∀ c, f c ≤ f b := by
  let vals := (List.finRange n).map f
  have bound (x : Fin n) : f x ≤ vals.sum := by
    have mem : f x ∈ vals := List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩
    generalize vals = l at *
    induction l with
    | nil => simp at mem
    | cons y l ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp mem with hh | hh
      · omega
      · have := ih hh; omega
  obtain ⟨b,_,h⟩ := bounded_argmax (P := fun _ => True) f vals.sum (fun x _ => bound x) ⟨a,trivial⟩
  exact ⟨b,fun c => h c trivial⟩

theorem radius_attained (con : G.Connected) : ∃ v, ∀ w, G.Steps v G.radius w := by
  obtain ⟨a,_,_⟩ := con
  have hc : G.Connected := ⟨a,by assumption,by assumption⟩
  obtain ⟨b,hb⟩ := number_max (G.dist a) a
  exact (least_spec (p := fun k => ∃ v, ∀ w, G.Steps v k w)
    ⟨_,a,fun w => (dist_steps hc a w).mono (hb w)⟩).1

theorem square_radius (con : G.Connected) : G.square.radius = (G.radius+1)/2 := by
  obtain ⟨v,hv⟩ := radius_attained con
  have up (w) : G.square.Steps v ((G.radius+1)/2) w :=
    square_steps.mpr ((hv w).mono (by omega))
  have h := radius_le up
  have squareCenter := (least_spec (p := fun k => ∃ z, ∀ w, G.square.Steps z k w)
    ⟨_,v,up⟩).1
  obtain ⟨z,hz⟩ := squareCenter
  have low := radius_le (G:=G) (k:=2*G.square.radius) (fun w => square_steps.mp (hz w))
  omega

theorem Steps.track (p : G.Steps a k b) :
    ∃ f : Nat → Fin n, f 0 = a ∧ f k = b ∧
      ∀ i j, i ≤ j → j ≤ k → G.Steps (f i) (j-i) (f j) := by
  induction p with
  | zero =>
    exact ⟨fun _ => _,rfl,rfl,fun i j hi hj => steps_refl _ _ _⟩
  | @next k b c p e ih =>
    obtain ⟨f,h0,hk,hf⟩ := ih
    let g := fun i => if i = k+1 then c else f i
    refine ⟨g,by simp [g,h0],by simp [g],?_⟩
    intro i j hij hj
    by_cases h : j = k+1
    · subst j
      by_cases hi : i = k+1
      · subst i; exact steps_refl _ _ _
      have p' := (hf i k (by omega) (by omega)).next (show G.Step (f k) c by simpa [hk] using e)
      simpa [g,hi, show k+1-i=k-i+1 by omega] using p'
    · have hi : i ≠ k+1 := by omega
      simpa [g,hi,h] using hf i j hij (by omega)

theorem geodesic (con : G.Connected) (a b : Fin n) :
    ∃ f : Nat → Fin n, f 0 = a ∧ f (G.dist a b) = b ∧
      (∀ i, i ≤ G.dist a b → G.dist a (f i) = i) ∧
      ∀ i j, i ≤ j → j ≤ G.dist a b → G.Steps (f i) (j-i) (f j) := by
  let k := G.dist a b
  obtain ⟨f,h0,hk,hf⟩ := (dist_steps con a b).track
  refine ⟨f,h0,hk,?_,hf⟩
  intro i hi
  have pre := (hf 0 i (Nat.zero_le _) hi).dist_le
  rw [h0,Nat.sub_zero] at pre
  have total := ((dist_steps con a (f i)).add (hf i k hi (Nat.le_refl _))).dist_le
  change f k = b at hk
  rw [hk] at total
  dsimp [k] at total
  omega

end Graffiti183.Graph
