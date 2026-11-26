import Graffiti183.Traces

namespace Graffiti183

theorem card_union_le (s t : VSet n) : card (union s t) ≤ card s + card t := by
  unfold card
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [tally_cons,tally_cons,tally_cons]
    by_cases hs : s a <;> by_cases ht : t a <;> simp_all [union] <;> omega

theorem card_ins_le (x : Fin n) (s : VSet n) : card (ins x s) ≤ card s+1 := by
  change card (union (single x) s) ≤ card s+1
  have h := card_union_le (single x) s
  rw [card_single] at h
  omega

namespace Graph
variable {G : Graph n}

theorem Conn.add_step (hs : G.Conn s) (ha : s a) (e : G.Step a b) : G.Conn (ins b s) :=
  (G.conn_single b).join hs (show single b b from rfl) ha e.rev

private theorem surviving_left (lo : 3≤h) (hi : h+3≤k) (ha : 0<a) (ha' : a<h) :
    ∃ t, 1≤t ∧ t+1<h ∧ inc k a t := by
  by_cases e : a+1<h
  · exact ⟨a,ha,e,.inl rfl⟩
  · exact ⟨a-1,by omega,by omega,(inc_iff (by omega) (by omega)).mpr (by omega)⟩

private theorem surviving_right (lo : 3≤h) (hi : h+3≤k) (ha : h<a) (ha' : a<k) :
    ∃ t, h<t ∧ t+1<k ∧ inc k a t := by
  by_cases e : a+1<k
  · exact ⟨a,ha,e,.inl rfl⟩
  · exact ⟨a-1,by omega,by omega,(inc_iff (by omega) (by omega)).mpr (by omega)⟩

theorem Cycle.crossing_zero (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (all : C.Represented) (lo : 3≤h) (hi : h+3≤k) (ha : a<k) (hb : b<k)
    (cr : crosses k 0 h a b) (p : C.Present a b) : C.Present 0 h := by
  apply Classical.byContradiction
  intro missing
  let A := segment C.pt 1 (h-2)
  let B := segment C.pt (h+1) (k-h-2)
  have connA : G.Conn A := C.subconn (by omega) (by omega)
  have connB : G.Conn B := C.subconn (by omega) (by omega)
  have left {v i j} (r : C.Rep v i j) (h₁ : 0<i) (h₂ : i<h) : G.closed A v := by
    obtain ⟨t,ht,ht',inc'⟩ := surviving_left lo hi h₁ h₂
    exact ⟨_,⟨t,ht,by omega,rfl⟩,((r _ (by omega)).mpr (.inl inc')).rev⟩
  have right {v i j} (r : C.Rep v i j) (h₁ : h<i) (h₂ : i<k) : G.closed B v := by
    obtain ⟨t,ht,ht',inc'⟩ := surviving_right lo hi h₁ h₂
    exact ⟨_,⟨t,by omega,by omega,rfl⟩,((r _ (by omega)).mpr (.inl inc')).rev⟩
  have either' {v i j} (r : C.Rep v i j) (bound : i<k) (n0 : i≠0) (nh : i≠h) :
      G.closed A v ∨ G.closed B v := by
    by_cases ip : i<h
    · exact .inl (left r (by omega) ip)
    · exact .inr (right r (by omega) bound)
  have cover (v) : G.closed A v ∨ G.closed B v := by
    obtain ⟨i,ii,j,jj,ne,r⟩ := all v
    by_cases iv : i=0 ∨ i=h
    · by_cases jv : j=0 ∨ j=h
      · rcases iv with rfl|rfl <;> rcases jv with eq|eq
        · exact (ne eq.symm).elim
        · exact (missing ⟨v,eq ▸ r⟩).elim
        · exact (missing ⟨v,eq ▸ r.swap⟩).elim
        · exact (ne eq.symm).elim
      · exact either' r.swap jj (fun he => jv (.inl he)) (fun he => jv (.inr he))
    · exact either' r ii (fun he => iv (.inl he)) (fun he => iv (.inr he))
  obtain ⟨y,ry⟩ := p
  have arcs : (0<a ∧ a<h ∧ h<b) ∨ (0<b ∧ b<h ∧ h<a) := by
    unfold crosses inside offset at cr
    split at cr <;> (repeat' split at cr) <;> omega
  have bridge : G.closed A y ∧ G.closed B y := by
    rcases arcs with ⟨a1,a2,b1⟩|⟨b1,b2,a1⟩
    · exact ⟨left ry a1 a2,right ry.swap b1 hb⟩
    · exact ⟨left ry.swap b1 b2,right ry a1 ha⟩
  obtain ⟨⟨u,au,uy⟩,v,bv,vy⟩ := bridge
  let D := union (ins y A) B
  have dc : G.Conn D := (connA.add_step au uy).join connB (show ins y A y from .inl rfl) bv vy.rev
  have dom : G.Dominates D := by
    intro z
    rcases cover z with l|r
    · exact closed_mono (t:=D) (fun _ m => .inl (.inr m)) _ l
    · exact closed_mono (t:=D) (fun _ m => .inr m) _ r
  have lower := C.dom_lower hk crit dc dom
  have total : card D ≤ card (ins y A)+card B := card_union_le _ _
  have insSize := card_ins_le y A
  have aSize : card A=h-2 := C.subcard (by omega)
  have bSize : card B=k-h-2 := C.subcard (by omega)
  omega

theorem Cycle.crossing (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical)
    (all : C.Represented) (hi : i<k) (hj : j<k) (ha : a<k) (hb : b<k)
    (len : long k i j) (cr : crosses k i j a b) (p : C.Present a b) : C.Present i j := by
  let h := offset k i j
  let u := offset k i a
  let v := offset k i b
  have hh : h<k := offset_lt hi hj
  have hu : u<k := offset_lt hi ha
  have hv : v<k := offset_lt hi hb
  have ej : turn k i h=j := turn_offset hi hj
  have ea : turn k i u=a := turn_offset hi ha
  have eb : turn k i v=b := turn_offset hi hb
  have rr := (cross_rotate (i:=0) (j:=h) hi (by omega) hh hu hv).mp
    (by simpa [turn_zero hi,ej,ea,eb] using cr)
  have pp := (C.present_rotate hi hu hv).mpr (by simpa [ea,eb] using p)
  have res := (C.rotate i hi).crossing_zero hk crit (C.represented_rotate all hi) len.1 len.2 hu hv rr pp
  simpa [turn_zero hi,ej] using (C.present_rotate hi (show 0<k by omega) hh).mp res

/-- A chord with nonconsecutive endpoints and a chord of cyclic length three crossing each other. -/
private theorem step3_cross_zero (hk : 7≤k) (lo : 2≤h) (hi : h+2≤k) :
    ∃ s, s<k ∧ crosses k 0 h s (turn k s 3) ∧ crosses k s (turn k s 3) 0 h := by
  by_cases hs : h<k-2
  · refine ⟨k-2,by omega,?_⟩
    have e : turn k (k-2) 3=1 := by unfold turn; split <;> omega
    rw [e]
    refine ⟨Or.inr ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩ <;> unfold inside offset <;> (repeat' split) <;> omega
  · refine ⟨k-1,by omega,?_⟩
    have e : turn k (k-1) 3=2 := by unfold turn; split <;> omega
    rw [e]
    refine ⟨Or.inr ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩ <;> unfold inside offset <;> (repeat' split) <;> omega

private theorem step3_cross (hk : 7≤k) (hi : i<k) (hj : j<k) (neq : i≠j) (diag : ¬near k i j) :
    ∃ s, s<k ∧ crosses k i j s (turn k s 3) ∧ crosses k s (turn k s 3) i j := by
  let h := offset k i j
  have hh : h<k := offset_lt hi hj
  have back : turn k i h=j := turn_offset hi hj
  have nh : ¬near k 0 h := fun e => diag (by simpa [turn_zero hi,back] using
    (near_rotate hi (show 0<k by omega) hh).mpr e)
  have nz : 0≠h := fun e => neq (by rw [←back,←e,turn_zero hi])
  unfold near consecutive at nh
  obtain ⟨s,hs,r,t⟩ := step3_cross_zero hk (h:=h) (by omega) (by omega)
  have h3 := turn_lt hs (show 3<k by omega)
  exact ⟨_,turn_lt hi hs,by simpa [turn_zero hi,back,turn_comp hi hs (show 3<k by omega)] using
    (cross_rotate hi (show 0<k by omega) hh hs h3).mpr r,
    by simpa [turn_zero hi,back,turn_comp hi hs (show 3<k by omega)] using
      (cross_rotate hi hs h3 (show 0<k by omega) hh).mpr t⟩

theorem Cycle.all_long (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical) (all : C.Represented)
    (hi : i<k) (hj : j<k) (ne : i≠j) (diag : ¬near k i j) (p : C.Present i j) :
    ∀ a b, a<k → b<k → long k a b → C.Present a b := by
  have h3 : 3<k := by omega
  have lengths (s) (hs : s<k) : long k s (turn k s 3) := by
    simpa [turn_zero hs] using (long_rotate hs (show 0<k by omega) h3).mpr
      (show long k 0 3 by unfold long offset; simp; omega)
  obtain ⟨s,hs,_,cs⟩ := step3_cross hk hi hj ne diag
  have start := C.crossing hk crit all hs (turn_lt hs h3) hi hj (lengths s hs) cs p
  have every : ∀ u, u<k → C.Present u (turn k u 3) := by
    apply around (P:=fun u => C.Present u (turn k u 3)) hs start
    intro u hu prev
    have eu : turn k u 1=nextNode k u := by unfold turn nextNode; split <;> split <;> omega
    have e4 : turn k (nextNode k u) 3=turn k u 4 := by
      rw [←eu,turn_comp hu (by omega) h3]
      have e : turn k 1 3=4 := by simp [turn,show 1+3<k by omega]
      rw [e]
    have cross : crosses k 1 4 0 3 := by unfold crosses inside offset; simp; omega
    apply C.crossing hk crit all (next_lt hu) (turn_lt (next_lt hu) h3) hu (turn_lt hu h3) (lengths _ (next_lt hu)) _ prev
    simpa [turn_zero hu,eu,e4] using (cross_rotate hu (show 1<k by omega) (show 4<k by omega) (show 0<k by omega) h3).mpr cross
  intro a b ha hb long'
  have nn : a≠b ∧ ¬near k a b := by
    unfold long offset at long'
    unfold near consecutive; split at long' <;> omega
  obtain ⟨u,hu,c,_⟩ := step3_cross hk ha hb nn.1 nn.2
  exact C.crossing hk crit all ha hb hu (turn_lt hu h3) long' c (every u hu)

end Graph
end Graffiti183
