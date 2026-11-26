import Graffiti183.Cycles

namespace Graffiti183
namespace Graph

/-- Coordinates modulo k with arguments already in [0,k). -/
def turn (k o i : Nat) := if o+i < k then o+i else o+i-k
def offset (k o i : Nat) := if o ≤ i then i-o else k+i-o
def inc (k i t : Nat) := i=t ∨ nextNode k t=i
def long (k i j : Nat) := 3 ≤ offset k i j ∧ offset k i j + 3 ≤ k
def inside (k i j a : Nat) := 0 < offset k i a ∧ offset k i a < offset k i j
def crosses (k i j a b : Nat) :=
  (inside k i j a ∧ inside k j i b) ∨ (inside k i j b ∧ inside k j i a)

theorem turn_lt (ho : o<k) (hi : i<k) : turn k o i < k := by unfold turn; split <;> omega
theorem offset_lt (ho : o<k) (hi : i<k) : offset k o i < k := by unfold offset; split <;> omega
theorem turn_zero (ho : o<k) : turn k o 0=o := by simp [turn,ho]
theorem offset_self (i : Nat) : offset k i i=0 := by simp [offset]
theorem turn_offset (ho : o<k) (hi : i<k) : turn k o (offset k o i)=i := by
  unfold offset turn; split <;> split <;> omega
theorem offset_turn (ho : o<k) (hi : i<k) : offset k o (turn k o i)=i := by
  unfold offset turn; split <;> split <;> omega
theorem turn_inj (ho : o<k) (hi : i<k) (hj : j<k) (h : turn k o i=turn k o j) : i=j := by
  rw [←offset_turn ho hi, ←offset_turn ho hj,h]
theorem offset_rotate (ho : o<k) (hi : i<k) (hj : j<k) :
    offset k (turn k o i) (turn k o j) = offset k i j := by
  unfold turn offset; split <;> split <;> split <;> split <;> omega
theorem near_rotate (ho : o<k) (hi : i<k) (hj : j<k) :
    near k (turn k o i) (turn k o j) ↔ near k i j := by
  unfold near consecutive turn; split <;> split <;> omega
theorem inc_rotate (ho : o<k) (hi : i<k) (ht : t<k) :
    inc k (turn k o i) (turn k o t) ↔ inc k i t := by
  unfold inc nextNode turn; split <;> split <;> split <;> split <;> omega
theorem next_lt (hi : i<k) : nextNode k i < k := by unfold nextNode; split <;> omega
theorem turn_next (ho : o<k) (hi : i<k) :
    turn k o (nextNode k i) = nextNode k (turn k o i) := by
  unfold turn nextNode; split <;> split <;> split <;> split <;> omega
theorem turn_comp (ho : o<k) (hi : i<k) (hj : j<k) :
    turn k (turn k o i) j = turn k o (turn k i j) := by
  unfold turn; split <;> split <;> split <;> split <;> omega
theorem long_rotate (ho : o<k) (hi : i<k) (hj : j<k) :
    long k (turn k o i) (turn k o j) ↔ long k i j := by simp [long,offset_rotate ho hi hj]
theorem long_rev (_hi : i<k) (_hj : j<k) : long k i j ↔ long k j i := by
  unfold long offset; split <;> split <;> omega
theorem cross_rotate (ho : o<k) (hi : i<k) (hj : j<k) (ha : a<k) (hb : b<k) :
    crosses k (turn k o i) (turn k o j) (turn k o a) (turn k o b) ↔ crosses k i j a b := by
  simp only [crosses,inside,offset_rotate ho hi hj,offset_rotate ho hj hi,
    offset_rotate ho hi ha,offset_rotate ho hi hb,offset_rotate ho hj ha,offset_rotate ho hj hb]

variable {G : Graph n}

def Cycle.rotate (C : G.Cycle k) (o : Nat) (ho : o<k) : G.Cycle k where
  pt i := C.pt (turn k o i)
  inj _ _ hi hj e := turn_inj ho hi hj (C.inj _ _ (turn_lt ho hi) (turn_lt ho hj) e)
  edge _ _ hi hj := (C.edge _ _ (turn_lt ho hi) (turn_lt ho hj)).trans (near_rotate ho hi hj)

theorem Cycle.sites_rotate (C : G.Cycle k) (ho : o<k) : (C.rotate o ho).sites = C.sites := by
  apply setext; intro x
  constructor
  · rintro ⟨i,_,hi,rfl⟩
    exact C.mem (turn_lt ho (by omega))
  · rintro ⟨i,_,hi,rfl⟩
    have hii : i<k := by omega
    exact ⟨offset k o i,by omega,by have := offset_lt ho hii; omega,
      congrArg C.pt (turn_offset ho hii)⟩

def Cycle.part (C : G.Cycle k) (a len : Nat) (bound : a+len≤k) (short : len<k) : G.Line len where
  pt i := C.pt (a+i)
  inj i j hi hj e := by have := C.inj _ _ (by omega) (by omega) e; omega
  edge i j hi hj := by rw [C.edge _ _ (by omega) (by omega)]; unfold near consecutive; omega

theorem Cycle.no_pair_zero (C : G.Cycle k) (hk : 6≤k) (maximal : ∀ {j}, G.Line j → j<k)
    {x : Fin n} (fresh : ¬C.sites x) (touch : ∃ i, i<k ∧ G.Adj (C.pt i) x)
    (pair : ∀ i, i<k → G.Adj (C.pt i) x → inc k 0 i) : False := by
  let L := C.part 0 (k-1) (by omega) (by omega)
  let M := C.part 1 (k-1) (by omega) (by omega)
  have bound {j} (P : G.Line j) : j≤k-1 := by have := maximal P; omega
  have freshL : ¬ L.sites x := by
    rintro ⟨i,_,hi,e⟩
    exact fresh ⟨0+i,by omega,by omega,e⟩
  have freshM : ¬ M.sites x := by
    rintro ⟨i,_,hi,e⟩
    exact fresh ⟨1+i,by omega,by omega,e⟩
  by_cases h : G.Adj (C.pt 0) x
  · apply (L.no_single_end bound freshL).2
    intro i hi
    change G.Adj (C.pt (0+i)) x ↔ _
    simp only [Nat.zero_add]
    refine ⟨fun e => ?_,fun he => he ▸ h⟩
    have := pair i (by omega) e
    unfold inc nextNode at this; split at this <;> omega
  · obtain ⟨u,hu,ue⟩ := touch
    have hlast := pair u hu ue
    have un : u≠0 := fun eq => h (eq ▸ ue)
    have uk : u+1=k := by unfold inc nextNode at hlast; split at hlast <;> omega
    apply (M.no_single_end bound freshM).1
    intro i hi
    change G.Adj (C.pt (1+i)) x ↔ _
    refine ⟨fun e => ?_,fun eq => (show u=1+i by omega) ▸ ue⟩
    have hh := pair (1+i) (by omega) e
    unfold inc nextNode at hh; split at hh <;> omega

theorem Cycle.no_pair (C : G.Cycle k) (hk : 6≤k) (maximal : ∀ {j}, G.Line j → j<k)
    {x : Fin n} (fresh : ¬C.sites x) (touch : ∃ i, i<k ∧ G.Adj (C.pt i) x)
    (ho : o<k) (pair : ∀ i, i<k → G.Adj (C.pt i) x → inc k o i) : False := by
  apply (C.rotate o ho).no_pair_zero hk maximal (by simpa [C.sites_rotate ho] using fresh)
  · obtain ⟨i,hi,h⟩ := touch
    exact ⟨offset k o i,offset_lt ho hi,by simpa [Cycle.rotate,turn_offset ho hi] using h⟩
  · intro i hi e
    have hh := pair _ (turn_lt ho hi) e
    have hz := inc_rotate (i:=0) ho (by omega) hi
    rw [turn_zero ho] at hz
    exact hz.mp hh

theorem Cycle.odd_of_wall (C : G.Cycle k) (hk : 6≤k) (maximal : ∀ {j}, G.Line j → j<k)
    (con : G.Connected) (crit : G.Critical) : k%2=1 := by
  by_cases even : k%2=0
  · let d := segment C.pt 1 (k-2)
    have dc : G.Conn d := C.subconn (by omega) (by omega)
    have ds : card d=k-2 := C.subcard (by omega)
    have cover : Sub (G.closed C.sites) (G.closed d) := by
      rintro x ⟨v,⟨i,_,hi,rfl⟩,step⟩
      have mem (j) (h : 1≤j) (h' : j+1<k) : d (C.pt j) := ⟨_,h,by omega,rfl⟩
      by_cases inside : C.sites x
      · obtain ⟨j,_,hj,rfl⟩ := inside
        by_cases h0 : j=0
        · subst j
          exact ⟨_,mem 1 (by omega) (by omega),.inr ((C.edge 1 0 (by omega) (by omega)).mpr (.inl (.inr rfl)))⟩
        by_cases hlast : j+1=k
        · exact ⟨_,mem (j-1) (by omega) (by omega),.inr ((C.edge (j-1) j (by omega) (by omega)).mpr (.inl (.inl (by omega))))⟩
        exact closed_self (mem j (by omega) (by omega))
      · apply Classical.byContradiction
        intro miss
        have e := step.elim (fun eq => (inside (eq ▸ C.mem (by omega))).elim) id
        apply C.no_pair_zero hk maximal inside ⟨i,by omega,e⟩
        intro j hj ej
        by_cases h0 : j=0
        · exact .inl h0.symm
        by_cases hlast : j+1=k
        · exact .inr (by simp [nextNode,hlast])
        exact (miss ⟨_,mem j (by omega) (by omega),.inr ej⟩).elim
    have h := local_bound con (C.bip_even even) dc cover
    rw [C.cardSites,ds] at h
    have := crit.wall
    omega
  · omega

end Graffiti183.Graph
