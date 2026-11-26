import Graffiti183.Diagonals

namespace Graffiti183.Graph
variable {G : Graph n}

/-- Members of the bag at side i have the same closed neighborhood on C as its vertex. -/
def Cycle.Bag (C : G.Cycle k) (i : Nat) (x : Fin n) :=
  ∀ t, t<k → (G.Step x (C.pt t) ↔ i=t ∨ near k i t)

def Cycle.BagCover (C : G.Cycle k) := ∀ x, ∃ i, i<k ∧ C.Bag i x

theorem Cycle.bag_cycle (C : G.Cycle k) (hi : i<k) : C.Bag i (C.pt i) :=
  fun _ ht => C.step_iff hi ht

theorem Cycle.rep_bag (C : G.Cycle k) (hi : i<k) (r : C.Rep x i (nextNode k i)) : C.Bag i x :=
  fun t ht => (r _ ht).trans (((C.rep_cycle hi) t ht).symm.trans (C.step_iff hi ht))

theorem Cycle.bag_rotate (C : G.Cycle k) (ho : o<k) (hi : i<k) :
    (C.rotate o ho).Bag i x ↔ C.Bag (turn k o i) x := by
  have equiv (t) (ht : t<k) : (turn k o i=turn k o t ∨ near k (turn k o i) (turn k o t)) ↔
      (i=t ∨ near k i t) := or_congr ⟨turn_inj ho hi ht,congrArg _⟩ (near_rotate ho hi ht)
  constructor
  · intro r t ht
    have q := (r _ (offset_lt ho ht)).trans (equiv _ (offset_lt ho ht)).symm
    simpa [Cycle.rotate,turn_offset ho ht] using q
  · exact fun r t ht => (r _ (turn_lt ho ht)).trans (equiv _ ht)

theorem Cycle.bagCover_rotate (C : G.Cycle k) (ho : o<k) (cover : C.BagCover) :
    (C.rotate o ho).BagCover := by
  intro x
  obtain ⟨i,hi,b⟩ := cover x
  exact ⟨_,offset_lt ho hi,(C.bag_rotate ho (offset_lt ho hi)).mpr (by simpa [turn_offset ho hi] using b)⟩

theorem next_of_near (hi : i<k) (hj : j<k) (e : near k i j) : j=nextNode k i ∨ i=nextNode k j := by
  unfold near consecutive at e
  unfold nextNode
  split <;> split <;> omega

theorem Cycle.bag_cover (C : G.Cycle k) (hk : 7≤k) (crit : G.Critical) (all : C.Represented) :
    C.BagCover := by
  intro x
  obtain ⟨i,hi,j,hj,ne,r⟩ := all x
  have nb := C.no_diagonal hk crit all hi hj ne ⟨x,r⟩
  rcases next_of_near hi hj nb with h|h
  · exact ⟨i,hi,C.rep_bag hi (h ▸ r)⟩
  · exact ⟨j,hj,C.rep_bag hj (h ▸ r.swap)⟩

theorem Cycle.bag_unique (C : G.Cycle k) (hk : 7≤k) (hi : i<k) (hj : j<k)
    (a : C.Bag i x) (b : C.Bag j x) : i=j := by
  let h := offset k i j
  have hh : h<k := offset_lt hi hj
  have back : turn k i h=j := turn_offset hi hj
  let D := C.rotate i hi
  have a' : D.Bag 0 x := (C.bag_rotate hi (by omega)).mpr (by simpa [turn_zero hi] using a)
  have b' : D.Bag h x := (C.bag_rotate hi hh).mpr (by simpa [back] using b)
  have both (t) (ht : t<k) : (0=t ∨ near k 0 t) ↔ (h=t ∨ near k h t) := (a' t ht).symm.trans (b' t ht)
  have e := (both 0 (by omega)).mp (.inl rfl)
  have f := (both 1 (by omega)).mp (by unfold near consecutive; omega)
  have g := (both (k-1) (by omega)).mp (by unfold near consecutive; omega)
  unfold near consecutive at e f g
  have z : h=0 := by omega
  rw [←back,z,turn_zero hi]

private theorem bag_same_zero (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (a : C.Bag 0 x) (b : C.Bag 0 y) : G.Step x y := by
  have near' : 0=k-1 ∨ near k 0 (k-1) := by unfold near consecutive; omega
  have missed : ¬(0=k-2 ∨ near k 0 (k-2)) := by unfold near consecutive; omega
  apply claw_join cf ((a _ (by omega)).mpr near').rev ((b _ (by omega)).mpr near').rev
    ((C.step_iff (show k-1<k by omega) (show k-2<k by omega)).mpr (by unfold near consecutive; omega))
  · exact fun e => missed ((a _ (by omega)).mp e)
  · exact fun e => missed ((b _ (by omega)).mp e)

private theorem bag_neighbor_zero (C : G.Cycle k) (hk : 7≤k) (maximal : ∀ {j}, G.Line j → j<k)
    (a : C.Bag 0 x) (b : C.Bag 1 y) : G.Step x y := by
  apply Classical.byContradiction
  intro missed
  have fx : ¬C.sites x := by
    rintro ⟨i,_,hi,rfl⟩
    have h := C.bag_unique hk (by omega) (by omega) a (C.bag_cycle (show i<k by omega))
    exact missed ((b i (by omega)).mpr (by unfold near consecutive; omega)).rev
  have fy : ¬C.sites y := by
    rintro ⟨i,_,hi,rfl⟩
    have h := C.bag_unique hk (by omega) (by omega) b (C.bag_cycle (show i<k by omega))
    exact missed ((a i (by omega)).mpr (by unfold near consecutive; omega))
  let L := C.part 2 (k-2) (by omega) (by omega)
  have fresh {w} (f : ¬C.sites w) : ¬L.sites w := by
    rintro ⟨i,_,hi,e⟩
    exact f ⟨2+i,by omega,by omega,e⟩
  have last (i) (hi : i<k-2) : G.Adj (L.pt i) x ↔ i+1=k-2 := by
    change G.Adj (C.pt (2+i)) x ↔ _
    rw [←C.outside_step fx (by omega),a _ (by omega)]; unfold near consecutive; omega
  let M := L.snoc x (fresh fx) last
  have fm : ¬M.sites y := by
    rintro ⟨i,_,hi,e⟩
    change (if i=k-2 then x else C.pt (2+i))=y at e
    split at e
    · exact missed (.inl e)
    · exact fy ⟨_,by omega,by omega,e⟩
  apply (M.no_single_end (fun P => by have := maximal P; omega) fm).2
  intro i hi
  change G.Adj (if i=k-2 then x else C.pt (2+i)) y ↔ i=0
  split
  · exact ⟨fun e => (missed (.inr e)).elim,fun h => by omega⟩
  · rw [←C.outside_step fy (by omega),b _ (by omega)]; unfold near consecutive; omega

theorem Cycle.bags_close (C : G.Cycle k) (hk : 7≤k) (cf : G.ClawFree)
    (maximal : ∀ {j}, G.Line j → j<k) (hi : i<k) (hj : j<k)
    (a : C.Bag i x) (b : C.Bag j y) (close : i=j ∨ near k i j) : G.Step x y := by
  have zero {s v} (hs : s<k) (r : C.Bag s v) : (C.rotate s hs).Bag 0 v :=
    (C.bag_rotate hs (by omega)).mpr (by simpa [turn_zero hs] using r)
  have next {s v w} (hs : s<k) (r : C.Bag s v) (q : C.Bag (nextNode k s) w) : G.Step v w := by
    have e : turn k s 1=nextNode k s := by unfold turn nextNode; split <;> split <;> omega
    exact bag_neighbor_zero (C.rotate s hs) hk maximal (zero hs r)
      ((C.bag_rotate hs (by omega)).mpr (by simpa [e] using q))
  rcases close with rfl|e
  · exact bag_same_zero (C.rotate i hi) hk cf (zero hi a) (zero hi b)
  · rcases next_of_near hi hj e with h|h
    · exact next hi a (h ▸ b)
    · exact (next hj b (h ▸ a)).rev

end Graffiti183.Graph
