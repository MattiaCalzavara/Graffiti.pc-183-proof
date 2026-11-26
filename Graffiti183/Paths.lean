import Graffiti183.Critical

namespace Graffiti183
namespace Graph
variable {G : Graph n}

def segment (f : Nat → Fin n) (a len : Nat) (x : Fin n) :=
  ∃ i, a ≤ i ∧ i < a+len ∧ f i = x

theorem segment_card {f : Nat → Fin n}
    (inj : ∀ i j, a ≤ i → i < a+len → a ≤ j → j < a+len → f i = f j → i = j) :
    card (segment f a len) = len := by
  let l := List.range' a len
  have hl : (l.map f).Nodup := nodup_map_on List.nodup_range' (by
    intro i hi j hj
    have hh := List.mem_range'_1.mp hi
    have hg := List.mem_range'_1.mp hj
    exact inj i j hh.1 hh.2 hg.1 hg.2)
  have eq : segment f a len = support (l.map f) := setext fun x => by
    simp only [segment,support,List.mem_map,l,List.mem_range'_1,and_assoc]
  simpa [eq, l] using (card_list hl : card (support (l.map f)) = _)

theorem segment_conn {f : Nat → Fin n} (pos : 0 < len)
    (edges : ∀ i, a ≤ i → i+1 < a+len → G.Adj (f i) (f (i+1))) :
    G.Conn (segment f a len) := by
  have mem (j) (h : j < len) : segment f a len (f (a+j)) := ⟨_,by omega,by omega,rfl⟩
  have first : segment f a len (f a) := ⟨_,by omega,by omega,rfl⟩
  have go (j) (h : j < len) : G.Reach (segment f a len) (f a) (f (a+j)) := by
    induction j with
    | zero => exact .refl first
    | succ j ih =>
      exact (ih (by omega)).tail (edges (a+j) (by omega) (by omega)) (mem _ h)
  refine ⟨f a,first,?_⟩
  rintro _ ⟨i,hi,hl,rfl⟩
  have h : a+(i-a)=i := by omega
  simpa [h] using go (i-a) (by omega)

def consecutive (i j : Nat) := i+1=j ∨ j+1=i

structure Line (G : Graph n) (len : Nat) where
  pt : Nat → Fin n
  inj : ∀ i j, i < len → j < len → pt i = pt j → i = j
  edge : ∀ i j, i < len → j < len → (G.Adj (pt i) (pt j) ↔ consecutive i j)

def Line.sites (L : G.Line k) := segment L.pt 0 k

theorem Line.mem (L : G.Line k) (h : i < k) : L.sites (L.pt i) :=
  ⟨i,Nat.zero_le _,by simpa using h,rfl⟩

theorem Line.cardSites (L : G.Line k) : card L.sites = k := by
  apply segment_card; simpa using fun i j (_ : 0 ≤ i) hi (_ : 0 ≤ j) hj => L.inj i j hi hj

theorem Line.bound (L : G.Line k) : k ≤ n := L.cardSites ▸ card_le L.sites

theorem Line.bip (L : G.Line k) : G.Bip L.sites := by
  classical
  let color := fun v => decide (∃ i, i < k ∧ L.pt i = v ∧ i % 2 = 0)
  have atPt (i) (hi : i < k) : color (L.pt i) = decide (i % 2 = 0) := by
    dsimp [color]
    congr 1
    apply propext
    refine ⟨?_,fun h => ⟨i,hi,rfl,h⟩⟩
    rintro ⟨j,hj,e,h⟩
    exact (L.inj _ _ hj hi e) ▸ h
  refine ⟨color,?_⟩
  rintro _ _ ⟨i,_,hi,rfl⟩ ⟨j,_,hj,rfl⟩ e
  simp at hi hj
  rw [atPt _ hi,atPt _ hj]
  have h := (L.edge _ _ hi hj).mp e
  unfold consecutive at h
  by_cases h₀ : i%2=0 <;> by_cases h₁ : j%2=0 <;> simp_all <;> omega

theorem Line.subconn (L : G.Line k) (ha : a+len ≤ k) (hl : 0 < len) :
    G.Conn (segment L.pt a len) :=
  segment_conn hl (fun i _ hi => (L.edge _ _ (by omega) (by omega)).mpr (.inl rfl))

theorem Line.subcard (L : G.Line k) (ha : a+len ≤ k) :
    card (segment L.pt a len) = len :=
  segment_card (fun i j _ hi _ hj => L.inj i j (by omega) (by omega))

def Line.reverse (L : G.Line k) : G.Line k where
  pt i := L.pt (k-1-i)
  inj i j hi hj h := by have := L.inj _ _ (by omega) (by omega) h; omega
  edge i j hi hj := by rw [L.edge _ _ (by omega) (by omega)]; unfold consecutive; omega

def Line.snoc (L : G.Line k) (z : Fin n) (fresh : ¬L.sites z)
    (ends : ∀ i, i < k → (G.Adj (L.pt i) z ↔ i+1=k)) : G.Line (k+1) where
  pt i := if i=k then z else L.pt i
  inj i j hi hj := by
    by_cases h : i=k <;> by_cases h' : j=k <;> simp only [h,h',ite_true,ite_false] <;>
      first | trivial | exact fun _ => rfl | exact L.inj _ _ (by omega) (by omega)
            | exact fun e => (fresh (e ▸ L.mem (by omega))).elim
            | exact fun e => (fresh (e.symm ▸ L.mem (by omega))).elim
  edge i j hi hj := by
    by_cases h : i=k <;> by_cases h' : j=k <;> simp only [h,h',ite_true,ite_false]
    · simp [consecutive,G.loopless]
    · have rev : G.Adj z (L.pt j) ↔ G.Adj (L.pt j) z := ⟨G.symm,G.symm⟩
      rw [rev, ends _ (by omega)]; unfold consecutive; omega
    · rw [ends _ (by omega)]; unfold consecutive; omega
    · exact L.edge _ _ (by omega) (by omega)

theorem Line.no_single_end (L : G.Line k) (maximal : ∀ {j}, G.Line j → j ≤ k) {z}
    (fresh : ¬L.sites z) :
    (¬ (∀ i, i < k → (G.Adj (L.pt i) z ↔ i+1=k))) ∧
    (¬ (∀ i, i < k → (G.Adj (L.pt i) z ↔ i=0))) := by
  constructor
  · intro h; have := maximal (L.snoc z fresh h); omega
  · intro h
    have fr : ¬L.reverse.sites z := by
      rintro ⟨i,_,hi,e⟩
      exact fresh ⟨k-1-i,by omega,by omega,e⟩
    have end' (i) (hi : i < k) : G.Adj (L.reverse.pt i) z ↔ i+1=k := by
      change G.Adj (L.pt (k-1-i)) z ↔ _
      rw [h _ (by omega)]
      omega
    have := maximal (L.reverse.snoc z fr end')
    omega

end Graph
end Graffiti183
