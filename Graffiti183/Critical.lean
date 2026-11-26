import Graffiti183.Claws
import Graffiti183.Metric

namespace Graffiti183

theorem nodup_map_on {l : List α} {f : α → β} (hl : l.Nodup)
    (h : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn (fun i hi j hj => h i (.tail _ hi) j (.tail _ hj))⟩
    intro hm
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
    exact ha ((h i (.tail _ hi) a (.head _) eq) ▸ hi)

namespace Graph
variable {G : Graph n}

/-- The inequality in the prompt, with both invariants on the right evaluated in the square. -/
def Claim (G : Graph n) : Prop :=
  G.square.maxDegree + 2 * G.square.radius ≤ G.leafNumber + G.bipartiteNumber

structure Critical (G : Graph n) : Prop where
  uniqueFar : ∃ v z, G.dist v z = 3 ∧ ∀ w, (¬G.Steps v 2 w) ↔ w = z
  noCenter : ∀ v, ∃ w, ¬G.Steps v 2 w
  clawfree : G.ClawFree
  wall : G.leafNumber + G.bipartiteNumber ≤ n+1

theorem critical_of_failure (con : G.Connected) (hn : 2 ≤ n) (fail : ¬G.Claim) : G.Critical := by
  classical
  unfold Claim at fail
  let r := G.square.radius
  let delta := G.square.maxDegree
  obtain ⟨v,hv⟩ := max_degree_attained (G:=G.square) ⟨0,by omega⟩
  let F := fun w => ¬G.Steps v 2 w
  let q := card F
  have heq : (fun w => G.Steps v 2 w) = ins v (G.square.Adj v) := by
    apply setext; intro w
    rw [← square_step]
    change (v = w ∨ _) ↔ (w = v ∨ _)
    rw [eq_comm]
  have sum := card_compl (fun w => G.Steps v 2 w)
  change card (fun w => G.Steps v 2 w) + q = n at sum
  rw [heq,card_ins (G.square.loopless v)] at sum
  change G.square.degree v + 1 + q = n at sum
  rw [hv] at sum
  change delta + 1 + q = n at sum
  change ¬delta + 2*r ≤ G.leafNumber + G.bipartiteNumber at fail
  have base := baseline con hn
  have hr : 2 ≤ r := by omega
  obtain ⟨w,far⟩ := number_max (G.dist v) v
  let e := G.dist v w
  have reach (u) : G.Steps v e u := (dist_steps con v u).mono (far u)
  have cen (u) : G.square.Steps v ((e+1)/2) u := square_steps.mpr ((reach u).mono (by omega))
  have rb : r ≤ (e+1)/2 := radius_le cen
  have he : 3 ≤ e := by omega
  obtain ⟨f,h0,_,lev,path⟩ := geodesic con v w
  change ∀ i, i ≤ e → G.dist v (f i) = i at lev
  change ∀ i j, i ≤ j → j ≤ e → G.Steps (f i) (j-i) (f j) at path
  let inds := List.range' 3 (e-2)
  let tailSet := support (inds.map f)
  have idx {i} : i ∈ inds ↔ 3 ≤ i ∧ i ≤ e := by
    simp only [inds,List.mem_range'_1]; omega
  have distinct : (inds.map f).Nodup := nodup_map_on List.nodup_range' (by
    intro i hi j hj h
    rw [← lev i (idx.mp hi).2, ← lev j (idx.mp hj).2, h])
  have size : card tailSet = e-2 := by simpa [tailSet, inds] using card_list distinct
  have sub : Sub tailSet F := by
    rintro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    intro near
    have h := near.dist_le
    have h' := lev i (idx.mp hi).2
    have := (idx.mp hi).1
    omega
  have bound : e-2 ≤ q := size ▸ card_mono sub
  have eqsize : q = e-2 := by omega
  have allFar : tailSet = F := eq_of_sub_card sub (by change q ≤ card tailSet; omega)
  have step1 : G.Steps v 1 (f 1) := by simpa [h0] using path 0 1 (by decide) (by omega)
  have shift (u) : G.Steps (f 1) (max 3 (e-1)) u := by
    by_cases h : G.Steps v 2 u
    · exact (step1.rev.add h).mono (Nat.le_max_left _ _)
    · have mem : tailSet u := by rw [allFar]; exact h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      have ⟨h₁,h₂⟩ := idx.mp hi
      exact (path 1 i (by omega) h₂).mono (by omega)
  have radiusShift := radius_le shift
  have rad := square_radius con
  change r = (G.radius + 1)/2 at rad
  have r2 : r = 2 := by omega
  have e3 : e = 3 := by omega
  refine ⟨⟨v,f 3,lev 3 (by omega),?_⟩,?_,?_,by omega⟩
  · intro u
    change F u ↔ _
    rw [← allFar]
    simp [tailSet, support, inds, e3]
  · intro a
    apply Classical.byContradiction
    intro no
    have all (u) : G.square.Steps a 1 u := by
      apply square_steps.mpr
      apply Classical.byContradiction
      exact fun h => no ⟨u,h⟩
    have low : r ≤ 1 := radius_le all
    omega
  · apply Classical.byContradiction
    intro claw
    have := claw_bound con claw
    omega

end Graph
end Graffiti183
