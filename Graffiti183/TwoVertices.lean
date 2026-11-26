import Graffiti183.Claws
import Graffiti183.Metric

namespace Graffiti183.Graph

/-- On two vertices both ends of the single spanning edge are leaves. -/
theorem two_vertex_invariants (G : Graph 2) (con : G.Connected) :
    G.leafNumber = 2 ∧ G.bipartiteNumber = 2 ∧
    G.square.maxDegree = 1 ∧ G.square.radius = 1 := by
  have cases₂ (v : Fin 2) : v=0 ∨ v=1 := by omega
  obtain ⟨u,v,_,hu,_,hv,edge⟩ := con.boundary (a:=0) (b:=1) (t:=single 0)
    trivial trivial rfl (by decide : (1 : Fin 2) ≠ 0)
  change u=0 at hu
  change v≠0 at hv
  have e01 : G.Adj 0 1 := (cases₂ v |>.resolve_left hv) ▸ (hu ▸ edge)
  have each (a b : Fin 2) : G.Step a b := by
    rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl
    exact .inl rfl
    exact .inr e01
    exact .inr (G.symm e01)
    exact .inl rfl
  let E : EdgeRel 2 := addEdge (fun _ _ => False) 0 1
  have both : ins (1 : Fin 2) (single 0) = full :=
    setext fun v => ⟨fun _ => trivial,fun _ => (cases₂ v).elim Or.inr Or.inl⟩
  have tree : G.TreeOn full E :=
    both ▸ (TreeOn.one (G:=G) 0).attach (u:=0) rfl (by decide : (1 : Fin 2) ≠ 0) e01
  have leaves : Leaf E = full := by
    apply setext; intro v
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    rcases cases₂ v with rfl|rfl
    · exact ⟨1,by simp [E,addEdge],by simp [E,addEdge]⟩
    · exact ⟨0,by simp [E,addEdge],by simp [E,addEdge]⟩
  have lb := tree.leaf_bound
  rw [leaves,card_full] at lb
  have lu : G.leafNumber ≤ 2 := maximum_le _ _
  have bip : G.Bip full := by
    refine ⟨fun v => decide (v=1),?_⟩
    intro a b _ _ adj
    rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;>
      first | exact (G.loopless _ adj).elim | decide
  have bb := bip.le_number
  rw [card_full] at bb
  have bu : G.bipartiteNumber ≤ 2 := maximum_le _ _
  have neighbors (a : Fin 2) : G.square.Adj a = fun b => ¬single a b := by
    apply setext; intro b
    exact ⟨fun e => Ne.symm e.1,fun h => ⟨Ne.symm h,a,.inl rfl,each a b⟩⟩
  have deg (a : Fin 2) : G.square.degree a = 1 := by
    unfold degree; rw [neighbors]
    have h := card_compl (single a)
    rw [card_single] at h
    omega
  obtain ⟨a,da⟩ := max_degree_attained (G:=G.square) 0
  have sq (b : Fin 2) : G.square.Steps 0 1 b :=
    steps_one.mpr (square_step.mpr (steps_two.mpr ⟨0,.inl rfl,each 0 b⟩))
  have ru := radius_le sq
  have spec := (least_spec (p:=fun k => ∃ a, ∀ b, G.square.Steps a k b) ⟨1,0,sq⟩).1
  change ∃ a, ∀ b, G.square.Steps a G.square.radius b at spec
  obtain ⟨c,rc⟩ := spec
  have rp : G.square.radius ≠ 0 := by
    intro zero
    obtain ⟨d,ne⟩ := different_vertex (by decide : 2≤2) c
    exact ne (steps_zero.mp (zero ▸ rc d)).symm
  exact ⟨by omega,by omega,da.symm.trans (deg a),by omega⟩

end Graffiti183.Graph
