import Graffiti183.Obstruction
import Graffiti183.TwoVertices

namespace Graffiti183

/-- Graffiti.pc 183 (Written on the Wall II).
For every finite simple connected graph on at least two vertices, the maximum
number of leaves of a spanning tree plus the largest order of an induced bipartite
subgraph is at least the maximum degree of the square plus twice its radius. -/
theorem conjecture183 {n : Nat} (G : Graph n) (hn : 2 ≤ n) (con : G.Connected) :
    G.square.maxDegree + 2 * G.square.radius ≤ G.leafNumber + G.bipartiteNumber := by
  apply Classical.byContradiction
  intro fail
  exact Graph.critical_impossible con (Graph.critical_of_failure con hn fail)

/-- info: 'Graffiti183.conjecture183' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms conjecture183

/-- info: 'Graffiti183.Graph.two_vertex_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graph.two_vertex_invariants

end Graffiti183
