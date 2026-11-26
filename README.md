# Spanning-tree leaves, induced bipartite subgraphs, and the radius of the graph square

**Mattia Calzavara · Research note · November 26, 2026**

We prove Conjecture 183 from *Written on the Wall II*. For every finite simple connected graph on at least two vertices,

$$
L_{\mathrm s}(G)+b(G)\;\ge\;\Delta(G^2)+2\,\mathrm{rad}(G^2).
$$

Here the left side counts the maximum number of leaves in a spanning tree and the maximum order of an induced bipartite subgraph. The maximum degree and radius on the right are both evaluated in the square. The six-cycle attains equality.

[Read the paper (PDF)](docs/note.pdf) · [LaTeX source](docs/note.tex) · [Formal theorem](Graffiti183.lean) · [Verification output](docs/verification.txt)

## Proof

A connected-domination extension lemma and a distance count force a hypothetical counterexample to contain a dominating induced odd cycle. Each vertex then determines a pair of endpoints on a polygon. The crossing argument forces a center of eccentricity at most two if a diagonal occurs. With only sides present, every vertex has at least two vertices outside its radius-two ball. Both alternatives contradict the distance count.

## Reproduce the formal verification

Use [Elan](https://github.com/leanprover/elan) to provide the Lean release pinned in `lean-toolchain`. From the repository root, run

```sh
lake build --wfail
```

The project uses Lean 4.36.0 and its standard library. To repeat the kernel replay and external check, run the following with Bash and the pinned toolchain's `leanchecker`, `leanexport`, and `nanoda_bin` executables available through `lake env`.

```sh
./verify.sh
```

The script checks the general inequality and the values for the two-vertex graph. The recorded Nanoda run checked 3,404 declarations. Its axiom allowlist contains only `propext`, `Classical.choice`, and `Quot.sound`.

| Step in the paper | Lean source |
| --- | --- |
| Connected-domination extension | [Domination.lean](Graffiti183/Domination.lean) |
| Distance reduction | [Critical.lean](Graffiti183/Critical.lean) |
| Longest induced paths and cycle neighborhoods | [Cycles.lean](Graffiti183/Cycles.lean), [Traces.lean](Graffiti183/Traces.lean) |
| Crossing and incidence | [Crossings.lean](Graffiti183/Crossings.lean), [Diagonals.lean](Graffiti183/Diagonals.lean) |
| Side classes and final contradiction | [Bags.lean](Graffiti183/Bags.lean), [Obstruction.lean](Graffiti183/Obstruction.lean) |

## Build the paper

With latexmk and a TeX installation that includes TikZ, run `cd docs && latexmk -pdf -halt-on-error note.tex`. The static site and the paper are distributed together in `docs/`. For GitHub Pages, select **Deploy from a branch → main → /docs** under **Settings → Pages**.

The paper describes the role of OpenAI Codex in developing the argument, implementing the proof, and preparing the text. See the [original conjecture (p. 107)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=107) and the [project license](LICENSE).
