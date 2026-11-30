# Spanning-tree leaves, induced bipartite subgraphs, and the radius of the graph square

**Mattia Calzavara · Preprint v1.1 · November 27, 2026 · Awaiting peer review**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24658843.svg)](https://doi.org/10.5281/zenodo.24658843)

We prove Conjecture 183 from *Written on the Wall II*. For every finite simple connected graph on at least two vertices,

$$
L_{\mathrm s}(G)+b(G)\;\ge\;\Delta(G^2)+2\,\mathrm{rad}(G^2).
$$

Here the left side counts the maximum number of leaves in a spanning tree and the maximum order of an induced bipartite subgraph. The maximum degree and radius on the right are both evaluated in the square. The six-cycle attains equality.

[Read the paper (PDF)](docs/Calzavara_Graffiti183_Preprint_v1.1.pdf) · [LaTeX source](docs/note.tex) · [Formal theorem](Graffiti183.lean) · [Verification output](docs/verification.txt) · [Audit report](AUDIT_REPORT.md) · [Version history](CHANGELOG.md)

## Citation

Calzavara, M. (2026). *Spanning-tree leaves, induced bipartite subgraphs, and the radius of the graph square* (Version 1.1) [Preprint]. Zenodo. [DOI 10.5281/zenodo.24658843](https://doi.org/10.5281/zenodo.24658843).

## Proof

A connected-domination extension lemma and a distance count force a hypothetical counterexample to contain a dominating induced odd cycle. Each vertex then determines a pair of endpoints on a polygon. The crossing argument forces a center of eccentricity at most two if a diagonal occurs. With only sides present, every vertex has at least two vertices outside its radius-two ball. Both alternatives contradict the distance count.

## Reproduce the formal verification

Install Git, Bash and [Elan](https://github.com/leanprover/elan#installation) for your platform. Start a new shell with Elan on `PATH`. The proof uses Lean 4.36.0 and the standard library shipped with it. Lake has no external package dependencies.

The [archived proof revision](https://github.com/MattiaCalzavara/Graffiti.pc-183-proof/tree/6e20d7d0884d85f671de4030c2672bb865f61e1f) contains the exact Lean sources audited for v1.1. To reproduce the checks against that public revision in a fresh working directory, run

```sh
git clone https://github.com/MattiaCalzavara/Graffiti.pc-183-proof.git
cd Graffiti.pc-183-proof
git checkout --detach 6e20d7d0884d85f671de4030c2672bb865f61e1f
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake clean
lake build --wfail
lake env lean Graffiti183.lean
./verify.sh
```

The root module contains two exact-output guards for `#print axioms`. A change in either dependency list fails the build. To see both lists on the archived revision, run

```sh
printf '%s\n' 'import Graffiti183' '#print axioms Graffiti183.conjecture183' \
  '#print axioms Graffiti183.Graph.two_vertex_invariants' | lake env lean --stdin
```

In the v1.1 checkout, run `lake env lean Audit.lean` after building to print the audit. Each theorem uses precisely `propext`, `Classical.choice` and `Quot.sound`. The Bash script rebuilds, runs `leanchecker --fresh`, then pipes a dependency export rooted at both theorems into `nanoda_bin` with a hard-error axiom allowlist. Use the pinned release's `leanchecker`, `leanexport` and `nanoda_bin` through `lake env`. The local run checked 3,404 declarations. Verification concerns the formal statements. The correspondence of the definitions with the catalogue and the written proof still merits human review.

## Repository and proof correspondence

`Graffiti183.lean` states the main theorem. The modules in `Graffiti183/` supply its dependencies. `Finite.lean`, `Graph.lean`, `Trees.lean` and `Metric.lean` define the invariants. `TwoVertices.lean` evaluates all four on the connected two-vertex graph. `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` specify the build. The verification workflow is in `.github/workflows/`.

| Step in the paper | Lean source |
| --- | --- |
| Connected-domination extension | [Domination.lean](Graffiti183/Domination.lean) |
| Prior leaf bounds and distance reduction | [Claws.lean](Graffiti183/Claws.lean), [Critical.lean](Graffiti183/Critical.lean) |
| Longest induced paths and cycle neighborhoods | [Paths.lean](Graffiti183/Paths.lean), [Cycles.lean](Graffiti183/Cycles.lean), [Traces.lean](Graffiti183/Traces.lean) |
| Crossing and incidence | [Polygon.lean](Graffiti183/Polygon.lean), [Crossings.lean](Graffiti183/Crossings.lean), [Diagonals.lean](Graffiti183/Diagonals.lean) |
| Side classes and final contradiction | [Bags.lean](Graffiti183/Bags.lean), [Obstruction.lean](Graffiti183/Obstruction.lean) |

## Build the paper

With latexmk and a TeX installation that includes TikZ, run `cd docs && latexmk -pdf -halt-on-error -jobname=Calzavara_Graffiti183_Preprint_v1.1 note.tex`. The static site and the paper are distributed together in `docs/`. For GitHub Pages, select **Deploy from a branch → main → /docs** under **Settings → Pages**.

The paper describes the role of OpenAI Codex in developing the argument, implementing the proof, and preparing the text. See the [official catalogue, Conjecture 183](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) and the [project license](LICENSE).
