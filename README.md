# Convergence of Treschev's formally linearizable billiard

A proof, formally verified in Lean 4, that the power series of Treschev's billiard table converges for Diophantine rotation angles.

Consider a billiard table symmetric about two axes. There is exactly one formal power series for its boundary such that the billiard map near the two-periodic orbit is formally conjugate to a rotation by a given nonresonant angle (Colin de Verdière 1983, Treschev 2013). Treschev conjectured that the series converges for angles with good Diophantine properties. Wang and Zhang proved Gevrey regularity ([arXiv:2211.03182](https://arxiv.org/abs/2211.03182)).

**Theorem.** Let λ = e^{iθ} satisfy |λ^s − 1| ≥ γ|s|^{−τ} for all integers s ≠ 0, with some γ > 0. Then the series of the table (as a support function) has real coefficients and a positive radius of convergence, it is the only formal solution, and the conjugacy to the rotation can be chosen convergent.

## Status

- The theorem above is fully checked by Lean. There is no `sorry`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
- Also checked by Lean: the derivation of the functional equation from the reflection law, the coefficients f₂ and f₄, the consequence for actual billiard tables (Theorem 1.3 of the paper), and the same theorem in Treschev's own coordinates, where the boundary is a graph (Section 1.3).
- The paper has not been peer reviewed. Comments and corrections are welcome.

## Contents

| Path | What it is |
|---|---|
| [`paper/`](paper/) | The paper: [PDF](paper/treschev-convergence.pdf) and LaTeX source |
| [`lean/`](lean/) | The Lean 4 formalization, about 9900 lines |
| [`numerics/`](numerics/) | Python checks and their output; they are not part of the proof |

## Checking the proof

Install [elan](https://github.com/leanprover/elan), then run

```sh
cd lean
lake exe cache get   # downloads compiled Mathlib, several GB
lake build
```

Lean (v4.38.0-rc2) and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`. To list the axioms used by the theorems:

```sh
printf 'import Treschev\n#print axioms Treschev.treschev\n#print axioms Treschev.billiard\n#print axioms Treschev.treschev_graph\n' | lake env lean --stdin
```

The main theorem is `Treschev.treschev` in [`lean/Treschev/Final.lean`](lean/Treschev/Final.lean). To trust the result you need to read only its statement and the definitions it uses: `EL` (the functional equation) and `Formal` (a formal solution) in the same file, and the basic operations on double power series `DS`, `ix`, `cf`, `ofCf`, `K`, `mult`, `rot`, `dd`, `comp`, `cosc`, `sinc` (most of them are short names for Mathlib objects: `DS` is `MvPowerSeries (Fin 2) ℂ`, `cf` its `coeff` at the exponent `ix (j,k)`, `K` its `C`, `comp` is `PowerSeries.subst`, and `dd`, `cosc`, `sinc` are the derivative, cosine and sine series; `rot_eq_rescale` shows that `rot` is `MvPowerSeries.rescale`).

Two more theorems are stated in [`lean/Treschev/Table/`](lean/Treschev/Table/):

- `Treschev.billiard` in `Main.lean`: the convex table whose billiard map is analytically conjugate to a rotation near a two-periodic orbit (Theorem 1.3 of the paper). The Lean statement also says that the boundary does not lie on an ellipse near the bounce points. Besides Mathlib it uses one definition, `Bounce` in `Chord.lean` (the reflection law).
- `Treschev.treschev_graph` in `GraphMain.lean`: the theorem for the boundary given as a graph, with Treschev's multiplier λ_* = −λ. Besides `Formal` and the definitions above it uses `GraphSol`, `chordSq`, `force` in `GraphEq.lean` and `IsGraph`, `px`, `py` in `Graph.lean`.

### From the paper to the code

| Paper | Lean | File in `lean/Treschev/` |
|---|---|---|
| Lemma 3.1 (averaging operator) | `lemma_one` | `Main.lean` |
| Lemma 3.2 | `comp_zeta`, `tay_of_adapted` | `OneVar.lean` |
| Proposition 4.2 (Newton step) | `prop_two` | `Prop2.lean` |
| Lemma 5.2 (stability of the adapted coordinate) | `implicit_bound`, `zeta_stable` | `Implicit.lean`, `Next.lean` |
| Propositions 5.3, 5.4 (iteration) | `next_step`, `all_steps` | `Iterate.lean` |
| Lemma 6.1 (leading terms) | `lead_all` | `Leading.lean` |
| Starting point | `start_St` | `Start.lean` |
| Lemma 6.2 and the limit | `unsubst`, `limit_solution` | `Germ.lean`, `Limit.lean` |
| Uniqueness | `q_unique` | `Gauge.lean` |
| Theorem 1.2 (main theorem) | `treschev` | `Final.lean` |
| Equation (1.2) from the reflection law | `Supp.trajectory_iff` | `Table/Chord.lean` |
| Section 1.3, coordinates | `graph_converges` | `Table/Graph.lean` |
| Section 1.3, reduction | `to_graph`, `of_graph` | `Table/GraphEq.lean` |
| Theorem 1.2 in Treschev's coordinates | `treschev_graph` | `Table/GraphMain.lean` |
| Lemma 6.3 (coefficients f₂, f₄) | `f_coeff` | `Table/Coeff.lean` |
| Theorem 1.3 (billiard tables) | `billiard` | `Table/Main.lean` |

## Numerical checks

The scripts need Python 3 with `numpy` and `python-flint`. Run them from the `numerics` directory:

```sh
cd numerics
pip install numpy python-flint
python final_check.py            # the equation from the Lean theorem on the computed series
python series.py 40 gold 0 1500  # order, angle (gold | sqrt2 | e), third derivative, precision in bits
```

## License

The code in `lean/` and `numerics/` is released under the [Apache License 2.0](LICENSE). The text of the paper in `paper/` is © Dmitrii Pukhov.

## Use of AI

The proof, the formalization and the text were prepared with substantial use of an AI system (Claude, Anthropic).
