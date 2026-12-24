# Convergence of Treschev's formally linearizable billiard

A proof, formally verified in Lean 4, that the power series of Treschev's billiard table converges for Diophantine rotation angles.

Consider a billiard table symmetric about two axes. There is exactly one formal power series for its boundary such that the billiard map near the two-periodic orbit is formally conjugate to a rotation by a given nonresonant angle (Colin de Verdière 1983, Treschev 2013). Treschev conjectured that the series converges for angles with good Diophantine properties. Wang and Zhang proved Gevrey regularity ([arXiv:2211.03182](https://arxiv.org/abs/2211.03182)).

**Theorem.** Let λ = e^{iθ} satisfy |λ^s − 1| ≥ γ|s|^{−τ} for all integers s ≠ 0, with some γ > 0. Then the series of the table (as a support function) has real coefficients and a positive radius of convergence, it is the only formal solution, and the conjugacy to the rotation can be chosen convergent.

**Any dimension.** A second paper proves the same for billiards in R^{n+1} symmetric with respect to all coordinate hyperplanes, for every n ≥ 1. This is Conjecture 1 of Treschev's paper [arXiv:1612.00187](https://arxiv.org/abs/1612.00187): the series of the boundary converges and is unique. The conjugacy is not unique, and it can be chosen convergent.

## Status

- The planar theorem above is fully checked by Lean. There is no `sorry`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are used.
- Also checked by Lean: the derivation of the functional equation from the reflection law, the coefficients f₂ and f₄, the consequence for actual billiard tables (Theorem 1.3 of the paper), and the same theorem in Treschev's own coordinates, where the boundary is a graph (Section 1.3).
- The convergence theorem in any dimension is also fully checked by Lean, under the same conditions.
- **Not** checked by Lean, with ordinary proofs in the second paper:
  - the consequence for actual domains in R^{n+1} (Theorem 1.3);
  - the derivation of the equation from the reflection law in R^{n+1};
  - one detail of Theorem 2.1(i): the symmetries and real coefficients of the *normalized* conjugacy. The convergence theorem does not depend on it.
- The formal proof of the planar theorem follows the text of the paper (Sections 2–5). An earlier, longer proof, which used an adapted coordinate ζ, is in the history of the repository (commit `44a48ca`), both as a text and in Lean.
- The numerics, the reader's notes and the figures in the HTML versions are not part of the proof.
- The papers have not been peer reviewed. Comments and corrections are welcome.

## Contents

| Path | What it is |
|---|---|
| [`paper/treschev-convergence`](paper/) | The planar paper: [PDF](paper/treschev-convergence.pdf), LaTeX source and annotated HTML |
| [`paper/html`](paper/html/) | Builder of the annotated HTML of the planar paper and the sources of its notes. After a change of the LaTeX run `python3 paper/html/convert.py`, then `python3 paper/html/check.py` |
| [`paper/treschev-ndim`](paper/) | The paper on any dimension: [PDF](paper/treschev-ndim.pdf), LaTeX source and annotated HTML |
| [`lean/`](lean/) | The Lean 4 formalization: about 8800 lines for the planar case and 9400 for any dimension (`lean/Treschev/N/`) |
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
printf 'import Treschev\n#print axioms Treschev.treschev\n#print axioms Treschev.billiard\n#print axioms Treschev.treschev_graph\n#print axioms Treschev.N.treschev_conjecture\n' | lake env lean --stdin
```

The main theorem is `Treschev.treschev` in [`lean/Treschev/Final.lean`](lean/Treschev/Final.lean). To trust the result you need to read only its statement and the definitions it uses: `EL` (the functional equation) and `Formal` (a formal solution) in the same file, and the basic operations on double power series `DS`, `ix`, `cf`, `ofCf`, `K`, `mult`, `rot`, `dd`, `comp`, `cosc`, `sinc` (most of them are short names for Mathlib objects: `DS` is `MvPowerSeries (Fin 2) ℂ`, `cf` its `coeff` at the exponent `ix (j,k)`, `K` its `C`, `comp` is `PowerSeries.subst`, and `dd`, `cosc`, `sinc` are the derivative, cosine and sine series; `rot_eq_rescale` shows that `rot` is `MvPowerSeries.rescale` for λ ≠ 0).

Two more theorems are stated in [`lean/Treschev/Table/`](lean/Treschev/Table/):

- `Treschev.billiard` in `Main.lean`: the convex table whose billiard map is analytically conjugate to a rotation near a two-periodic orbit (Theorem 1.3 of the paper). The Lean statement also says that the boundary does not lie on an ellipse near the bounce points. Besides Mathlib it uses one definition, `Bounce` in `Chord.lean` (the reflection law).
- `Treschev.treschev_graph` in `GraphMain.lean`: the theorem for the boundary given as a graph, with Treschev's multiplier λ_* = −λ. Besides `Formal` and the definitions above it uses `GraphSol`, `chordSq`, `force` in `GraphEq.lean` and `IsGraph`, `px`, `py` in `Graph.lean`.

The theorem in any dimension is `Treschev.N.treschev_conjecture` in [`lean/Treschev/N/Final.lean`](lean/Treschev/N/Final.lean). Its statement, `TreschevConjecture`, is in [`lean/Treschev/N/Conjecture.lean`](lean/Treschev/N/Conjecture.lean), which imports only Mathlib, so it can be read separately from the proof. The table for this part is in Section 9 of the second paper.

### From the planar paper to the code

| Paper | Lean | File in `lean/Treschev/` |
|---|---|---|
| Identity (2.5) | `average_E` | `StepE.lean` |
| Lemma 3.1 (tori) | `X_close`, `E_close`, `X_one`, `X_half` | `Tori.lean` |
| Lemma 3.2 (powers of m, Taylor formula) | `pow_nm`, `taylor_nm` | `Powers.lean` |
| Lemma 3.3 (averaging operator) | `average_inv`, `average_bound`, `average_order` | `Average.lean` |
| Definition 4.1, Lemma 4.3 (closeness) | `St`, `conseq`, `St.om_near` | `Close.lean` |
| Section 4.3 (correction of the table) | `q_step` | `StepQ.lean` |
| Lemma 4.4, choice of the gauge (4.12) | `u_algebra`, `gauge_fix` | `StepU.lean` |
| Proposition 4.2 (the Newton step) | `newton_step` | `Step.lean` |
| Section 5.1: first approximation | `start_St`, `start_ord`, `start_E` | `Start.lean` |
| Section 5.1: iteration | `all_steps` | `Iterate.lean` |
| Section 5.1: limit | `limit_solution` | `Limit.lean` |
| Lemma 5.1 (leading terms) | `lead_theta` | `Leading.lean` |
| Lemma 5.2, Proposition 5.3 (normal form, uniqueness) | `normal_form`, `unique_nf` | `Unique.lean` |
| Theorem 1.2 (main theorem) | `treschev` | `Final.lean` |
| Equation (1.2) from the reflection law | `Supp.trajectory_iff` | `Table/Chord.lean` |
| Section 1.3, coordinates | `graph_converges` | `Table/Graph.lean` |
| Section 1.3, reduction | `to_graph`, `of_graph` | `Table/GraphEq.lean` |
| Theorem 1.2 in Treschev's coordinates | `treschev_graph` | `Table/GraphMain.lean` |
| Lemma 5.4 (coefficients f₂, f₄) | `f_coeff` | `Table/Coeff.lean` |
| Theorem 1.3 (billiard tables) | `billiard` | `Table/Main.lean` |

## Numerical checks

The scripts need Python 3 with `numpy` and `python-flint`. Run them from the `numerics` directory:

```sh
cd numerics
pip install numpy python-flint
python final_check.py            # the equation from the Lean theorem on the computed series
python treschev_table.py         # planar coefficients against the numbers published in arXiv:1612.00187
python series.py 40 gold 0 1500  # order, angle (gold | sqrt2 | e), third Taylor coefficient, precision in bits
```

`ndim_solve.py`, `ndim_newton.py` and `ndim_averaging.py` are experiments for n = 2. `python ndim_solve.py 15` reproduces Treschev's published table of coefficients. `lemma.py`, `adapted_eps.py`, `start_check.py` and `stability_check.py` test estimates of the earlier proof with the coordinate ζ.

## License

The code in `lean/` and `numerics/` is released under the [Apache License 2.0](LICENSE). The text of the papers in `paper/` is © Dmitrii Pukhov.

## Use of AI

The proof, the formalization and the text were prepared with substantial use of an AI system (Claude, Anthropic).
