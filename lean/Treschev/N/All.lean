import Treschev.N.MainN
import Treschev.N.Final
/-! The n-dimensional case. The main theorem is `Treschev.N.treschev_n` in `MainN.lean`: existence, uniqueness, reality and
convergence of F, and existence of a convergent symmetric φ, under the Diophantine condition on λ. The structure: Lemma 1 (`LemmaOne`),
Lemma 2 (`LemmaTwo`), the full step (`Full`), polynomial approximate solutions (`Formal`), condition (H) at the start (`StartG`),
all steps and the limit (`IterN`), uniqueness and reality (`Unique`). Treschev's conjecture in his own setting (graph of f, impact points) is `Treschev.N.treschev_conjecture` in `Final.lean`; the statement is in
`Conjecture.lean`. The passage to it: inverse maps and the Legendre transform (`Legendre`), the normalized gauge (`Normal`), the change of
variables (`Bridge`, `BridgeEq`). The geometric corollary (Theorem 1.3 of `paper/treschev-ndim.tex`) is not here. -/
