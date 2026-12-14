# Laplacian permanent frustration and extremal clique partitions of weighted graphs

**Tom Maciejewski** · Preprint, 2026 · [Read the paper (PDF)](paper.pdf) · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25205728.svg)](https://doi.org/10.5281/zenodo.25205728)

## Abstract

For an undirected weighted graph $G = (V, W)$ of order $n \ge 2$ with symmetric zero-diagonal matrix $W \in \mathbb{R}_{\ge 0}^{n \times n}$ and positive degrees $D = \operatorname{diag}(d_1, \dots, d_n)$, $\det(D - W) = 0$ whereas $0 < \operatorname{per}(D - W) \le \operatorname{per}(D + W)$, with equality iff $G$ is bipartite. How small can the frustration ratio $\Phi(G) := \operatorname{per}(D - W)/\operatorname{per}(D + W) = \operatorname{per}(I_n - P)/\operatorname{per}(I_n + P)$ ($P = D^{-1}W$) be? Conjecture 1.1 (the Laplacian permanent frustration conjecture) states that $\Phi(G) \ge f(n) \ge (3/4)^{n/3}$, where $f(2) = 1$ and, for $n = 3q + r \ge 3$ ($q \ge 1$, $r \in \{0, 1, 2\}$), $f(3q) = (3/4)^q$, $f(3q + 1) = \frac{5}{7}(3/4)^{q-1}$, and $f(3q + 2) = \frac{185}{276}(3/4)^{q-1}$, attained for $n \ge 3$ uniquely by disjoint equilaterally weighted cliques from $\{K_3, K_4, K_5\}$. We prove five theorems: (1) cycle-cover and Bargmann–Fock Gaussian norm formulas proving $\Phi(G) \in (0, 1]$, the bipartiteness dichotomy, and $\operatorname{per}(I_3 - C_3) = 0$ without reversibility; (2) weighted bounds for $n = 3$ ($\Phi \ge 3/4$) and all weighted unicyclic graphs and pseudoforests of every order ($\Phi \ge 20/21$ for odd cycle length $\ge 5$); (3) the weighted $n = 4$ bound $\Phi \ge 5/7$ (equality iff $c K_4$) via Artin rational-denominator sum-of-squares identities, plus an integer dual functional proving that the $n = 4$ gap octic is not a sum of squares; (4) $\Phi(K_n) = \frac{e^2}{\sqrt{2\pi n}}(1 + O(n^{-1/2}))$ and a connected $12$-vertex bridged-triangle graph with $\Phi = \frac{106445}{206389} < \Phi(K_{12})$; and (5) cospectral separation on $\operatorname{SRG}(16, 6, 2, 2)$ and an orbit-certified census of all $1{,}043$ no-isolate graph classes for $2 \le n \le 7$. All algebraic proofs are formalized in Lean 4.35.0.

## What was done

- Formulation of Conjecture 1.1 (Laplacian permanent frustration conjecture): for every symmetric zero-diagonal nonnegative matrix W of order n >= 2 with positive row sums D = diag(d), per(D - W) / per(D + W) >= f(n) >= (3/4)^(n/3), with equality for n >= 3 iff (V, W) decomposes into disjoint equilaterally weighted cliques from {K_3, K_4, K_5}.
- Gibbs cycle-cover dichotomy and arbitrary-order pseudoforest theorem (Theorems 1-2): proves 0 < Phi(G) <= 1 with Phi(G) = 1 iff G is bipartite, multiplicativity over disjoint unions, irreversible collapse per(I_3 - C_3) = 0, exact weighted n = 3 bound Phi(G) >= 3/4, and weighted unicyclic bounds Phi(G) >= 3/4 (all odd cycles, strict > 3/4 for n >= 4) and Phi(G) >= 20/21 (odd cycle length >= 5), proving Conjecture 1.1 for all weighted pseudoforests of every order.
- Complete weighted n = 4 proof and Hilbert non-SOS obstruction (Theorem 3): proves 7 per(D - W) - 5 per(D + W) = 2 P_4 >= 0 on R_(>=0)^6 (equality under positive vertex degrees iff equilateral c K_4) via S_4 minimum-edge shift and Artin rational-denominator binomial-SOS certificates, and proves via a single-digit S_4-invariant separating functional (Lambda(P_4) = -24 < 0) that P_4(u_1^2, ..., u_6^2) is not a sum of squares in R[u_1, ..., u_6].
- Complete-graph asymptotics, connected n = 12 crossing, cospectral SRG(16,6,2,2) separation, and orbit-certified n <= 7 census (Theorems 4-5): proves Phi(K_n) = (e^2 / sqrt(2 pi n))(1 - 16 / (3 sqrt(2 pi n)) + O(n^(-1))), exhibits a connected 12-vertex 4-triangle chain with Phi = 106445/206389 < Phi(K_12), separates cospectral equal-triangle-count Rook_(4x4) and Shrikhande graphs, and verifies all 1,043 no-isolate isomorphism classes for 2 <= n <= 7 (1,915,547 labeled graphs, certified by sum n!/|Aut(G)| = 2^C(n,2)).
- Zero-dependency Lean 4.35.0 formalization (`anc/lean/`, package `LaplacianFrustration`, 24 audited declarations, core `Init` only, zero custom axioms) mapped in a four-column evidence ledger, paired with a standalone stdlib Python 3 verifier (`anc/verify_laplacian_frustration.py`, ~1.1 s).

## Contents

| File | What it is |
|---|---|
| [`paper.pdf`](paper.pdf) | The paper (14 pages) |
| [`paper.tex`](paper.tex) | Its LaTeX source |
| [`figures/`](figures/) | Vector PDF figure included by `paper.tex` (`fig1_frustration_spectrum.pdf`). |
| [`anc/lean/`](anc/lean/) | Zero-dependency Lean 4.35.0 formalization (`LaplacianFrustration`, 24 audited declarations) and `#print axioms` audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`). |
| [`anc/MANIFEST.sha256.txt`](anc/MANIFEST.sha256.txt) | SHA-256 integrity digests of the committed computational certificate and Lean source/axiom-audit artifacts. |
| [`anc/verify_laplacian_frustration.py`](anc/verify_laplacian_frustration.py) | Standalone Python 3 verifier (standard library only; read-only check mode by default, `--write` to regenerate; ~1.1 seconds) checking K_2..K_12 exact permanents, the orbit-certified 2 <= n <= 7 graph census, symbolic Z-polynomial Artin SOS and Hilbert dual identities, n = 12 connected crossing, and SRG(16,6,2,2) separation. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | What the scripts printed when this version was built |

## Checking the computations

```bash
python3 anc/verify_laplacian_frustration.py
```

## Citing this paper

```bibtex
@misc{maciejewski2026frustration,
  author = {Maciejewski, Tom},
  title  = {Laplacian permanent frustration and extremal clique partitions of weighted graphs},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.25205728},
}
```

## Status

This is a preprint and has not been peer reviewed. If you find an error, please open an issue.

## License

The paper is licensed under [CC BY 4.0](LICENSE). The code in `anc/` and `figures/` is under the [MIT License](LICENSE-CODE).
