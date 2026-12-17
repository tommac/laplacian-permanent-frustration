# Laplacian permanent frustration and extremal clique partitions of weighted graphs

**Tom Maciejewski** · 2026 · **Published in certXiv:** [certxiv:2612.00104](https://certxiv.org/abs/certxiv:2612.00104) · Companion Open Challenge: [certxiv:2612.00106](https://certxiv.org/abs/certxiv:2612.00106) · [Read the paper (PDF)](paper.pdf) · Secondary `v1.0.0` archive: [doi:10.5281/zenodo.25205728](https://doi.org/10.5281/zenodo.25205728)

## Abstract

For an undirected weighted graph $G = (V, W)$ of order $n \ge 2$ with symmetric zero-diagonal $W \in \mathbb{R}_{\ge 0}^{n \times n}$ and positive degrees $D = \operatorname{diag}(d_1, \dots, d_n)$, $\det(D - W) = 0$ whereas $0 < \operatorname{per}(D - W) \le \operatorname{per}(D + W)$, with equality iff $G$ is bipartite. Conjecture 1.1 (the Laplacian permanent frustration conjecture) states that $\Phi(G) := \operatorname{per}(D - W)/\operatorname{per}(D + W) = \operatorname{per}(I_n - P)/\operatorname{per}(I_n + P)$ ($P = D^{-1}W$) obeys $\Phi(G) \ge f(n) \ge (3/4)^{n/3}$, where $f(2) = 1$ and, for $n = 3q + r \ge 3$ ($q \ge 1$, $r \in \{0, 1, 2\}$), $f(3q) = (3/4)^q$, $f(3q + 1) = \frac{5}{7}(3/4)^{q-1}$, and $f(3q + 2) = \frac{185}{276}(3/4)^{q-1}$, attained for $n \ge 3$ uniquely by disjoint equilateral cliques from $\{K_3, K_4, K_5\}$. We prove: (1) cycle-cover and Bargmann–Fock Gaussian norm identities giving substochastic positivity, the bipartiteness dichotomy, cut-vertex splitting, and $\operatorname{per}(I_3 - C_3) = 0$ without reversibility; (2) $\Phi(G) \ge (3/4)^{\nu_{\mathrm{odd}}(G)} \ge (3/4)^{\lfloor n/3 \rfloor} \ge f(n)$ on all weighted cacti ($(20/21)^{\nu_{\mathrm{odd}}(G)}$ if triangle-free) and $\Phi \equiv 3/4$ on blade-weighted windmills; (3) $\Phi \ge 5/7$ for weighted $n = 4$ (equality iff $c K_4$) via Artin SOS multipliers; (4) support-restricted dual functionals proving (after diagonal zero-elimination) that the $n = 4$ octic, $n = 5$ decic, and all gap forms $H_n$ ($n \ge 4$, $3 \nmid n$) are not sums of squares; (5) $\Phi(K_n) = \frac{e^2}{\sqrt{2\pi n}}(1 - \frac{16}{3\sqrt{2\pi n}} + O(n^{-1}))$, the exact connected crossing at $n = 8$ ($\Phi_{\mathrm{conn}}(8) = \frac{3109}{5485}$ on $K_4 \text{---} K_4$), and $\beta_{\mathrm{conn}} \le (77/103)^{1/4}$; and (6) $\operatorname{SRG}(16, 6, 2, 2)$ separation and an orbit-certified $n \le 8$ census ($12{,}345$ classes), with integer and rational identities kernel-checked in Lean 4.35.0 and finite censuses verified in exact Python arithmetic.

## Summary of results (`v1.1.0`)

- **Conjecture 1.1 & `#P`-hardness:** Formulates the Laplacian permanent frustration conjecture across all admissible weighted graphs of order $n \ge 2$, proves all-order uniqueness of $\{K_3, K_4, K_5\}$ clique partitions minimizing $\Phi$, and reduces `#P`-complete $\{0,1\}$-permanents in polynomial time to $\operatorname{per}(L(G))$ and $\operatorname{per}(Q(G))$ on simple bipartite graphs via leaf-padding Lagrange interpolation.
- **Gibbs cycle-cover dichotomy, weighted cacti, and windmills (Theorems 1–2, Proposition 3):** Proves $0 < \Phi(G) \le 1$ with $\Phi(G) = 1$ iff $G$ is bipartite, cut-vertex splitting, $\operatorname{per}(I_3 - C_3) = 0$ without reversibility, $\Phi(G) \ge (3/4)^{\nu_{\mathrm{odd}}(G)} \ge (3/4)^{\lfloor n/3 \rfloor} \ge f(n)$ for all weighted cactus graphs of every order ($(20/21)^{\nu_{\mathrm{odd}}(G)}$ when triangle-free), and exact invariance $\Phi \equiv 3/4$ on blade-weighted friendship windmills $Wd(3, m; c_1, \dots, c_m)$.
- **Weighted $n = 4$ Artin SOS proof & Hilbert non-SOS obstruction for all $3 \nmid n$ (Theorems 4–5):** Proves $7\operatorname{per}(D - W) - 5\operatorname{per}(D + W) = 2 P_4 \ge 0$ on $\mathbb{R}_{\ge 0}^6$ (equality under positive degrees iff $c K_4$) via Artin rational-denominator SOS multipliers, and proves via diagonal zero-elimination, support-restricted $S_4$/$S_5$-invariant dual functionals ($\Lambda_4(H_4) = -24$, $\Lambda_5(H_5) = -2180$), and $v^{2d}$-padding specialization that $H_4$, $H_5$, and every homogeneous gap form $H_n$ ($n \ge 4$, $3 \nmid n$) are not sums of squares.
- **Clique asymptotics, $n = 8$ connected simple-graph crossing, $\operatorname{SRG}(16,6,2,2)$ separation, and $2 \le n \le 8$ exact census (Theorems 6–7):** Proves $\Phi(K_n) = \frac{e^2}{\sqrt{2\pi n}}(1 - \frac{16}{3\sqrt{2\pi n}} + O(n^{-1}))$, identifies the exact connected simple-graph phase transition at $n = 8$ ($\Phi_{\mathrm{conn}}(8) = \frac{3109}{5485}$ on $K_4 \text{---} K_4 < \frac{16199}{28293}$ on $K_3 \text{---} K_5 < \frac{9061}{15381} = \Phi(K_8)$) and proves $K_n$ fails to minimize $\Phi$ among connected simple graphs for every $n \ge 8$ with $\beta_{\mathrm{conn}} \le (77/103)^{1/4}$ via $K_4$-hub stars $T_q^{(4), r}$, separates cospectral equal-triangle-count $\mathrm{Rook}_{4\times 4}$ and $\mathrm{Shrikhande}$ graphs, and verifies all $12{,}345$ no-isolate simple-graph isomorphism classes for $2 \le n \le 8$ ($254{,}438{,}028$ of $270{,}566{,}474$ labeled simple graphs, certified by $\sum n!/|\operatorname{Aut}(G)| = 2^{\binom{n}{2}}$).
- **Verification scope:** `anc/lean/` (`LaplacianFrustration`, Lean 4.35.0 core `Init` only, zero custom axioms) kernel-checks `30` declarations over `Int`, `Nat`, and `Rat` (`LaplacianPermanentFrustrationConjecture` over `Rat`); extension to $\mathbb{R}$ by homogeneity/continuity, analytic Gaussian/asymptotic steps, and finite simple-graph censuses ($2 \le n \le 8$) are proved in `paper.pdf` and verified in exact Python 3 integer arithmetic (`anc/verify_laplacian_frustration.py`, ~11 s).

## Contents

| File | Description |
|---|---|
| [`paper.pdf`](paper.pdf) / [`paper.tex`](paper.tex) | Main research paper (17 pages) and LaTeX source (`certxiv:2612.00104`). |
| [`conjecture.pdf`](conjecture.pdf) / [`conjecture.tex`](conjecture.tex) | Companion Open Challenge brief (7 pages) and LaTeX source (`certxiv:2612.00106`). |
| [`figures/`](figures/) | Vector PDF figure included by `paper.tex` (`fig1_frustration_spectrum.pdf`). |
| [`anc/lean/`](anc/lean/) | Zero-dependency Lean 4.35.0 formalization (`LaplacianFrustration`, 30 audited declarations over `Int`/`Nat`/`Rat`) and `#print axioms` audit (`AxiomAudit.lean`, `AxiomAudit-output.txt`). |
| [`anc/verify_laplacian_frustration.py`](anc/verify_laplacian_frustration.py) | Standalone Python 3 verifier (stdlib only; read-only check mode by default, `--write` to regenerate; ~11 s) checking $K_2..K_{12}$ permanents, the orbit-certified $2 \le n \le 8$ census, symbolic $\mathbb{Z}$-polynomial SOS / Artin / Hilbert-dual identities, $n = 8, 12$ connected crossings, and $\operatorname{SRG}(16,6,2,2)$ separation. |
| [`anc/certificate_frustration.json`](anc/certificate_frustration.json) | Committed exact rational certificate for $2 \le n \le 8$ census, clique ratios, connected families, and $\operatorname{SRG}(16,6,2,2)$. |
| [`anc/MANIFEST.sha256.txt`](anc/MANIFEST.sha256.txt) | SHA-256 digests of `certificate_frustration.json` and Lean source/audit files. |
| [`anc/verification-output.txt`](anc/verification-output.txt) | Console output from `python3 anc/verify_laplacian_frustration.py`. |

## Reproducing the checks

```bash
lake build
lake env lean anc/lean/AxiomAudit.lean
python3 anc/verify_laplacian_frustration.py
```

## Citing this paper

```bibtex
@article{maciejewski2026frustration,
  author  = {Maciejewski, Tom},
  title   = {Laplacian permanent frustration and extremal clique partitions of weighted graphs},
  journal = {certXiv: Journal of Certified and Reproducible Science},
  volume  = {1},
  number  = {12},
  pages   = {certxiv:2612.00104},
  year    = {2026},
  url     = {https://certxiv.org/abs/certxiv:2612.00104},
  note    = {Secondary v1.0.0 code/data archive: https://doi.org/10.5281/zenodo.25205728}
}
```

## License

The manuscripts are licensed under [CC BY 4.0](LICENSE). The code in `anc/` and `figures/` is under the [MIT License](LICENSE-CODE).
