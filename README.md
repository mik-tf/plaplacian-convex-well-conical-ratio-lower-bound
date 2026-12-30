# Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25774928.svg)](https://doi.org/10.5281/zenodo.25774928)

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774928](https://doi.org/10.5281/zenodo.25774928). Preprint. CC BY 4.0.*

Universal sharp lower bound on the fundamental eigenvalue ratio $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V)$ for all $p \in (1, \infty)$ and all even, non-constant, confining convex potentials $V : \mathbb{R} \to [0, \infty)$ with $V(0) = 0$, together with equality rigidity $V(x) = c|x|$ ($c > 0$) and the exact large-$p$ asymptotic law $\lim_{p\to\infty} C_{\mathrm{Airy}}(p)/p = 1$.

## Main results

- **Universal Conical Lower Bound (Theorem 1):** For every $p \in (1, \infty)$ and every even, non-constant, confining convex potential $V : \mathbb{R} \to [0, \infty)$ with $V(0) = 0$,
  $$\frac{\lambda_2^{(p)}(V)}{\lambda_1^{(p)}(V)} \ge C_{\mathrm{Airy}}(p) := \frac{\lambda_2^{(p)}(|x|)}{\lambda_1^{(p)}(|x|)},$$
  with equality if and only if $V(x) = c|x|$ for some $c > 0$ (recovering $|a_1|/|a_1'| = 2.2949779548\ldots$ at $p = 2$).
- **Exact Large-$p$ Asymptotics (Theorem 2):** $\lim_{p\to\infty} p\,\lambda_1^{(p)}(|x|) = 1$, $\lim_{p\to\infty} \lambda_2^{(p)}(|x|) = 1$, and $\lim_{p\to\infty} C_{\mathrm{Airy}}(p)/p = 1$.
- **Certified Constants and Benchmarks (Theorem 3):** $C_{\mathrm{Airy}}(p)$ is interval-certified across $p \in \{3/2, 2, 3, 4, 6, 8, 12, 16\}$ alongside strict separations for $x^2$, $x^4$, and $(|x|-1)_+$ at $p \in \{3/2, 2, 3, 4\}$.

## Contents

- `plaplacian-convex-well-conical-ratio-lower-bound.pdf` and `paper.md`: the research paper.
- `intro/`: plain-language companion introduction (`intro.md`, `intro.pdf`) and figure (`intro/figures/fig1_plaplacian_overview.pdf`).
- `figures/`: manuscript figures and `figures/make_figures.py`.
- `code/`: zero-libm C99 directed-rounding interval ODE certifier (`code/cert_plaplacian_cone.c`), dual-compiler parity/audit script (`code/replay.sh`), and high-precision `mpmath`/SciPy/SymPy cross-check (`code/mpmath_crosscheck.py`).
- `lean/`: standalone zero-`sorry` Lean 4.36.0 library (`lean/PLaplacianConicalRatio/`, `lean/AxiomsCheck.lean`, 35 audited theorems and 6 `Basic.lean` helpers; conditional algebraic/inequality lemmas and exact rational comparison checks).
- `results/`: verification transcripts (`cert_plaplacian_cone.txt`, `cert_sabotage.txt`, `mpmath_crosscheck.txt`, `cert_gcc15.txt`, `cert_gcc13.txt`, `lean_check.txt`, `boundary_scan.txt`) and `results/SHA256SUMS`.
- `PROVENANCE.md`: timeline, model-family provenance, unformalized-prose inventory, and authorship record.

## Verification

```bash
make check      # C99 zero-libm build, FMA=0/hwsqrt=0/x87=0/libm=0, 3-way parity, 6/6 sabotage
make mpmath     # High-precision mpmath + SciPy + SymPy cross-checks
make figures    # redraws vector PDF figures
make pdf        # builds both PDFs via mdtexpdf
make lean       # runs lake build, AxiomsCheck.lean, and leanchecker
```

## Licenses

The manuscripts and figures are under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean formalization are under the MIT License (`LICENSE`).
