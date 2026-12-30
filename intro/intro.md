---
title: "Conical Wells for Nonlinear Vibrations: Why the Sharp Cone Minimizes the Fundamental Energy Ratio of One-Dimensional p-Laplacian Convex Potentials"
author: "Michaël Perreault"
description: "A plain-English introduction to sharp conical lower bounds and large-p asymptotics for the fundamental eigenvalue ratio of one-dimensional nonlinear p-Laplacian confining convex potentials."
date: "2026-12-30"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "p-Laplacian conical ratio bounds"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** In quantum mechanics, the linear Schrödinger equation ($p = 2$) describes the standing modes of a particle trapped in a confining potential bowl $V(x)$. When the kinetic energy exponent $2$ is replaced by any nonlinear power $p \in (1, \infty)$, the resulting $p$-Laplacian operator governs nonlinear vibrating strings, shear-thinning or shear-thickening media, and variational energy ratios. This companion note introduces a universal sharp lower bound for the first two eigenvalues of the one-dimensional $p$-Laplacian with an even confining convex potential $V(x) \ge 0$ satisfying $V(0) = 0$. Across every exponent $p > 1$, the dimensionless ratio $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V)$ can never drop below the value $C_{\mathrm{Airy}}(p)$ achieved by the sharp V-shaped linear cone $V(x) = c|x|$, with equality only for pure cones. As $p$ becomes large, for the unit cone $V(x) = |x|$, the ground energy shrinks as $1/p$ while the first excited energy approaches $1$, causing the sharp floor $C_{\mathrm{Airy}}(p)$ to grow asymptotically like $p$.

**Keywords.** $p$-Laplacian, convex potential, eigenvalue ratio, Riccati equation, Pohozaev virial identity, large-$p$ asymptotics.

**MSC 2020.** 35P30 (primary); 35J92, 34L15, 35P15 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774928](https://doi.org/10.5281/zenodo.25774928). Preprint. CC BY 4.0.*

# Nonlinear bowls and the sharp cone {#sec.bowl}

For a particle or nonlinear medium trapped inside a symmetric bowl-shaped potential $V(x)$ on the real line $\mathbb{R}$, the standing modes are governed by the one-dimensional $p$-Laplacian eigenvalue equation
$$-\bigl(|u'|^{p-2} u'\bigr)' + V(x) |u|^{p-2} u = \lambda |u|^{p-2} u, \qquad p \in (1, \infty).$$
When $p = 2$, this reduces to the familiar linear Schrödinger operator $-u'' + V(x)u = \lambda u$. For general $p > 1$, the lowest variational eigenvalue $\lambda_1^{(p)}(V)$ corresponds to a positive even ground mode with flat slope at the origin ($u'(0) = 0$), while the second eigenvalue $\lambda_2^{(p)}(V)$ corresponds to an odd first excited mode vanishing at the origin ($v(0) = 0$). Rescaling the linear cone $V(x) = |x|$ by any positive amplitude $c > 0$ multiplies all eigenvalues uniformly by $c^{p/(p+1)}$, so the ratio $\lambda_2^{(p)}(c|x|)/\lambda_1^{(p)}(c|x|) =: C_{\mathrm{Airy}}(p)$ depends only on the exponent $p$.

![Comparison of symmetric convex wells and the universal $p$-Laplacian conical floor. Panel (a) shows four symmetric one-dimensional convex potentials on the interval $-2.1 \le x \le 2.1$: the sharp cone $|x|$, harmonic $x^2$, quartic $x^4$, and flat-bottom $(|x|-1)_+$, together with their $p = 3$ eigenvalue ratios. Panel (b) plots the sharp conical lower bound $C_{\mathrm{Airy}}(p)$ across $1.5 \le p \le 16$ alongside the illustrative forbidden zone below $C_{\mathrm{Airy}}(p)$ and the leading comparison $y = p$.](figures/fig1_plaplacian_overview.pdf){#fig.intro}

Figure \ref{fig.intro} compares four representative symmetric convex wells and displays the universal conical lower bound $C_{\mathrm{Airy}}(p)$ across $p \in [1.5, 16]$.

<!-- audio-description
Two-panel vector plot. Panel (a) plots four symmetric convex potentials on [-2.1, 2.1]: the V-shaped cone |x| (blue solid, p=3 ratio 3.1888), harmonic x^2 (green dashed, p=3 ratio 4.9612), quartic x^4 (orange dotted, p=3 ratio 6.7789), and flat-bottom (|x|-1)_+ (purple dash-dot, p=3 ratio 6.4621). Panel (b) plots the sharp conical floor C_Airy(p) from p=1.5 (1.8650) and p=2 (2.2950) up to p=16 (15.8610), with the illustrative forbidden region below the piecewise-linear curve shaded peach and the dotted gray leading comparison y = p shown nearby.
-->

# Why the cone sets the floor for every $p > 1$ {#sec.homotopy}

At $p = 2$, the linear cone solves explicitly in terms of the classical Airy function $\mathrm{Ai}$, yielding $C_{\mathrm{Airy}}(2) = |a_1|/|a_1'| = 2.2949779548\ldots$ For general $p \ne 2$, no standard closed-form special function solution is known and linear tools such as Wronskians and analytic perturbation theory break down. Instead, the proof connects any symmetric confining convex well $V(x)$ to the linear cone through the one-parameter homotopy $U_t(x) = V(x) + t|x|$ ($t \ge 0$) in three clean steps:
- **Nonlinear Riccati monotonicity:** The logarithmic flux ratios $g_1 = |u_t'/u_t|^{p-2}(u_t'/u_t)$ and $g_2 = |v_t'/v_t|^{p-2}(v_t'/v_t)$ obey a first-order Riccati ODE whose tail blowup structure forces $g_2 > g_1$ everywhere on $(0, \infty)$, so $v_t/u_t$ increases strictly for arbitrarily fast convex growth.
- **$p$-Pohozaev virial identity:** Integrating against $x u_t'$ shows that the energy-normalized density difference $F_t = v_t^p/b_t - u_t^p/a_t$ crosses zero once from negative to positive at a unique point $s_t > 0$, even when $V$ has nonsmooth corners or a flat zero plateau like $(|x|-1)_+$.
- **Uniform-convexity envelope descent:** Using Clarkson uniform convexity of weighted $L^p$ spaces, the logarithmic derivative $\frac{d}{dt}\ln(b_t/a_t) = \int_0^\infty x F_t \, dx$ exists and is strictly negative for all $t > 0$ unless $V(x) = c|x|$. Rescaling $x = t^{-1/(p+1)} y$ as $t \to \infty$ drives the ratio directly down to $C_{\mathrm{Airy}}(p)$.

Together, these three steps reduce every symmetric confining convex potential to the sharp linear cone.

# Why $C_{\mathrm{Airy}}(p)$ grows linearly like $p$ {#sec.largep}

As $p \to \infty$, for the unit cone $V(x) = |x|$ under the half-line normalization $\int_0^\infty u^p\,dx = 1$, the ground mode concentrates its $L^p$ mass close to the origin so that its mean potential energy $\int_0^\infty x u^p \, dx = \frac{p}{p+1}\lambda_1^{(p)}(|x|)$ behaves like $1/p$ and its kinetic energy $\frac{1}{p+1}\lambda_1^{(p)}(|x|)$ behaves like $1/p^2$. Meanwhile, the odd excited state (normalized on $(0, \infty)$ by $\int_0^\infty v^p\,dx = 1$) must vanish at $x = 0$, which forces its eigenvalue $\lambda_2^{(p)}(|x|)$ toward $1$ (for fixed slope $c > 0$, the two leading energies scale as $c/p$ and $c$). Explicit ramp and tent test functions together with Hölder and trace bounds prove $\lim_{p\to\infty} p\,\lambda_1^{(p)}(|x|) = 1$ and $\lim_{p\to\infty} \lambda_2^{(p)}(|x|) = 1$, so the sharp ratio $C_{\mathrm{Airy}}(p)$ grows asymptotically as $p$.

# Verification and scope {#sec.scope}

Selected conditional algebraic and inequality steps of the Riccati crossing and blowup comparison, single-crossing virial sign theorem, $p$-Pohozaev rearrangement, algebraic linear-cone rigidity from the integrated virial identity, and large-$p$ elementary bounds are formalized without `sorry` in the standalone Lean 4.36.0 library `lean/PLaplacianConicalRatio/` (`lake env leanchecker` exit `0`), together with exact `Nat` rational comparison checks on the scaled ratios imported from the C99 receipt (Lean does not integrate the ODE or compute spectral values internally). Concrete conical enclosures across $p \in \{3/2, 2, 3, 4, 6, 8, 12, 16\}$ and strict separations for $x^2$, $x^4$, and $(|x|-1)_+$ ($p \in \{3/2, 2, 3, 4\}$) are certified authoritatively by the zero-libm directed-rounding C99 interval solver `code/cert_plaplacian_cone.c` with byte-identical dual-compiler parity and 6 negative sabotage targets tested against the positive control run, and cross-checked independently in `code/mpmath_crosscheck.py`. The theorem applies specifically to even one-dimensional confining convex potentials with $V(0) = 0$; higher spectral gaps, asymmetric 1D convex wells, and higher-dimensional radial $p$-Laplacian operators lie outside the scope of the present bounds.

# Acknowledgements {#sec.ack}

We are grateful to Allegretto and Huang [AH98], Ashbaugh and Benguria [AB89; AB93], Fleckinger, Harrell, and de Thélin [FHT04], Horváth and Kiss [HK05], Lindqvist [Lin90], and Chen and Hauer [CH26], whose nonlinear Picone, spectral-ratio, and convexity gap results laid the foundations for this work.

# Use of AI {#sec.ai}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read}

For full analytical proofs, C99 interval certificates, and Lean 4 formalization details, see the companion research article *Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells* (`paper.md` / `plaplacian-convex-well-conical-ratio-lower-bound.pdf`).

# References {#sec.references}

- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989), no. 2, 419-424, doi:10.2307/2046959.
- **[AB93]** M. S. Ashbaugh, R. D. Benguria, *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations **103** (1993), no. 1, 205-219, doi:10.1006/jdeq.1993.1047.
- **[AH98]** W. Allegretto, Y. X. Huang, *A Picone's identity for the p-Laplacian and applications*, Nonlinear Anal. **32** (1998), no. 7, 819-830, doi:10.1016/S0362-546X(97)00530-0.
- **[CH26]** R. Chen, D. Hauer, *Fundamental gaps for the Dirichlet p-Laplacian on convex domains*, preprint (2026), arXiv:2608.13443.
- **[FHT04]** J. Fleckinger, E. M. Harrell, F. de Thélin, *On the fundamental eigenvalue ratio of the p-Laplacian*, preprint (2004), arXiv:math/0411013.
- **[HK05]** M. Horváth, M. Kiss, *A bound for ratios of eigenvalues of Schrödinger operators on the real line*, Discrete Contin. Dyn. Syst. Suppl. (2005), 403-409.
- **[Lin90]** P. Lindqvist, *On the equation $\mathrm{div}(|\nabla u|^{p-2}\nabla u)+\lambda|u|^{p-2}u=0$*, Proc. Amer. Math. Soc. **109** (1990), no. 1, 157-164, doi:10.2307/2048375.
