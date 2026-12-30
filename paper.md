---
title: "Sharp Conical Lower Bounds and Large-p Asymptotics for the Fundamental Eigenvalue Ratio of One-Dimensional p-Laplacian Confining Convex Wells"
author: "Michaël Perreault"
description: "Universal sharp lower bound lambda_2^(p)(V)/lambda_1^(p)(V) >= C_Airy(p) := lambda_2^(p)(|x|)/lambda_1^(p)(|x|) for all p in (1, infinity) and all even confining convex potentials V >= 0 with V(0) = 0 on R, with equality iff V(x) = c|x|, together with the exact large-p asymptotic law lim_{p->infinity} C_Airy(p)/p = 1."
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
    \usepackage{needspace}
    \numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We establish the sharp universal lower bound on the fundamental eigenvalue ratio $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V)$ for the one-dimensional nonlinear $p$-Laplacian Schrödinger operator $-\bigl(|u'|^{p-2} u'\bigr)' + V(x)|u|^{p-2} u$ across the full exponent range $p \in (1, \infty)$. For every even, non-constant, confining convex potential $V : \mathbb{R} \to [0, \infty)$ that is finite everywhere with $V(0) = 0$, we prove that $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V) \ge C_{\mathrm{Airy}}(p) := \lambda_2^{(p)}(|x|)/\lambda_1^{(p)}(|x|)$, with equality if and only if $V(x) = c|x|$ for some $c > 0$. At $p = 2$, this recovers the linear Airy zero ratio $|a_1|/|a_1'| = 2.2949779548\ldots$ Our proof combines symmetric even/odd variational splitting, a nonlinear Riccati blowup monotonicity argument valid for arbitrarily fast convex growth, a $p$-Pohozaev virial identity along the linear homotopy $U_t(x) = V(x) + t|x|$ ($t \ge 0$), uniform-convexity envelope differentiability of the variational eigenvalues, and rescaled convergence as $t \to \infty$. Furthermore, we prove the exact large-$p$ asymptotic law $\lim_{p\to\infty} p \, \lambda_1^{(p)}(|x|) = 1$, $\lim_{p\to\infty} \lambda_2^{(p)}(|x|) = 1$, and hence $\lim_{p\to\infty} C_{\mathrm{Airy}}(p)/p = 1$, via two elementary variational and Hölder/trace estimates. We certify $C_{\mathrm{Airy}}(p)$ across $p \in \{3/2, 2, 3, 4, 6, 8, 12, 16\}$ and verify strict separations on harmonic ($x^2$), quartic ($x^4$), and nonsmooth flat-bottom ($(|x|-1)_+$) convex wells using an authoritative zero-libm directed-rounding C99 interval solver with dual-compiler parity, independent high-precision numerical cross-checks, and a standalone sorry-free Lean 4.36.0 formalization of the conditional algebraic and inequality steps and exact rational comparisons.

**Keywords.** $p$-Laplacian, convex potential, eigenvalue ratio, Riccati equation, Pohozaev virial identity, large-$p$ asymptotics, Lean 4.

**MSC 2020.** 35P30 (primary); 35J92, 34L15, 35P15 (secondary).

*Version 1.0.1, 2026-12-30. DOI: [10.5281/zenodo.25774928](https://doi.org/10.5281/zenodo.25774928). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

Comparing the first two eigenvalues of one-dimensional Schrödinger and $p$-Laplacian operators under convexity or single-well hypotheses is a central theme in spectral geometry and nonlinear analysis. In the linear case $p = 2$, classical comparison theorems of Ashbaugh and Benguria established lower bounds on the symmetric single-well gap [AB89] and sharp upper bounds on the eigenvalue ratio $\lambda_2/\lambda_1$ for regular Dirichlet Sturm-Liouville problems [AB93], while Horváth and Kiss obtained sharp upper-ratio bounds for confining single wells on the real line [HK05] and on Dirichlet intervals [HK06]. A parallel line of work initiated by Brascamp and Lieb [BL76] and Lavine [Lav94], culminating in Andrews and Clutterbuck's proof of the fundamental gap conjecture [AC11], controls the additive spectral gap $\lambda_2 - \lambda_1$ on bounded convex domains or under fixed convexity modulus. For the nonlinear $p$-Laplacian ($1 < p < \infty$), Lindqvist [Lin90] and Allegretto and Huang [AH98] developed foundational Picone identities and simplicity theory, Fleckinger, Harrell, and de Thélin [FHT04] investigated fundamental eigenvalue ratios of the $p$-Laplacian on bounded domains, Cheng, Lian, and Wang [CLW11] derived intersection and first-variation formulas for bounded-interval eigenvalue ratios over density weights, Andrews, Clutterbuck, and Hauer [ACH20] developed logarithmic-flux Riccati comparisons and normalized-power crossing arguments for Robin $p$-Laplacian gaps on finite intervals, and Chen and Hauer [CH26] study additive fundamental gaps for the Dirichlet $p$-Laplacian on bounded convex domains.

On the entire real line $\mathbb{R}$, neither additive fundamental gap bounds nor upper bounds on $\lambda_2/\lambda_1$ answer the scale-invariant lower-ratio question for confining convex wells: given $p \in (1, \infty)$ and an even, confining convex potential $V : \mathbb{R} \to [0, \infty)$ normalized at its minimum $V(0) = 0$, how small can the nonlinear fundamental eigenvalue ratio $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V)$ be? Because replacing $V(x)$ by $cV(x)$ for $c > 0$ on the linear cone $V(x) = |x|$ rescales every variational eigenvalue uniformly by $c^{p/(p+1)}$ (via the dilation $x \mapsto c^{-1/(p+1)} x$), the ratio $\lambda_2^{(p)}(c|x|)/\lambda_1^{(p)}(c|x|)$ is completely invariant under positive amplitude scaling of the cone. Flat potentials $V \equiv 0$ are excluded by confinement, while steeper polynomial wells such as $V(x) = x^2$ or $V(x) = x^4$ or flat-bottom troughs $V(x) = (|x|-1)_+$ exhibit strictly larger ratios.

In this paper, we prove that for every fixed exponent $p \in (1, \infty)$, the sharp linear cone $V(x) = c|x|$ ($c > 0$) uniquely minimizes $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V)$ across all even, non-constant, confining convex potentials on $\mathbb{R}$ satisfying $V(0) = 0$, and we determine the exact linear asymptotic growth $C_{\mathrm{Airy}}(p) \sim p$ as $p \to \infty$. Two structural difficulties distinguish the nonlinear $p$-Laplacian on $\mathbb{R}$ from the linear case $p = 2$, from bounded-interval Robin gaps [ACH20], and from bounded-interval Dirichlet ratio variations [CLW11]:
1. Linear Wronskian identities and Kato type-(B) analytic perturbation theory are unavailable when $p \ne 2$, and on $\mathbb{R}$ there is no finite Robin boundary fixing the initial flux ordering. We replace the finite boundary comparison of [ACH20] with a nonlinear Riccati blowup argument for $g = |u'/u|^{p-2}(u'/u)$ from the exterior tail that works unconditionally for arbitrarily fast convex growth, and we replace Kato analyticity with an envelope theorem backed by Clarkson uniform convexity of weighted $L^p$ Sobolev spaces.
2. Nonsmooth convex corners (such as $V(x) = (|x|-1)_+$, which vanishes on $[-1, 1]$) and lower regularity of $u'$ for $p \ne 2$ require careful handling in the $p$-Pohozaev virial identity; unlike bounded-interval potential variations, our scale-invariant ratio requires energy-denominator normalization $F_t = v_t^p/b_t - u_t^p/a_t$ paired with the $p$-Pohozaev virial weight $K_t = U_t + \frac{1}{p} x U_t'$, where $|u'|^p = |w|^q$ ($w = |u'|^{p-2}u'$, $q = p/(p-1) > 1$) is always $C^1$ on $[0, \infty)$ and the left one-sided crossing slope $H_t^-(s_t)$ remains strictly positive even when $V$ has a flat zero plateau.

The sections that follow formulate these results and carry out the full proof.

## Main theorems {#sec.theorems}

Fix $p \in (1, \infty)$ and let $q = p/(p-1) \in (1, \infty)$ denote its conjugate exponent. Throughout this work, a *confining convex potential* on $\mathbb{R}$ is a convex function $V : \mathbb{R} \to [0, \infty)$ that is finite everywhere on $\mathbb{R}$ (hence continuous and locally Lipschitz) with $V(0) = 0$, $V \not\equiv 0$, and $\lim_{|x|\to\infty} V(x) = +\infty$. We consider the one-dimensional nonlinear $p$-Laplacian Schrödinger eigenvalue problem
$$-\bigl(|u'|^{p-2} u'\bigr)' + V(x)|u|^{p-2} u = \lambda |u|^{p-2} u \qquad \text{on } \mathbb{R},$$
with first two Lusternik-Schnirelmann variational eigenvalues $\lambda_1^{(p)}(V) < \lambda_2^{(p)}(V)$.

```{=latex}
\begin{theorem}[Sharp universal conical lower ratio and rigidity for all $p > 1$]\label{thm.1d}
Fix $p \in (1, \infty)$. For every even, non-constant, confining convex potential $V : \mathbb{R} \to [0, \infty)$ with $V(0) = 0$, the fundamental eigenvalue ratio satisfies
\[\frac{\lambda_2^{(p)}(V)}{\lambda_1^{(p)}(V)} \ge C_{\mathrm{Airy}}(p) := \frac{\lambda_2^{(p)}(|x|)}{\lambda_1^{(p)}(|x|)},\]
with equality if and only if $V(x) = c|x|$ for some $c > 0$. In particular, at $p = 2$, $C_{\mathrm{Airy}}(2) = |a_1|/|a_1'| = 2.2949779548\ldots$, where $-a_1' < 0$ and $-a_1 < 0$ are the first negative zeros of $\mathrm{Ai}'$ and $\mathrm{Ai}$.
\end{theorem}
```

<!-- statement
id: thm-1d
label: PROVED
-->

```{=latex}
\begin{theorem}[Exact large-$p$ asymptotic law for the linear cone]\label{thm.largep}
As $p \to \infty$, the first two whole-line variational eigenvalues $a_p = \lambda_1^{(p)}(|x|)$ and $b_p = \lambda_2^{(p)}(|x|)$ (equivalently, the half-line Neumann and Dirichlet ground minima) of the linear cone $V(x) = |x|$ satisfy
\[\lim_{p \to \infty} p\,\lambda_1^{(p)}(|x|) = 1, \qquad \lim_{p \to \infty} \lambda_2^{(p)}(|x|) = 1, \qquad \text{and consequently} \qquad \lim_{p \to \infty} \frac{C_{\mathrm{Airy}}(p)}{p} = 1.\]
\end{theorem}
```

<!-- statement
id: thm-largep
label: PROVED
-->

```{=latex}
\begin{theorem}[Certified nonlinear conical ratios and benchmark separations]\label{thm.cert}
Authoritative zero-libm directed-rounding C99 interval certification yields rigorous binary64 enclosures of $\lambda_1^{(p)}(|x|)$, $\lambda_2^{(p)}(|x|)$, and $C_{\mathrm{Airy}}(p)$ across $p \in \{3/2, 2, 3, 4, 6, 8, 12, 16\}$ (satisfying strict monotonicity $C_{\mathrm{Airy}}(p_k) < C_{\mathrm{Airy}}(p_{k+1})$ across the sampled sequence) and certifies strict separation $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V) > C_{\mathrm{Airy}}(p)$ for the harmonic ($V(x) = x^2$), quartic ($V(x) = x^4$), and nonsmooth flat-bottom ($V(x) = (|x|-1)_+$) convex wells at $p \in \{3/2, 2, 3, 4\}$.
\end{theorem}
```

<!-- statement
id: thm-cert
label: PROVED
certificate: [results/cert_plaplacian_cone.txt, results/cert_sabotage.txt]
-->

Figure \ref{fig.overview} illustrates the sharp conical floor $C_{\mathrm{Airy}}(p)$ across $1.1 \le p \le 16$ relative to the non-conical benchmark wells and displays the large-$p$ asymptotic convergence of Theorem \ref{thm.largep} up to $p = 256$.

![Sharp conical lower bounds and large-$p$ asymptotics for the 1D $p$-Laplacian. Panel (a) displays the interpolated conical floor $C_{\mathrm{Airy}}(p)$ for $p \in [1.1, 16]$ with circular markers at the eight C99-certified exponents $p \in \{3/2, 2, 3, 4, 6, 8, 12, 16\}$, illustrative shaded forbidden region below $C_{\mathrm{Airy}}(p)$, the leading comparison line $y = p$, and strictly larger convex benchmarks $x^2$, $x^4$, and $(|x|-1)_+$ at $p \in \{3/2, 2, 3, 4\}$. Panel (b) plots interpolated curves through sampled values of $p\,\lambda_1^{(p)}(|x|)$, $\lambda_2^{(p)}(|x|)$, and $C_{\mathrm{Airy}}(p)/p$ on a logarithmic $p$-axis from $p = 1.5$ to $p = 256$, demonstrating convergence to the exact limit $1$ of Theorem \ref{thm.largep}.](figures/fig1_plaplacian_conical_ratio.pdf){#fig.overview}

<!-- audio-description
Two-panel vector plot. Panel (a) plots the eigenvalue ratio lambda_2^(p)/lambda_1^(p) versus exponent p from 1.1 to 16: the solid blue interpolated curve C_Airy(p) rises from about 1.8650 at p=1.5 and 2.2950 at p=2 to about 15.8610 at p=16, closely tracking the dotted gray leading comparison line y = p, with the forbidden region below C_Airy(p) shaded light orange for illustration; above it at p=1.5, 2, 3, 4 sit harmonic x^2 (green squares), flat-bottom (|x|-1)_+ (purple diamonds), and quartic x^4 (orange triangles). Panel (b) plots p*lambda_1 (blue circles), lambda_2 (vermilion squares), and C_Airy(p)/p (green triangles) on a log p scale from 1.5 to 256 against the dotted horizontal limit 1; by p = 256, p*lambda_1 is approximately 1.046 and lambda_2 is approximately 1.045 while C_Airy(p)/p is approximately 0.9990 (having crossed below 1 between p=6 and p=8, reaching 0.9913 at p=16).
-->

As shown in Figure \ref{fig.overview}, the certified conical floor $C_{\mathrm{Airy}}(p)$ sits strictly below every smooth convex benchmark and tracks the leading comparison $y = p$ closely as $p$ increases. We now develop the variational and Riccati framework used to prove Theorem \ref{thm.1d}.

# Variational formulation and nonlinear Riccati monotonicity {#sec.riccati}

Let $V : \mathbb{R} \to [0, \infty)$ be even, non-constant, and confining convex with $V(0) = 0$. Because $V$ is convex and finite everywhere on $\mathbb{R}$, it is locally Lipschitz on $\mathbb{R}$ and admits left and right derivatives $V'_-(x) \le V'_+(x)$ everywhere, with $V'(x)$ existing almost everywhere and being nondecreasing. Moreover, choosing any $x_0 > 0$ with $V(x_0) > 0$, convexity on $[0, \infty)$ gives $V(x) \ge \frac{V(x_0)}{x_0} x$ for all $x \ge x_0$, and consequently
$$x \le x_0 + \frac{x_0}{V(x_0)} V(x) \qquad \text{for all } x \ge 0.$$
Define the weighted Sobolev spaces on the whole line and on the half-line $(0, \infty)$ by
$$\widetilde{X}_V := \Bigl\{ \psi \in W^{1,p}(\mathbb{R}) : \int_{\mathbb{R}} V(x)|\psi(x)|^p \, dx < \infty \Bigr\},$$
$$X_V := \Bigl\{ w \in W^{1,p}(0, \infty) : \int_0^\infty V(x)|w(x)|^p \, dx < \infty \Bigr\},$$
equipped with the norm $\|w\|_{X_V} := \bigl(\int_0^\infty (|w'|^p + (1 + V)|w|^p)\,dx\bigr)^{1/p}$ (and analogously on $\widetilde{X}_V$), together with the Dirichlet subspace $X_{V,0} := \{w \in X_V : w(0) = 0\}$. Note that $X_V$ and $X_{V,0}$ are reflexive, uniformly convex Banach spaces for every $p \in (1, \infty)$ because $w \mapsto (w', (1+V)^{1/p}w)$ embeds $X_V$ isometrically into $L^p(0, \infty) \oplus_p L^p(0, \infty)$. Since $V(x) \to +\infty$ as $|x| \to \infty$, bounded subsets of $\widetilde{X}_V$ (or $X_V$) have uniformly small $L^p$ tails via $\int_{|x|\ge R} |\psi|^p \le V(R)^{-1} \int_{|x|\ge R} V|\psi|^p$, which combines with the compact Rellich-Kondrachov embedding on $(-R, R)$ to yield compact embeddings $\widetilde{X}_V \hookrightarrow L^p(\mathbb{R})$ and $X_V \hookrightarrow L^p(0, \infty)$.

For any $w \in X_V$ (respectively $\psi \in \widetilde{X}_V$), define the $p$-Rayleigh energy functionals
$$\mathcal{E}_V(w) := \int_0^\infty \bigl(|w'(x)|^p + V(x)|w(x)|^p\bigr)\,dx, \qquad \widetilde{\mathcal{E}}_V(\psi) := \int_{\mathbb{R}} \bigl(|\psi'(x)|^p + V(x)|\psi(x)|^p\bigr)\,dx,$$
and let $\mathcal{S}_V := \{\psi \in \widetilde{X}_V : \|\psi\|_{L^p(\mathbb{R})} = 1\}$ denote the unit $L^p$ sphere. The first two Lusternik-Schnirelmann eigenvalues on $\mathbb{R}$ are defined by
$$\lambda_1^{(p)}(V) := \inf_{\psi \in \mathcal{S}_V} \widetilde{\mathcal{E}}_V(\psi), \qquad \lambda_2^{(p)}(V) := \inf_{A \in \Gamma_2} \sup_{\psi \in A} \widetilde{\mathcal{E}}_V(\psi),$$
where $\Gamma_2$ is the family of compact symmetric subsets $A = -A \subset \mathcal{S}_V$ of Krasnoselskii genus $\gamma(A) \ge 2$. Let $a(V)$ and $b(V)$ denote the half-line Neumann and Dirichlet ground minima:
$$a(V) := \inf_{\substack{u \in X_V \\ \|u\|_{L^p(0,\infty)} = 1}} \mathcal{E}_V(u),$$

$$b(V) := \inf_{\substack{v \in X_{V,0} \\ \|v\|_{L^p(0,\infty)} = 1}} \mathcal{E}_V(v).$$

A key tool throughout is Picone's identity for the $p$-Laplacian [AH98]: for any nonnegative $\phi \in W^{1,p}_{\mathrm{loc}}(I)$ and any positive $u \in C^1(I)$ whose flux $w_u = |u'|^{p-2} u'$ belongs to $C^1(I)$, differentiating $\frac{\phi^p}{u^{p-1}} w_u$ alone (without differentiating $|\phi'|^{p-2}\phi'$) gives a.e.\ on $I$:
$$L(\phi, u) = |\phi'|^p - \frac{d}{dx}\left(\frac{\phi^p}{u^{p-1}} w_u\right) + \frac{\phi^p}{u^{p-1}} w_u',$$
where
$$L(\phi, u) := |\phi'|^p - p \left(\frac{\phi}{u}\right)^{p-1} \phi' |u'|^{p-2} u' + (p-1)\left(\frac{\phi}{u}\right)^p |u'|^p \ge 0$$
by Young's inequality $AB \le \frac{1}{p} A^p + \frac{p-1}{p} B^q$ applied to $A = |\phi'|$ and $B = (\phi/u)^{p-1} |u'|^{p-1}$, with $L(\phi, u) = 0$ a.e.\ on $I$ if and only if $\phi/u$ is constant.

```{=latex}
\begin{lemma}[Variational even-odd identification and strict ordering]\label{lem.order}
Let $V : \mathbb{R} \to [0, \infty)$ be even, non-constant, and confining convex with $V(0) = 0$. Then:
\begin{enumerate}[label=(\alph*)]
\item The half-line minima $a = a(V)$ and $b = b(V)$ are attained by unique (up to scaling) positive normalized eigenfunctions $u \in X_V$ and $v \in X_{V,0}$ satisfying $-(|u'|^{p-2} u')' + V u^{p-1} = a u^{p-1}$ on $(0,\infty)$ with $u'(0) = 0$, and $-(|v'|^{p-2} v')' + V v^{p-1} = b v^{p-1}$ on $(0,\infty)$ with $v(0) = 0$ and $v'(0) > 0$. Moreover, $0 < a < b$.
\item $\lambda_1^{(p)}(V) = a(V)$ and $\lambda_2^{(p)}(V) = b(V)$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-order
label: PROVED
-->

*Proof of Lemma \ref{lem.order}.* By compact embedding $X_V \hookrightarrow L^p(0,\infty)$ and weak lower semicontinuity of $\mathcal{E}_V$, both $a(V)$ and $b(V)$ are attained. If $\mathcal{E}_V(w) = 0$ for some unit vector $w \in X_V$, then $w' \equiv 0$, forcing $w$ to be a nonzero constant, impossible in $L^p(0, \infty)$; hence $0 < a \le b$. Replacing $u$ by $|u|$ preserves both $\mathcal{E}_V$ and $L^p$ norm, so we may choose nonnegative minimizers $u \in X_V$ and $v \in X_{V,0}$, solving the Euler-Lagrange ODEs with continuous fluxes $w_u = |u'|^{p-2} u' \in C^1([0, \infty))$ and $w_v = |v'|^{p-2} v' \in C^1([0, \infty))$ (hence $u, v \in C^1([0, \infty))$), with natural boundary condition $u'(0) = 0$ for Neumann and $v(0) = 0$ for Dirichlet. Setting $E(x) := y(x)^p + |w_y(x)|^q$ for a nonnegative solution $y$ with eigenvalue $\lambda$, we have $E' = [p + q(V - \lambda)] y^{p-1} y'$, so Young's inequality gives $|E'| \le C E$ on every bounded interval (forward on $[0, R]$, two-sided on $(0, R]$); hence $y(x_*) = y'(x_*) = 0$ at any $x_* \ge 0$ forces $y \equiv 0$. Since an interior zero of a nonnegative $C^1$ function has zero derivative, $u > 0$ on $[0, \infty)$ and $v > 0$ on $(0, \infty)$. Since $V(0) = 0 < b$ and $V$ is continuous, there exists $\delta > 0$ such that $V(x) < b$ on $[0, \delta]$, so $w_v'(x) = (V(x) - b) v(x)^{p-1} < 0$ on $(0, \delta]$. If $v'(0) = 0$, then $w_v(0) = 0$ would imply $w_v < 0$ and $v' < 0$ on $(0, \delta]$, forcing $v < 0$ on $(0, \delta]$, a contradiction; hence $v'(0) > 0$.

If $\tilde{u} \in X_V$ is any positive minimizer for $a$, apply Picone's identity to the compactly supported cutoff $\phi_R = \eta_R u$ (where $\eta_R \in C_c^\infty([0, \infty))$ satisfies $\eta_R \equiv 1$ on $[0, R]$, $0 \le \eta_R \le 1$, $\eta_R \equiv 0$ on $[2R, \infty)$, and $|\eta_R'| \le 2/R$) against the $C^1$-flux denominator $\tilde{u} > 0$: integrating over $[0, 2R]$ (noting $w_{\tilde{u}}(0) = 0$ and $w_{\tilde{u}}' = (V - a)\tilde{u}^{p-1}$) gives
$$\int_0^{2R} L(\eta_R u, \tilde{u})\,dx = \int_0^{2R} \bigl(|\phi_R'|^p + (V - a)\phi_R^p\bigr)\,dx = \mathcal{E}_V(\eta_R u) - a \int_0^{2R} (\eta_R u)^p\,dx \to 0 \qquad \text{as } R \to \infty,$$
forcing $L(u, \tilde{u}) \equiv 0$ on $(0, \infty)$ by Fatou's lemma and hence $u / \tilde{u}$ constant. The same cutoff Picone argument on $X_{V,0}$ proves uniqueness of $v$ up to scaling (integrating over $[\varepsilon, 2R]$ and sending $\varepsilon \to 0^+$ yields zero boundary contribution at $0$ because $\eta_R v = O(x)$ and $(\eta_R v)^p / \tilde{v}^{p-1} w_{\tilde{v}} = O(x)$ from $\tilde{v}'(0) > 0$). Finally, applying Picone's identity with numerator $\eta_R v$ and denominator $u > 0$ yields $\int_0^\infty L(\eta_R v, u)\,dx = \mathcal{E}_V(\eta_R v) - a \int_0^\infty (\eta_R v)^p\,dx \to b - a$, so equality $a = b$ would force $v/u$ constant, contradicting $v(0) = 0 < u(0)$. Thus $0 < a < b$.

For part (b), the normalized even reflection $2^{-1/p} u(|x|)$ lies in $\mathcal{S}_V$ with energy $a$, so $\lambda_1^{(p)}(V) \le a$. Conversely, for any $\psi \in \mathcal{S}_V$, splitting at $x = 0$ gives $\widetilde{\mathcal{E}}_V(\psi) = \mathcal{E}_V(\psi|_{(0,\infty)}) + \mathcal{E}_V(\psi(- \cdot)|_{(0,\infty)}) \ge a(\|\psi\|_{L^p(0,\infty)}^p + \|\psi\|_{L^p(-\infty,0)}^p) = a$, hence $\lambda_1^{(p)}(V) = a(V)$. For $\lambda_2^{(p)}(V)$, let $v_+(x) := v(x)\mathbf{1}_{x>0}$ and $v_-(x) := v(-x)\mathbf{1}_{x<0}$ be the zero extensions of $v$ to $\mathbb{R}$, and intersect their two-dimensional linear span $\mathrm{span}\{v_+, v_-\}$ with $\mathcal{S}_V$ (note that on the odd diagonal $2^{-1/p}(v_+ - v_-)$ the reflected fluxes match continuously at $x = 0$); this yields a compact symmetric circle $S^1 \subset \mathcal{S}_V$ of genus $2$ on which $\widetilde{\mathcal{E}}_V \equiv b(V)$, so $\lambda_2^{(p)}(V) \le b(V)$. Conversely, for any compact symmetric $A \in \Gamma_2$, the odd continuous trace map $\psi \mapsto \psi(0) \in \mathbb{R}$ must vanish at some $\psi_* \in A$ (otherwise $\psi \mapsto \psi(0)/|\psi(0)|$ would be an odd continuous map $A \to S^0$, forcing $\gamma(A) \le 1$). Since $\psi_*(0) = 0$, both $\psi_*|_{(0,\infty)}$ and $\psi_*(-\cdot)|_{(0,\infty)}$ lie in $X_{V,0}$, so $\widetilde{\mathcal{E}}_V(\psi_*) \ge b(V)(\|\psi_*\|_{L^p(0,\infty)}^p + \|\psi_*\|_{L^p(-\infty,0)}^p) = b(V)$. Hence $\lambda_2^{(p)}(V) = b(V)$. $\square$

We next prove that the eigenfunction ratio $v/u$ increases strictly on $(0, \infty)$ for every confining convex potential, regardless of how rapidly $V$ grows at infinity. On bounded intervals with Robin boundary conditions, logarithmic-flux Riccati comparison was used in [ACH20, Lemmas 2.1 and 2.3]; on the unbounded half-line $(0, \infty)$ we replace the finite Robin endpoint condition by an exterior finite-distance blowup argument.

```{=latex}
\begin{lemma}[Nonlinear Riccati blowup monotonicity]\label{lem.riccati}
Let $u \in X_V$ and $v \in X_{V,0}$ be the positive normalized Neumann and Dirichlet half-line minimizers of Lemma \ref{lem.order}. Define
\[g_1(x) := \left|\frac{u'(x)}{u(x)}\right|^{p-2} \frac{u'(x)}{u(x)}, \qquad g_2(x) := \left|\frac{v'(x)}{v(x)}\right|^{p-2} \frac{v'(x)}{v(x)} \qquad \text{for } x > 0.\]
Then $g_2(x) > g_1(x)$ for all $x \in (0, \infty)$, and consequently the ratio $x \mapsto v(x)/u(x)$ is strictly increasing on $(0, \infty)$.
\end{lemma}
```

<!-- statement
id: lem-riccati
label: PROVED
-->

*Proof of Lemma \ref{lem.riccati}.* On $(0, \infty)$, both $u$ and $v$ are positive and $C^1$, and their fluxes $w_1 = |u'|^{p-2} u'$ and $w_2 = |v'|^{p-2} v'$ are $C^1$, so $g_1 = w_1 / u^{p-1}$ and $g_2 = w_2 / v^{p-1}$ are $C^1$ on $(0, \infty)$. Differentiating $g_1 = w_1 u^{-(p-1)}$ gives
$$g_1' = \frac{w_1'}{u^{p-1}} - (p - 1)\frac{w_1 u'}{u^p} = V - a - (p - 1)\frac{|u'|^p}{u^p} = V - a - (p - 1)|g_1|^q,$$
since $|g_1|^q = |u'/u|^{(p-1)p/(p-1)} = |u'/u|^p$. Identically, $g_2' = V - b - (p - 1)|g_2|^q$.

Near $x \to 0^+$, $u(0) > 0$ and $u'(0) = 0$ give $g_1(0) = 0$, whereas $v(0) = 0$ and $v'(0) > 0$ give $v(x) \sim v'(0) x$, so $g_2(x) \sim x^{-(p-1)} \to +\infty$ as $x \to 0^+$. Thus $g_2(x) > g_1(x)$ for sufficiently small $x > 0$.

Next, choose $R_0 > 0$ such that $V(x) > b$ for all $x \ge R_0$. On $[R_0, \infty)$, $w_1' = (V - a) u^{p-1} > 0$ and $w_2' = (V - b) v^{p-1} > 0$, so both $w_1$ and $w_2$ are strictly increasing on $[R_0, \infty)$. If $w_k(x_*) \ge 0$ at any $x_* \ge R_0$, then $w_k(x) > 0$ and hence $u_k'(x) > 0$ for all $x > x_*$, making the positive eigenfunction strictly increasing on $[x_*, \infty)$ and contradicting $u_k \in L^p(0, \infty)$. Therefore $w_1(x) < 0$ and $w_2(x) < 0$, hence $g_1(x) < 0$ and $g_2(x) < 0$, for all $x \ge R_0$.

Now suppose for contradiction that $g_2(x_0) \le g_1(x_0)$ at some point $x_0 > 0$. By continuity, there is a first crossing $x_* \in (0, x_0]$ where $g_2(x_*) = g_1(x_*)$. At every point where $g_2 = g_1$, the Riccati equations yield
$$(g_2 - g_1)' = \bigl(V - b - (p - 1)|g_2|^q\bigr) - \bigl(V - a - (p - 1)|g_1|^q\bigr) = a - b < 0.$$
Hence $g_2 - g_1$ can vanish at most once (crossing strictly from positive to negative), which forces $g_2(x) < g_1(x)$ for all $x > x_*$. Taking $x_1 := \max(x_* + 1, R_0)$, on $[x_1, \infty)$ we have $g_2(x) < g_1(x) < 0$, so $h(x) := g_1(x) - g_2(x) > 0$ satisfies $|g_2(x)| = |g_1(x)| + h(x)$. Since $q > 1$, the convex power difference satisfies
$$|g_2|^q - |g_1|^q = (|g_1| + h)^q - |g_1|^q = q \int_0^h (|g_1| + s)^{q-1} \, ds \ge q \int_0^h s^{q-1} \, ds = h^q.$$
Consequently, on $[x_1, \infty)$,
$$h' = g_1' - g_2' = (b - a) + (p - 1)(|g_2|^q - |g_1|^q) > (p - 1) h^q.$$
Integrating $h' / h^q > p - 1$ from $x_1$ to $x > x_1$ and using $(p - 1)(q - 1) = 1$ yields
$$h(x)^{1-q} < h(x_1)^{1-q} - (p - 1)(q - 1)(x - x_1) = h(x_1)^{1-q} - (x - x_1).$$
As $q > 1$ and $h(x_1) > 0$, this forces $h(x) \to +\infty$ at or before the finite distance $x_1 + h(x_1)^{1-q} < \infty$, contradicting the continuity of $g_1$ and $g_2$ on $(0, \infty)$. Thus $g_2(x) > g_1(x)$ for all $x > 0$. Since $t \mapsto |t|^{p-2} t$ is strictly increasing on $\mathbb{R}$, $g_2 > g_1$ implies $v'/v > u'/u$, and hence $(v/u)' = u^{-2}(v' u - v u') > 0$ on $(0, \infty)$. $\square$

# The $p$-Pohozaev virial identity and envelope homotopy {#sec.homotopy}

Given an even confining convex potential $V$ with $V(0) = 0$, introduce the one-parameter homotopy
$$U_t(x) := V(x) + t x \qquad \text{on } [0, \infty), \qquad t \ge 0.$$
For every $t \ge 0$, $U_t$ is convex and confining on $[0, \infty)$ with $U_t(0) = 0$. Moreover, the bound $x \le x_0 + \frac{x_0}{V(x_0)} V(x)$ ensures that the weighted norms $\|\cdot\|_{X_{U_t}}$ are mutually equivalent to $\|\cdot\|_{X_V}$ for all $t \ge 0$, so the energy spaces $X_{U_t} = X_V$ and $X_{U_t,0} = X_{V,0}$ do not depend on $t$. Let $a_t := a(U_t) < b_t := b(U_t)$ be the Neumann and Dirichlet ground eigenvalues on $(0, \infty)$ with unique positive $L^p$-normalized eigenfunctions $u_t \in X_V$ and $v_t \in X_{V,0}$, and define the energy-normalized density difference
$$F_t(x) := \frac{v_t(x)^p}{b_t} - \frac{u_t(x)^p}{a_t}, \qquad x > 0.$$

```{=latex}
\begin{lemma}[$p$-Pohozaev virial identity and unique crossing]\label{lem.virial}
For every $t \ge 0$:
\begin{enumerate}[label=(\alph*)]
\item Let $K_t(x) := U_t(x) + \frac{1}{p} x U_t'(x)$ (defined a.e.\ on $(0, \infty)$). Then $K_t u_t^p, K_t v_t^p \in L^1(0, \infty)$ and
\[\int_0^\infty K_t(x) u_t(x)^p \, dx = a_t, \qquad \int_0^\infty K_t(x) v_t(x)^p \, dx = b_t.\]
Consequently,
\[\int_0^\infty K_t(x) F_t(x) \, dx = 0.\]
\item There exists a unique crossing point $s_t \in (0, \infty)$ such that $F_t(x) < 0$ on $(0, s_t)$, $F_t(s_t) = 0$, and $F_t(x) > 0$ on $(s_t, \infty)$.
\item Define the nondecreasing virial slope function $H_t(x) := U_t(x)/x + \frac{1}{p} U_t'(x)$ a.e.\ on $(0, \infty)$, with one-sided limits $H_t^-(x) = U_t(x)/x + \frac{1}{p} U'_{t,-}(x)$ and $H_t^+(x) = U_t(x)/x + \frac{1}{p} U'_{t,+}(x)$. Then $H_t^-(s_t) > 0$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-virial
label: PROVED
-->

*Proof of Lemma \ref{lem.virial}.* Let $y$ be either $u_t$ (eigenvalue $\lambda = a_t$) or $v_t$ (eigenvalue $\lambda = b_t$), with flux $w = |y'|^{p-2} y' \in C^1([0, \infty))$. Because $q = p/(p-1) > 1$, the map $s \mapsto |s|^q$ is $C^1$ on $\mathbb{R}$ with derivative $q |s|^{q-2} s$. By the chain rule, $x \mapsto |y'(x)|^p = |w(x)|^q$ belongs to $C^1([0, \infty))$ even at points where $y' = 0$, and satisfies
$$\frac{d}{dx}\bigl(|y'|^p\bigr) = q |w|^{q-2} w \, w' = q y' w'.$$
Since $1/q = (p-1)/p$, multiplying $w' = (U_t - \lambda) y^{p-1}$ by $x y'$ gives on any bounded interval $[0, R]$:
$$\frac{p-1}{p} \int_0^R x \frac{d}{dx}\bigl(|y'|^p\bigr)\,dx = \frac{1}{p} \int_0^R x (U_t - \lambda) (y^p)'\,dx.$$
Integrating the left-hand side by parts yields $\frac{p-1}{p} R |y'(R)|^p - \frac{p-1}{p} \int_0^R |y'|^p\,dx$. On the right-hand side, $U_t$ is locally Lipschitz on $[0, R]$ and $x y^p$ is $C^1$, so integrating by parts gives
$$\frac{1}{p} R (U_t(R) - \lambda) y(R)^p - \frac{1}{p} \int_0^R \bigl(U_t - \lambda + x U_t'\bigr) y^p\,dx.$$
Notice that the boundary term at $x = 0$ vanishes identically in both cases ($x = 0$ annihilates $x |y'|^p$ and $x(U_t - \lambda) y^p$). Multiplying by $p$ and rearranging gives
$$\int_0^R (U_t + x U_t' - \lambda) y^p \, dx - (p - 1)\int_0^R |y'|^p \, dx = R(U_t(R) - \lambda) y(R)^p - (p-1) R |y'(R)|^p.$$
Because $|y'|^p + (1 + U_t) y^p \in L^1(0, \infty)$, there exists a sequence $R_n \to \infty$ along which $R_n (|y'(R_n)|^p + U_t(R_n) y(R_n)^p + y(R_n)^p) \to 0$. Since $x U_t' \ge 0$ a.e.\ and $y^p \ge 0$, monotone convergence yields $x U_t' y^p \in L^1(0, \infty)$ and
$$\int_0^\infty (U_t + x U_t' - \lambda) y^p \, dx = (p - 1) \int_0^\infty |y'|^p \, dx.$$
Substituting the normalized energy relation $\int_0^\infty |y'|^p\,dx = \lambda - \int_0^\infty U_t y^p\,dx$ gives
$$p \int_0^\infty U_t y^p \, dx + \int_0^\infty x U_t' y^p \, dx = p \lambda,$$
and dividing by $p$ yields $\int_0^\infty K_t y^p\,dx = \lambda$ (part (a); subtracting the divided identities for $v_t$ and $u_t$ gives $\int_0^\infty K_t F_t \, dx = 0$).

For part (b), factor $F_t(x) = u_t(x)^p b_t^{-1} \bigl((v_t(x)/u_t(x))^p - b_t/a_t\bigr)$. Since $v_t(0) = 0 < u_t(0)$, $F_t(0) = -u_t(0)^p/a_t < 0$. By Lemma \ref{lem.riccati}, $v_t/u_t$ is strictly increasing on $(0, \infty)$, hence so is $(v_t/u_t)^p$. Let $x_{\mathrm{flat}} := \sup\{x \ge 0 : V(x) = 0\} < \infty$ (finite since $V \not\equiv 0$), and pick $x_{\mathrm{pos}} > x_{\mathrm{flat}}$ so that $V(x_{\mathrm{pos}}) > 0$. Then $V \equiv 0$ on $[0, x_{\mathrm{flat}}]$ and $V > 0$ on $(x_{\mathrm{flat}}, \infty)$, so $K_t(x) \ge 0$ a.e.\ on $[0, \infty)$ and $K_t(x) > 0$ a.e.\ on $(x_{\mathrm{flat}}, \infty)$. If $F_t$ never became positive on $(0, \infty)$, strict monotonicity of $v_t/u_t$ would force $F_t(x) < 0$ for every $x \in (0, \infty)$, giving $\int_0^\infty K_t F_t\,dx < 0$ (since $K_t > 0$ a.e.\ on $(x_{\mathrm{flat}}, \infty)$ even if $V \equiv 0$ on $[0, x_{\mathrm{flat}}]$), contradicting $\int_0^\infty K_t F_t \, dx = 0$. Therefore $F_t$ assumes positive values, and continuity plus strict increase of $v_t/u_t$ yields a unique crossing $s_t \in (0, \infty)$ with $F_t < 0$ on $(0, s_t)$, $F_t(s_t) = 0$, and $F_t > 0$ on $(s_t, \infty)$.

For part (c), both $U_t(x)/x$ (by convexity with $U_t(0) = 0$) and the monotone representative $U'_{t,-}(x) \le U'_{t,+}(x)$ are nondecreasing, so $H_t^-(x) \le H_t(x) \le H_t^+(x)$ holds a.e.\ on $(0, \infty)$ with $H_t^\pm$ nondecreasing and nonnegative. If $H_t^-(s_t) = 0$, then $H_t(x) = 0$ (hence $K_t(x) = x H_t(x) = 0$) for almost every $x \in (0, s_t)$, while $H_t > 0$ (hence $K_t > 0$) a.e.\ on $(\max(x_{\mathrm{flat}}, s_t), \infty)$ (where $H_t \ge t + V(x)/x > 0$ for $x > x_{\mathrm{flat}}$). This would force $\int_0^\infty K_t F_t \, dx = \int_{s_t}^\infty K_t F_t \, dx > 0$, contradicting part (a). Hence $H_t^-(s_t) > 0$. $\square$

Next, we establish differentiability of $a_t$ and $b_t$ along the homotopy without analytic perturbation theory, using the variational envelope inequalities together with Clarkson uniform convexity of $X_V$. (Compare [ACH20, Lemma 2.4 and Section 3] for the finite-interval Robin gap derivative and [CLW11, eq. (6) and Section 3] for bounded-interval Dirichlet potential and density variations; here the potential homotopy $U_t = V + t|x|$ operates on $\mathbb{R}$ and pairs with the virial weight $K_t$.)

```{=latex}
\begin{lemma}[Envelope differentiability and strict homotopy descent]\label{lem.envelope}
The functions $t \mapsto a_t$ and $t \mapsto b_t$ are continuous on $[0, \infty)$ and continuously differentiable on $(0, \infty)$, with
\[\frac{d}{dt} a_t = \int_0^\infty x \, u_t(x)^p \, dx, \qquad \frac{d}{dt} b_t = \int_0^\infty x \, v_t(x)^p \, dx,\]
and right-hand derivatives given by the same formulas at $t = 0^+$. Consequently, for every $t > 0$,
\[\frac{d}{dt} \ln \frac{b_t}{a_t} = \int_0^\infty x \, F_t(x) \, dx \le 0,\]
with strict inequality $\frac{d}{dt}\ln(b_t/a_t) < 0$ for all $t > 0$ unless $V(x) = c|x|$ for some $c > 0$.
\end{lemma}
```

<!-- statement
id: lem-envelope
label: PROVED
-->

*Proof of Lemma \ref{lem.envelope}.* Fix any $t \ge 0$ and any $t' \ge 0$. Testing $\mathcal{E}_{U_{t'}}$ with $u_t$ and $\mathcal{E}_{U_t}$ with $u_{t'}$ yields
$$a_{t'} \le \mathcal{E}_{U_{t'}}(u_t) = a_t + (t' - t) \int_0^\infty x \, u_t^p \, dx, \qquad a_t \le \mathcal{E}_{U_t}(u_{t'}) = a_{t'} + (t - t') \int_0^\infty x \, u_{t'}^p \, dx.$$
Thus for $t' > t \ge 0$,
$$\int_0^\infty x \, u_{t'}^p \, dx \le \frac{a_{t'} - a_t}{t' - t} \le \int_0^\infty x \, u_t^p \, dx,$$
with the reverse inequalities for $0 \le t' < t$. Because $x \le x_0 + \frac{x_0}{V(x_0)} V(x)$ gives $\int_0^\infty x u_{t'}^p\,dx \le C(1 + a_{t'})$, $t' \mapsto a_{t'}$ is locally Lipschitz and hence continuous on $[0, \infty)$. Moreover, on any compact interval $[0, T]$, $\|u_{t'}\|_{X_V}^p \le \mathcal{E}_V(u_{t'}) + 1 \le a_T + 1$ is uniformly bounded. For any sequence $t_k \to t$ in $[0, \infty)$, reflexivity of $X_V$ and compact embedding $X_V \hookrightarrow L^p(0, \infty)$ give a subsequence converging weakly in $X_V$ and strongly in $L^p(0, \infty)$ to some nonnegative $\tilde{u} \in X_V$ with $\|\tilde{u}\|_{L^p} = 1$. By weak lower semicontinuity of $\mathcal{E}_{U_t}$ on $X_V$ and $|t - t_k| \int_0^\infty x u_{t_k}^p\,dx \to 0$,
$$a_t \le \mathcal{E}_{U_t}(\tilde{u}) \le \liminf_{k \to \infty} \mathcal{E}_{U_t}(u_{t_k}) = \liminf_{k \to \infty} \Bigl(a_{t_k} + (t - t_k)\int_0^\infty x u_{t_k}^p\,dx\Bigr) = a_t.$$
By uniqueness of the positive normalized minimizer (Lemma \ref{lem.order}), $\tilde{u} = u_t$, so the entire family satisfies $u_{t'} \rightharpoonup u_t$ weakly in $X_{U_t}$ and $\|u_{t'}\|_{X_{U_t}}^p = \mathcal{E}_{U_t}(u_{t'}) + 1 \to a_t + 1 = \|u_t\|_{X_{U_t}}^p$. Since $X_{U_t}$ embeds isometrically into the uniformly convex space $L^p(0,\infty) \oplus_p L^p(0,\infty)$ ($1 < p < \infty$), weak convergence together with norm convergence implies strong convergence $u_{t'} \to u_t$ in $X_{U_t}$ (hence in $X_V$) as $t' \to t$. Using $x \le C(1 + V(x))$ and the elementary bound $|A^p - B^p| \le p(A^{p-1} + B^{p-1})|A - B|$ with Hölder's inequality, we obtain $\int_0^\infty x u_{t'}^p\,dx \to \int_0^\infty x u_t^p\,dx$. The envelope squeeze inequalities therefore force $t \mapsto a_t$ to be $C^1$ on $(0, \infty)$ (and right-differentiable at $t = 0$) with $a_t' = \int_0^\infty x u_t^p\,dx$. The identical argument on $X_{V,0}$ proves $b_t' = \int_0^\infty x v_t^p\,dx$.

For the sign of $\frac{d}{dt}\ln(b_t/a_t) = \int_0^\infty x F_t \, dx$, choose $h_t \in [H_t^-(s_t), H_t^+(s_t)]$. By Lemma \ref{lem.virial}(c), $h_t > 0$. Since $H_t$ is nondecreasing a.e.\ and $K_t(x) = x H_t(x)$, Lemma \ref{lem.virial}(a) yields
$$0 = \int_0^\infty x H_t(x) F_t(x)\,dx = h_t \int_0^\infty x F_t(x)\,dx + \int_0^\infty x \bigl(H_t(x) - h_t\bigr) F_t(x)\,dx.$$
By Lemma \ref{lem.virial}(b) and monotonicity of $H_t$, $(H_t(x) - h_t) F_t(x) \ge 0$ for a.e.\ $x \in (0, \infty)$ (on $(0, s_t)$, $H_t \le H_t^-(s_t) \le h_t$ and $F_t < 0$; on $(s_t, \infty)$, $H_t \ge H_t^+(s_t) \ge h_t$ and $F_t > 0$). Dividing by $h_t > 0$ gives $\int_0^\infty x F_t\,dx \le 0$.

Equality $\int_0^\infty x F_t\,dx = 0$ forces $\int_0^\infty x(H_t(x) - h_t) F_t(x)\,dx = 0$, and since $F_t(x) \ne 0$ for all $x \ne s_t$, we must have $H_t(x) = h_t$ for a.e.\ $x > 0$. Since $U_t$ is locally Lipschitz on $[0, \infty)$ with $U_t(0) = 0$, multiplying $H_t(x) = h_t$ by $p x^p$ gives
$$\bigl(x^p U_t(x)\bigr)' = p x^{p-1} U_t(x) + x^p U_t'(x) = p x^p H_t(x) = p h_t x^p \qquad \text{a.e. on } (0, \infty).$$
Integrating from $0$ to $x$ yields $x^p U_t(x) = \frac{p}{p+1} h_t x^{p+1}$, so $U_t(x) = c_t x$ with $c_t = \frac{p}{p+1} h_t$, and hence $V(x) = (c_t - t) x$ for $x \ge 0$. Because $V \ge 0$ is non-constant and even, $c := c_t - t > 0$ and $V(x) = c|x|$. $\square$

```{=latex}
\begin{lemma}[Rescaled $t \to \infty$ conical convergence]\label{lem.limit}
As $t \to \infty$,
\[\lim_{t \to \infty} t^{-p/(p+1)} a_t = \lambda_1^{(p)}(|x|), \qquad \lim_{t \to \infty} t^{-p/(p+1)} b_t = \lambda_2^{(p)}(|x|),\]
and consequently $\lim_{t \to \infty} b_t / a_t = C_{\mathrm{Airy}}(p)$.
\end{lemma}
```

<!-- statement
id: lem-limit
label: PROVED
-->

*Proof of Lemma \ref{lem.limit}.* Apply the $L^p$-isometric change of variable $x = t^{-1/(p+1)} y$, setting $\tilde{w}(y) := t^{-1/(p(p+1))} w(t^{-1/(p+1)} y)$ so that $\|\tilde{w}\|_{L^p(0,\infty)} = \|w\|_{L^p(0,\infty)}$. Direct substitution gives
$$t^{-p/(p+1)} \mathcal{E}_{U_t}(w) = \int_0^\infty \Bigl(|\tilde{w}'(y)|^p + \bigl(y + t^{-p/(p+1)} V(t^{-1/(p+1)} y)\bigr) |\tilde{w}(y)|^p\Bigr)\,dy.$$
Since $V \ge 0$, dropping the nonnegative remainder gives the lower bound $t^{-p/(p+1)} a_t \ge \lambda_1^{(p)}(|x|)$ and $t^{-p/(p+1)} b_t \ge \lambda_2^{(p)}(|x|)$ for every $t > 0$. For the upper bound, let $\varepsilon > 0$. Because $C_c^\infty([0, \infty))$ is dense in $X_{|y|}$ and $C_c^\infty((0, \infty))$ is dense in $X_{|y|,0}$, choose normalized compactly supported $\phi_N \in C_c^\infty([0, \infty))$ and $\phi_D \in C_c^\infty((0, \infty))$ with $\mathcal{E}_{|y|}(\phi_N) \le \lambda_1^{(p)}(|x|) + \varepsilon$ and $\mathcal{E}_{|y|}(\phi_D) \le \lambda_2^{(p)}(|x|) + \varepsilon$. On the bounded support $[0, M]$ of $\phi_N$ or $\phi_D$, continuity of $V$ with $V(0) = 0$ gives $\sup_{y \in [0, M]} t^{-p/(p+1)} V(t^{-1/(p+1)} y) \to 0$ as $t \to \infty$. Testing $\phi_N$ and $\phi_D$ yields $\limsup_{t\to\infty} t^{-p/(p+1)} a_t \le \lambda_1^{(p)}(|x|) + \varepsilon$ and $\limsup_{t\to\infty} t^{-p/(p+1)} b_t \le \lambda_2^{(p)}(|x|) + \varepsilon$. Since $\varepsilon > 0$ is arbitrary, both limits follow. $\square$

*Proof of Theorem \ref{thm.1d}.* By Lemma \ref{lem.order}, $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V) = b_0/a_0$. By Lemma \ref{lem.envelope}, $t \mapsto \ln(b_t/a_t)$ is continuous on $[0, \infty)$ and satisfies $\frac{d}{dt}\ln(b_t/a_t) \le 0$ for all $t > 0$, so $b_0/a_0 \ge b_t/a_t$ for all $t > 0$; passing to $t \to \infty$ via Lemma \ref{lem.limit} yields $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V) \ge C_{\mathrm{Airy}}(p)$. If $V(x) = c|x|$ ($c > 0$), scaling $x = c^{-1/(p+1)} y$ multiplies both $\lambda_1^{(p)}$ and $\lambda_2^{(p)}$ by $c^{p/(p+1)}$, giving equality. Conversely, if $V$ is not of the form $c|x|$, Lemma \ref{lem.envelope} gives $\frac{d}{dt}\ln(b_t/a_t) < 0$ strictly for all $t > 0$, so $b_0/a_0 > b_1/a_1 \ge \lim_{t\to\infty} b_t/a_t = C_{\mathrm{Airy}}(p)$. At $p = 2$, $-(y'') + (x - \lambda)y = 0$ solves via $\mathrm{Ai}(x - \lambda)$, whose Neumann condition $\mathrm{Ai}'(-\lambda_1) = 0$ and Dirichlet condition $\mathrm{Ai}(-\lambda_2) = 0$ give $\lambda_1^{(2)}(|x|) = |a_1'|$, $\lambda_2^{(2)}(|x|) = |a_1|$, and $C_{\mathrm{Airy}}(2) = |a_1|/|a_1'| = 2.2949779548\ldots$ $\square$

Figure \ref{fig.homotopy} illustrates the strict homotopy descent along $U_t = V + t|x|$ at $p = 3$ for the three non-conical benchmark potentials and plots the single-crossing density difference $F_0(x)$ alongside the nonnegative virial integrand $x(H_0(x) - h_0) F_0(x)$ for $V(x) = x^2$.

![Homotopy monotonicity and single-crossing virial positivity at $p = 3$. Panel (a) shows the strict monotone descent of $b_t/a_t$ (interpolated across sampled $t \in [0, 32]$) along $U_t(x) = V(x) + t|x|$ for $V(x) = x^4$, $V(x) = (|x|-1)_+$, and $V(x) = x^2$ toward the conical limit $C_{\mathrm{Airy}}(3) \approx 3.1888$. Panel (b) plots the normalized crossing $F_0(x) = v_0^3/b_0 - u_0^3/a_0$ (crossing from negative to positive at the unique point $s_0$) and the everywhere nonnegative virial integrand $x(H_0(x) - h_0) F_0(x)$ for $V(x) = x^2$ at $p = 3$ and $t = 0$.](figures/fig2_homotopy_and_largep.pdf){#fig.homotopy}

<!-- audio-description
Two-panel vector plot. Panel (a) plots b_t/a_t versus homotopy parameter t from 0 to 32 at p = 3: the quartic x^4 curve (orange triangles) drops from about 6.779 toward 3.22, the flat-bottom (|x|-1)_+ curve (purple diamonds) drops from about 6.462 toward 3.19, and the harmonic x^2 curve (green squares) drops from about 4.961 toward 3.22, all strictly above the horizontal blue cone limit C_Airy(3) approx 3.1888. Panel (b) plots F_0(x) (blue solid) crossing 0 from negative to positive at s_0 near 1.126 and the shaded vermilion curve x*(H_0(x)-h_0)*F_0(x), which stays nonnegative everywhere on (0, infinity) and strictly positive away from s_0.
-->

Figure \ref{fig.homotopy} confirms the strict monotone descent of $b_t/a_t$ along $U_t$ toward $C_{\mathrm{Airy}}(3)$ together with the single-crossing positivity of the virial integrand $x(H_0(x) - h_0) F_0(x)$ on $(0, \infty)$.

# Exact large-$p$ asymptotics for the linear cone {#sec.largep}

We now prove Theorem \ref{thm.largep} using four clean explicit bounds for $V(x) = |x|$ on $(0, \infty)$: a descending ramp and Hölder-cutoff pair for $a_p := \lambda_1^{(p)}(|x|)$, and a symmetric tent and trace-integration pair for $b_p := \lambda_2^{(p)}(|x|)$.

*Proof of Theorem \ref{thm.largep}.* Fix $p > 1$ and let $q = p/(p-1)$.

**Step 1: Upper bound $\limsup_{p\to\infty} p \, a_p \le 1$.** Set $L := \exp(3(\ln p)/p) > 1$ (so $L^p = p^3$ and $L \to 1$ as $p \to \infty$) and test the descending ramp $\phi(x) := (1 - x/L)_+$ on $[0, \infty)$, supported on $[0, L]$. Direct integration gives
$$\int_0^L \phi(x)^p \, dx = \frac{L}{p + 1}, \qquad \int_0^L |\phi'(x)|^p \, dx = L^{1-p}, \qquad \int_0^L x \, \phi(x)^p \, dx = L^2 \int_0^1 y(1 - y)^p \, dy = \frac{L^2}{(p + 1)(p + 2)}.$$
Hence, using $L^p = p^3$,
$$a_p \le \mathcal{E}_{|x|}(\phi) / \|\phi\|_{L^p}^p = \frac{p + 1}{L^p} + \frac{L}{p + 2} = \frac{p + 1}{p^3} + \frac{L}{p + 2}.$$
Multiplying by $p$ and noting that $L = \exp(3(\ln p)/p) \to 1$ as $p \to \infty$, we obtain
$$p \, a_p \le \frac{p + 1}{p^2} + \frac{p \, L}{p + 2} \xrightarrow{p \to \infty} 1, \qquad \text{so} \qquad \limsup_{p \to \infty} p \, a_p \le 1.$$

**Step 2: Lower bound $\liminf_{p\to\infty} p \, a_p \ge 1$.** Let $u \in X_{|x|}$ be the positive $L^p$-normalized Neumann minimizer for $a_p$, and set $K := \int_0^\infty |u'|^p \, dx \ge 0$ and $M := \int_0^\infty x u^p \, dx \ge 0$, so that $K + M = a_p$. First,
$$\int_1^\infty u(x)^p \, dx \le \int_1^\infty x \, u(x)^p \, dx \le M, \qquad \text{whence} \qquad \int_0^1 u(x)^p \, dx = 1 - \int_1^\infty u(x)^p \, dx \ge 1 - M.$$
Introduce the bounded Lipschitz weight $\eta(x) := \min(x, 1)$ on $[0, \infty)$, which satisfies $\eta(0) = 0$ and $\eta'(x) = \mathbf{1}_{(0, 1)}(x)$ a.e. Because $u \in W^{1,p}(0, \infty)$ satisfies $\lim_{x\to\infty} u(x) = 0$, integrating by parts on $[0, \infty)$ gives zero boundary contribution:
$$\int_0^1 u(x)^p \, dx = \int_0^\infty \eta'(x) u(x)^p \, dx = -p \int_0^\infty \eta(x) u(x)^{p-1} u'(x) \, dx \le p \int_0^\infty \eta(x) u(x)^{p-1} |u'(x)| \, dx.$$
Applying Hölder's inequality with exponents $(p, q)$ (noting $(p - 1)q = p$ and $1/q = (p - 1)/p$) and using $\eta(x)^q \le \eta(x) \le x$ for all $x \ge 0$ (since $0 \le \eta(x) \le 1$ and $q > 1$), we obtain
$$1 - M \le \int_0^1 u(x)^p \, dx \le p \left(\int_0^\infty |u'(x)|^p \, dx\right)^{1/p} \left(\int_0^\infty \eta(x)^q u(x)^p \, dx\right)^{(p-1)/p} \le p \, K^{1/p} M^{(p-1)/p}.$$
Because $0 \le K \le a_p$ and $0 \le M \le a_p$, we have $K^{1/p} M^{(p-1)/p} \le a_p$ and $1 - a_p \le 1 - M$. Thus $1 - a_p \le p a_p$, which rearranges to $(p + 1) a_p \ge 1$ for every $p > 1$, and therefore
$$p \, a_p \ge \frac{p}{p + 1} \xrightarrow{p \to \infty} 1, \qquad \text{so} \qquad \liminf_{p \to \infty} p \, a_p \ge 1.$$
Combining Steps 1 and 2 proves $\lim_{p\to\infty} p \, a_p = 1$.

**Step 3: Upper bound $\limsup_{p\to\infty} b_p \le 1$.** With $L := \exp(3(\ln p)/p)$ as in Step 1, test the symmetric tent $\psi(x) := \min(x/L, 2 - x/L)_+$ on $[0, 2L]$ (extended by $0$ on $[2L, \infty)$, so $\psi \in X_{|x|,0}$). By symmetry of $\psi(x)^p$ about $x = L$,
$$\int_0^{2L} \psi(x)^p \, dx = \frac{2L}{p + 1}, \qquad \int_0^{2L} |\psi'(x)|^p \, dx = 2 L^{1-p}, \qquad \int_0^{2L} x \, \psi(x)^p \, dx = L \int_0^{2L} \psi(x)^p \, dx = \frac{2L^2}{p + 1}.$$
Consequently,
$$b_p \le \frac{p + 1}{L^p} + L = \frac{p + 1}{p^3} + L \xrightarrow{p \to \infty} 1, \qquad \text{so} \qquad \limsup_{p \to \infty} b_p \le 1.$$

**Step 4: Lower bound $\liminf_{p\to\infty} b_p \ge 1$.** Let $v \in X_{|x|,0}$ be the positive $L^p$-normalized Dirichlet minimizer for $b_p$. Since $v(0) = 0$, Hölder's inequality on $[0, x]$ gives
$$v(x) = \int_0^x v'(s) \, ds \le x^{(p-1)/p} \left(\int_0^x |v'(s)|^p \, ds\right)^{1/p} \le x^{(p-1)/p} b_p^{1/p},$$
hence $v(x)^p \le x^{p-1} b_p$ for all $x > 0$. Fix any $c \in (0, 1)$. Integrating this bound over $[0, c]$ yields
$$\int_0^c v(x)^p \, dx \le b_p \int_0^c x^{p-1} \, dx = \frac{b_p c^p}{p}.$$
Since $\int_0^\infty v^p \, dx = 1$, the remaining mass on $[c, \infty)$ is at least $1 - b_p c^p / p$, and therefore
$$b_p \ge \int_0^\infty x \, v(x)^p \, dx \ge c \int_c^\infty v(x)^p \, dx \ge c \left(1 - \frac{b_p c^p}{p}\right).$$
Rearranging gives $b_p \bigl(1 + c^{p+1}/p\bigr) \ge c$, so $\liminf_{p\to\infty} b_p \ge c$. Since $c \in (0, 1)$ is arbitrary, $\liminf_{p\to\infty} b_p \ge 1$, and combining with Step 3 gives $\lim_{p\to\infty} b_p = 1$.

Finally, Steps 1-4 yield
$$\lim_{p \to \infty} \frac{C_{\mathrm{Airy}}(p)}{p} = \lim_{p \to \infty} \frac{b_p}{p \, a_p} = \frac{1}{1} = 1. \qquad \square$$

# Certified conical constants, benchmarks, and formal verification {#sec.cert}

## Zero-libm C99 directed-rounding certification and Lean 4 audit {#sec.c99}

*Proof of Theorem \ref{thm.cert}.* To establish Theorem \ref{thm.cert} rigorously without floating-point rounding ambiguities or transcendental library dependencies, `code/cert_plaplacian_cone.c` implements a standalone zero-libm IEEE-754 binary64 directed-rounding interval ODE solver using hardware MXCSR round-to-$+\infty$ arithmetic (with explicit FTZ/DAZ zero checks and `g_bad` failure trapping). For a candidate $\lambda$ and potential $V$, we integrate the 1D Riccati system backward from a tail point $R$ (choosing $\Delta = 1$ for quartic $x^4$ and $\Delta = 4$ otherwise) using two separate conditional contradictions:
1. **Lower-bound test (`want_dir = CERT_LT`):** Assume for contradiction $\lambda \ge \lambda_0$, where $\lambda_0$ is the true eigenvalue, and verify $V(R) - \lambda > p - 1$ (for integer $p \ge 2$) or $V(R) - \lambda > 1/2$ (for $p = 3/2$). By Lemma \ref{lem.riccati}, the true logarithmic flux satisfies $g_0(x) < 0$ for all $x \ge R$. On $[-1, 0]$, $g_0' = V(x) - \lambda_0 - (p-1)|g_0|^q > 0$ uniformly on $[R, \infty)$, so $g_0(R) \ge -1$ would force $g_0 \ge 0$ in finite distance; hence $g_0(R) < -1$. In backward time $\tau = R - x$, the $\lambda$-trial starting at $-1$ dominates $g_0$ strictly whenever $\lambda \ge \lambda_0$. Therefore reaching $y(0) < 0$ (resp. $g(0) < 0$) for Neumann, or reaching $x = 0$ without a Dirichlet pole ($z(0) > 0$, $y(0) > 0$, or an inverse-chart step crossing $x < 0$ before the pole) contradicts $\lambda \ge \lambda_0$ and certifies $\lambda < \lambda_0$.
2. **Upper-bound test (`want_dir = CERT_GT`):** Assume for contradiction $\lambda \le \lambda_0$. On $[R, R+\Delta]$, choose an integer $B \ge 2$ with $B^{1/(p-1)} > 2/\Delta$ satisfying $(p-1)B^p \ge 2(V(R+\Delta)-\lambda)$ for integer $p$ (so $D = -g_0 \ge B^{p-1}$ satisfies $D' \ge \frac{p-1}{2} D^q$ and blows up within $2/B < \Delta$) or $B^3 \ge 4(V(R+\Delta)-\lambda)$ for $p = 3/2$ (blowup within $2/B^2 < \Delta$). Thus $g_0(R) > -B_{\mathrm{flux}}$, i.e., $y_0(R) > -B$ for integer $p$ (starting in the $y$-chart at $y = -B$, $g = -B^{p-1}$) and $g_0(R) > -B$ for $p = 3/2$ (starting in the $g$-chart at $g = -B$). In backward time, the $\lambda$-trial starting at $-B$ stays strictly below $g_0$. Therefore crossing $y = 0$ (resp. $g = 0$) at $x \ge 0$ for Neumann, or reaching a Dirichlet pole $z = 0$ (resp. $\eta = 0$) at $x > 0$ contradicts $\lambda \le \lambda_0$ and certifies $\lambda > \lambda_0$.

Every step uses representable binary64 targets with outward-rounded displacement intervals, exact corner splitting at $x = 1$ for $(|x|-1)_+$, and exact integer interval division in the $z$-chart ($z = 1/y$ for integer $p \ge 2$). On decreasing inverse paths (`x(y)` or `x(g)`), a step crossing $x < 0$ places $x = 0$ strictly before the terminal section (certifying a negative Neumann endpoint or a pole-free Dirichlet interval $[0, R]$); in the $z$-chart, reaching $z < 0$ after entering the chart with $z > 0$ implies by continuity an earlier zero strictly before the negative endpoint (hence at $x > 0$ even if the step reaches $x = 0$) since $dz/d\tau = -1$ at every zero $z = 0$ (excluding return, and for odd $p$ the polynomial extension agrees with the true ODE up to that first zero). The 2D Picard box helper `transfer_2d_picard` certifies negative slope $dv/du < 0$ for the chart changes `y(x)` $\leftrightarrow$ `x(y)` (using switch threshold `ihi(y) > -0.375` and target `y = 0.375`, with `dx/dy <= 0` and $g'(x) = V(x) - \lambda < 0$ across $y = 0$ for $p > 2$) and `g(x)` $\leftrightarrow$ `x(g)` (up to `g = 0.125`, and `g = 1` for $p = 3/2$). The $z$-chart switch uses direct interval reciprocation at fixed $x$ ($dz/dx = +1$ at $z = 0$), and the $p = 3/2$ $\eta$-chart switch at $g = \eta = 1$ uses $\eta = g^{-1/2}$ with $dx/d\eta = 4\eta^3/(1 - 2(V-\lambda)\eta^6) > 0$ for $\eta > 0$ (checked positive denominator, so backward derivative in $\tau_\eta = 1 - \eta$ is negative).

Compiled with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -mno-80387 -fno-builtin`, disassembly and dynamic-symbol inspection of the ordinary binaries `cert_O0` and `cert_O2` (`code/replay.sh`) confirms `FMA=0`, `hwsqrt=0`, `x87=0`, `libm=0`, and `bad_math_sym=0` under both GCC 13.3.0 and GCC 15.2.0 (`results/cert_gcc13.txt`, `results/cert_gcc15.txt`), with byte-identical `-O0`, `-O2`, and sanitizer (`ASan+UBSan`) stdout (`results/cert_plaplacian_cone.txt`) and clean rejection of all six negative sabotage targets tested against the common positive control run (`results/cert_sabotage.txt`). Independent `mpmath` (50-digit Airy zeros at $p = 2$), SciPy `DOP853` checks (primary `a`, `b`, and `b/a` inside the authoritative C99 hexadecimal boxes, cutoff and tolerance perturbation stability within `1e-10` and `1e-9`, and the $p=3/2$ C99 box enclosing both exact decimal endpoints of $1.257651072981 < a_{3/2} < 1.257651072982$), and SymPy checks (`code/mpmath_crosscheck.py`, `results/mpmath_crosscheck.txt`) confirm the certified intervals.

In parallel, the standalone zero-Mathlib Lean 4.36.0 library `lean/PLaplacianConicalRatio/` formalizes the conditional algebraic and inequality steps (without integrating ODEs or computing spectral values inside Lean): the ordered-field prelude and power helpers (`Basic.lean`), the Riccati crossing and tail blowup inequalities, single-crossing flux lemmas, virial-convexity sign theorem, and homotopy bounds (`RiccatiAndVirial.lean`), the $p$-Pohozaev virial rearrangement, algebraic cancellation of the assumed integrated $p$-ODE identity, scaling invariance, and large-$p$ ramp/Hölder/tent/trace algebra (`ConeAndLargeP.lean`), and the outward interval division enclosure together with exact `Nat` rational verification of $C_{\mathrm{Airy}}(p_k) < C_{\mathrm{Airy}}(p_{k+1})$ and all 12 benchmark separations imported from the C99 hexadecimal receipt (`IntervalAudit.lean`, generated via `code/gen_lean_interval_audit.py`). Auditing all 35 named theorems in `lean/AxiomsCheck.lean` via `lake env lean AxiomsCheck.lean` and kernel-checking the root module via `lake env leanchecker PLaplacianConicalRatio` both exit with status `0`, zero `sorry`, zero `native_decide`, and standard Lean axioms `{propext, Classical.choice, Quot.sound}` only (`results/lean_check.txt`).

| $p$ | $\lambda_1^{(p)}(\|x\|)$ | $\lambda_2^{(p)}(\|x\|)$ | $C_{\mathrm{Airy}}(p)$ | Cross-check |
|----:|-----------------------------|-----------------------------|-----------------------------|---------------:|
| $3/2$ | $[1.25765107, 1.25765108]$ | $[2.34553912, 2.34553913]$ | $[1.86501580, 1.86501581]$ | $1.865015805$ |
| $2$ | $[1.01879297, 1.01879298]$ | $[2.33810741, 2.33810742]$ | $[2.29497795, 2.29497796]$ | $2.294977955$ |
| $3$ | $[0.68870572, 0.68870573]$ | $[2.19611482, 2.19611483]$ | $[3.18875646, 3.18875648]$ | $3.188756470$ |
| $4$ | $[0.49853065, 0.49853066]$ | $[2.05157747, 2.05157749]$ | $[4.11524837, 4.11524840]$ | $4.115248385$ |
| $6$ | $[0.30506024, 0.30506026]$ | $[1.83687458, 1.83687460]$ | $[6.02135014, 6.02135035]$ | $6.021350267$ |
| $8$ | $[0.21285153, 0.21285155]$ | $[1.69517626, 1.69517628]$ | $[7.96412471, 7.96412522]$ | $7.964124849$ |
| $12$ | $[0.12804752, 0.12804754]$ | $[1.52350978, 1.52350980]$ | $[11.8980016, 11.8980029]$ | $11.898001958$ |
| $16$ | $[0.08974444, 0.08974446]$ | $[1.42343253, 1.42343255]$ | $[15.8609528, 15.8609551]$ | $15.860954067$ |

: Certified conical eigenvalues and sharp ratios $C_{\mathrm{Airy}}(p)$ from the zero-libm C99 solver (authoritative exact hexadecimal bounds in `results/cert_plaplacian_cone.txt`; outward decimal bounds shown) and independent `DOP853` cross-checks (`results/mpmath_crosscheck.txt`).

Across the eight certified exponents above, $C_{\mathrm{Airy}}(p)$ increases strictly from $[1.86501580, 1.86501581]$ at $p = 3/2$ to $[15.8609528, 15.8609551]$ at $p = 16$. The next table compares the certified eigenvalue ratios of three non-conical convex benchmarks against these sharp conical floors across $p \in \{3/2, 2, 3, 4\}$.

| Potential $V(x)$ | $p$ | Certified ratio | Margin above $C_{\mathrm{Airy}}(p)$ |
|-----------------------------|-----:|-----------------------------|-----------------------------:|
| Harmonic $x^2$ | $3/2$ | $[2.25117629, 2.25117630]$ | $> 0.38616048$ |
| Harmonic $x^2$ | $2$ | $[2.99999996, 3.00000004]$ | $> 0.70502201$ |
| Harmonic $x^2$ | $3$ | $[4.96121705, 4.96121708]$ | $> 1.77246058$ |
| Harmonic $x^2$ | $4$ | $[7.60826405, 7.60826409]$ | $> 3.49301565$ |
| Quartic $x^4$ | $3/2$ | $[2.56157890, 2.56157891]$ | $> 0.69656310$ |
| Quartic $x^4$ | $2$ | $[3.58337313, 3.58337314]$ | $> 1.28839518$ |
| Quartic $x^4$ | $3$ | $[6.77890866, 6.77890869]$ | $> 3.59015219$ |
| Quartic $x^4$ | $4$ | $[12.2907324, 12.2907325]$ | $> 8.17548403$ |
| Flat-bottom $(|x|-1)_+$ | $3/2$ | $[2.41437724, 2.41437725]$ | $> 0.54936143$ |
| Flat-bottom $(|x|-1)_+$ | $2$ | $[3.36058511, 3.36058512]$ | $> 1.06560715$ |
| Flat-bottom $(|x|-1)_+$ | $3$ | $[6.46213432, 6.46213433]$ | $> 3.27337785$ |
| Flat-bottom $(|x|-1)_+$ | $4$ | $[12.3020808, 12.3020810]$ | $> 8.18683243$ |

: Certified non-conical benchmark eigenvalue ratios and strict separation margins above the upper endpoint of $C_{\mathrm{Airy}}(p)$ (`results/cert_plaplacian_cone.txt`, Lean `benchmarks_strict_above_cone`).

Every certified benchmark ratio above clears the upper endpoint of $C_{\mathrm{Airy}}(p)$ by a strict positive margin verified in `IntervalAudit.lean`. The final table records the numerical large-$p$ convergence of $p\,\lambda_1^{(p)}(|x|)$, $\lambda_2^{(p)}(|x|)$, and $C_{\mathrm{Airy}}(p)/p$ up to $p = 256$.

| $p$ | $p \, \lambda_1^{(p)}(|x|)$ | $\lambda_2^{(p)}(|x|)$ | $C_{\mathrm{Airy}}(p)/p$ |
|-------:|------------------------:|-----------------------:|------------------------:|
| $1.1$ | $1.57327440$ | $2.17303683$ | $1.38121921$ |
| $2.0$ | $2.03758594$ | $2.33810741$ | $1.14748898$ |
| $4.0$ | $1.99412263$ | $2.05157748$ | $1.02881210$ |
| $8.0$ | $1.70281235$ | $1.69517627$ | $0.99551561$ |
| $16.0$ | $1.43591114$ | $1.42343254$ | $0.99130963$ |
| $32.0$ | $1.25604873$ | $1.24817762$ | $0.99373344$ |
| $64.0$ | $1.14677912$ | $1.14258079$ | $0.99633903$ |
| $128.0$ | $1.08299245$ | $1.08086003$ | $0.99803100$ |
| $256.0$ | $1.04645284$ | $1.04538545$ | $0.99898000$ |

: Numerical large-$p$ convergence of $p\,\lambda_1^{(p)}(|x|)$, $\lambda_2^{(p)}(|x|)$, and $C_{\mathrm{Airy}}(p)/p$ (`results/mpmath_crosscheck.txt`). Notice that $C_{\mathrm{Airy}}(p)/p - 1$ changes sign between $p = 6$ and $p = 8$ and climbs back from $0.9913$ at $p = 16$ to $0.9990$ at $p = 256$.

These numerical values accord with the asymptotic limit established in Theorem \ref{thm.largep}.

## Concluding remarks {#sec.conclusions}

We have established the sharp conical lower bound $\lambda_2^{(p)}(V)/\lambda_1^{(p)}(V) \ge C_{\mathrm{Airy}}(p)$ with unique extremal ray $V(x) = c|x|$ across all $p \in (1, \infty)$ for even one-dimensional confining convex potentials satisfying $V(0) = 0$, together with the exact asymptotic law $C_{\mathrm{Airy}}(p)/p \to 1$ as $p \to \infty$ and certified conical enclosures at the eight exponents listed in Theorem \ref{thm.cert}. Theorems \ref{thm.1d} through \ref{thm.cert} apply specifically to the fundamental ratio $\lambda_2^{(p)}/\lambda_1^{(p)}$ of even one-dimensional confining convex potentials; higher eigenvalues ($k \ge 3$), asymmetric convex wells, and higher-dimensional radial operators ($d \ge 2$) lie outside the scope of the single-crossing one-dimensional Riccati-homotopy argument proved here.

In particular, the evenness hypothesis in Theorem \ref{thm.1d} cannot simply be dropped. At $p = 2$, taking $V_c(x) = x$ for $x \ge 0$ and $V_c(x) = c(-x)$ for $x < 0$ ($c \ge 1$) yields monotone quadratic forms bounded below by $V_1(x) = |x|$; zero extensions of the first two half-line Dirichlet modes provide uniform upper bounds, while extracting weak convergence in $X_{|x|}$ and strong $L^2$ convergence preserves orthogonality and the $O(1/c)$ negative weighted moment forces the limits to vanish on $(-\infty, 0)$ with zero trace at $0$. Weak lower semicontinuity on each limiting span then yields the reverse minimax bounds and convergence to the Dirichlet half-line Airy ratio $|a_2|/|a_1| \approx 1.748401046865 < C_{\mathrm{Airy}}(2)$.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/plaplacian-convex-well-conical-ratio-lower-bound (DOI: 10.5281/zenodo.25774928). All source files, verification receipts, and Lean 4 formalizations are included in the repository:

- Authoritative C99 interval certifier and dual-compiler replay harness: `code/cert_plaplacian_cone.c`, `code/replay.sh`, `code/c99_parity_record.txt`, and verification receipts `results/cert_plaplacian_cone.txt`, `results/cert_sabotage.txt`, `results/cert_gcc15.txt`, and `results/cert_gcc13.txt`.
- Independent numerical cross-check script and vector figure generator: `code/mpmath_crosscheck.py`, `results/mpmath_crosscheck.txt`, and `figures/make_figures.py`.
- Standalone Lean 4.36.0 formalization and audit generator: `lean/PLaplacianConicalRatio/`, `lean/AxiomsCheck.lean`, `code/gen_lean_interval_audit.py`, and `results/lean_check.txt`.
- Integrity manifest: `results/SHA256SUMS` (verified by `make verify-sums`).

All verification targets run offline from these repository files via the build rules in the Makefile.

# Acknowledgements {#sec.ack}

We are grateful to Allegretto and Huang [AH98], Andrews, Clutterbuck, and Hauer [ACH20], Ashbaugh and Benguria [AB89; AB93], Cheng, Lian, and Wang [CLW11], Fleckinger, Harrell, and de Thélin [FHT04], Horváth and Kiss [HK05; HK06], Lindqvist [Lin90], and Chen and Hauer [CH26], whose nonlinear Picone, spectral-ratio, and convexity gap results laid the foundations for this work.

# Use of AI {#sec.ai}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.references}

- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989), no. 2, 419-424, doi:10.2307/2046959.
- **[AB93]** M. S. Ashbaugh, R. D. Benguria, *Eigenvalue ratios for Sturm-Liouville operators*, J. Differential Equations **103** (1993), no. 1, 205-219, doi:10.1006/jdeq.1993.1047.
- **[AC11]** B. Andrews, J. Clutterbuck, *Proof of the fundamental gap conjecture*, J. Amer. Math. Soc. **24** (2011), no. 3, 899-916, doi:10.1090/s0894-0347-2011-00699-1, arXiv:1006.1686.
- **[ACH20]** B. Andrews, J. Clutterbuck, D. Hauer, *The fundamental gap for a one-dimensional Schrödinger operator with Robin boundary conditions*, preprint (2020), arXiv:2002.06900.
- **[AH98]** W. Allegretto, Y. X. Huang, *A Picone's identity for the p-Laplacian and applications*, Nonlinear Anal. **32** (1998), no. 7, 819-830, doi:10.1016/S0362-546X(97)00530-0.
- **[BL76]** H. J. Brascamp, E. H. Lieb, *On extensions of the Brunn-Minkowski and Prékopa-Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation*, J. Funct. Anal. **22** (1976), no. 4, 366-389, doi:10.1016/0022-1236(76)90004-5.
- **[CH26]** R. Chen, D. Hauer, *Fundamental gaps for the Dirichlet p-Laplacian on convex domains*, preprint (2026), arXiv:2608.13443.
- **[CLW11]** Y.-H. Cheng, W.-C. Lian, W.-C. Wang, *The dual eigenvalue problems for p-Laplacian*, preprint (2011), arXiv:1105.2182.
- **[FHT04]** J. Fleckinger, E. M. Harrell, F. de Thélin, *On the fundamental eigenvalue ratio of the p-Laplacian*, preprint (2004), arXiv:math/0411013.
- **[HK05]** M. Horváth, M. Kiss, *A bound for ratios of eigenvalues of Schrödinger operators on the real line*, Discrete Contin. Dyn. Syst. Suppl. (2005), 403-409.
- **[HK06]** M. Horváth, M. Kiss, *A bound for ratios of eigenvalues of Schrödinger operators with single-well potentials*, Proc. Amer. Math. Soc. **134** (2006), no. 5, 1425-1434, doi:10.1090/S0002-9939-05-08100-1.
- **[Lav94]** R. B. Lavine, *The eigenvalue gap for one-dimensional convex potentials*, Proc. Amer. Math. Soc. **121** (1994), no. 3, 815-821, doi:10.1090/s0002-9939-1994-1185270-4.
- **[Lin90]** P. Lindqvist, *On the equation $\mathrm{div}(|\nabla u|^{p-2}\nabla u)+\lambda|u|^{p-2}u=0$*, Proc. Amer. Math. Soc. **109** (1990), no. 1, 157-164, doi:10.2307/2048375.
