# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)
Writing reviewer model family: Qwen (Alibaba)

## Commit log

| Date (UTC) | Milestone |
|---|---|
| 2026-12-29 | Milestone 1: Zero-libm C99 directed-rounding 1D Riccati interval ODE solver (`code/cert_plaplacian_cone.c`, `code/replay.sh`), dual-compiler GCC 15.2.0 / GCC 13.3.0 disassembly audit (`cert_O0`, `cert_O2` checked for zero FMA/hwsqrt/x87/libm) and 3-way `-O0 == -O2 == ASan+UBSan` parity verification, 6 negative sabotage targets tested against the common positive control run (`results/cert_sabotage.txt`), independent `mpmath`/SciPy/SymPy cross-checks (`code/mpmath_crosscheck.py`, `results/mpmath_crosscheck.txt`), adversarial boundary-hypothesis scan (`results/boundary_scan.txt`), and zero-`sorry` standalone Lean 4.36.0 library (`lean/PLaplacianConicalRatio/`, `lean/AxiomsCheck.lean`, 35 audited declarations, `lake env leanchecker` exit `0`, `results/lean_check.txt`). |
| 2026-12-29 | Milestone 2: Manuscript (`paper.md`), plain-English companion (`intro/intro.md`), three two-panel vector PDF figures (`figures/make_figures.py`), compiled PDFs via `mdtexpdf`, literature and Lean Zulip priority search records, and release packaging metadata (`CITATION.cff`, `.zenodo.json`, `LICENSE`, `LICENSE-paper.md`). |
| 2026-12-29 | Milestone 3 (Round 1-2 revisions): Fixed independent-variable drift, 2D Picard chart transfers, integer interval division, and Neumann `y = 0` / `g = 0` stopping in `code/cert_plaplacian_cone.c`; upgraded `code/mpmath_crosscheck.py` to test `a`, `b`, and `b/a` individually with B1 regression check and stability tests; added Andrews-Clutterbuck-Hauer (`arXiv:2002.06900`) and Cheng-Lian-Wang (`arXiv:1105.2182`) citations and comparisons; tightened `code/gen_lean_interval_audit.py` exact rational checks; aligned `README.md`, Figure 1(a) legend, Figure 2(b) axis bounds, Picone regularity, witness proof, Lean formal scope, and companion asymptotics. |

## Authorship

- Idea and mathematical direction: Michaël Perreault (ORCID 0009-0003-0017-7658).
- AI assistance: disclosed in the `Use of AI` sections of `paper.md` and `intro/intro.md` using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`, `Qwen (Alibaba)`).

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)

- Proof bodies and intermediate estimates were inspected for all accessible antecedents: Andrews, Clutterbuck, and Hauer (`arXiv:2002.06900`, Lemmas 2.1, 2.3, 2.4, Section 3), Cheng, Lian, and Wang (`arXiv:1105.2182`, Lemmas 2.1-2.2, eq. (6), Section 3), Horváth and Kiss (2005, `doi:10.1007/s00028-005-0181-9` / `HK05` real-line preprint), Fleckinger, Harrell, and de Thélin (`arXiv:math/0411013`), Andrews and Clutterbuck (`arXiv:1006.1686`), and Chen and Hauer (`arXiv:2608.13443`).
- Abstract/excerpt-only background records: Ashbaugh and Benguria (1989, 1993), Horváth and Kiss (2006), Lindqvist (1990), Allegretto and Huang (1998), Brascamp and Lieb (1976), and Lavine (1994).
- Automated 2024-2026 search logs (archived in the dated 2026-12-29 literature and Lean Zulip priority records): arXiv, Crossref, Zenodo, OpenAlex (top 100 titles per spelling on retried queries), GitHub, Hexagon, and Lean Zulip public streams.
- Status: Independent cross-family priority adjudication recorded (`Priority verdict: CLEAR`, Round 8).

## Unformalized-Prose Lemma Inventory

Within the layered verification boundary, Lean 4.36.0 (`lean/PLaplacianConicalRatio/`, 35 declarations audited in `lean/AxiomsCheck.lean`, 0 `sorry`, 0 `native_decide`, `lake env leanchecker` exit 0, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalizes the conditional algebraic and inequality steps (without integrating ODEs or computing spectral values inside Lean): the ordered-field prelude and power helpers (`Basic.lean`), the Riccati crossing and tail blowup inequalities, single-crossing flux lemmas, virial-convexity sign theorem, and homotopy bounds (`RiccatiAndVirial.lean`), the $p$-Pohozaev virial rearrangement, algebraic cancellation of the assumed integrated $p$-ODE identity $(x^p V)' = (p+1)c x^p$, scaling invariance, and large-$p$ ramp/Hölder/tent/trace algebra (`ConeAndLargeP.lean`), and the outward interval division enclosure together with exact `Nat` rational comparison of the scaled values imported from `results/cert_plaplacian_cone.txt` (`IntervalAudit.lean`).

The following analytic continuum steps are proved in full in prose in `paper.md` (Sections 2 through 4) rather than inside the standalone zero-Mathlib Lean 4 kernel, with concrete exponent constants and benchmark separations certified authoritatively in `code/cert_plaplacian_cone.c` and independently cross-checked in `code/mpmath_crosscheck.py`:

| Lemma / Result | Exact Proof Location in `paper.md` | Status (`new` or `cited`) | Checked by Referee Family | Why not in Lean |
|---|---|---|---|---|
| Weighted Sobolev space $X_V$, compact embedding into $L^p$, Picone simplicity, symmetric genus-2 intersection, and even/odd identification $\lambda_1^{(p)} = a$, $\lambda_2^{(p)} = b$ | Section 2 (Lemma 2.1) | cited [AH98; Lin90] + new deduction | ChatGPT (OpenAI) | Nonlinear Sobolev spaces, Krasnoselskii genus, and $p$-Laplacian Picone theory outside standalone zero-Mathlib Lean kernel |
| Nonlinear Riccati ODE, exterior flux negativity, finite-distance blowup contradiction $h' > (p-1)h^q$, and strict monotonicity of $v/u$ | Section 2 (Lemma 2.2) | adapted from [ACH20] + new exterior blowup | ChatGPT (OpenAI) | Differential equations, convex power integration, and $L^p$ integrability outside standalone Lean kernel |
| $C^1$ regularity of $|u'|^p = |w|^q$, $p$-Pohozaev virial identity along $R_n \to \infty$, unique crossing $s_t$, and $H_t^-(s_t) > 0$ closure | Section 3 (Lemma 3.1) | new | ChatGPT (OpenAI) | Lebesgue integration by parts, monotone convergence, and a.e. convex derivatives outside standalone Lean kernel |
| Envelope squeeze inequalities, Clarkson uniform convexity strong convergence in $X_V$, differentiability $\frac{d}{dt}\ln(b_t/a_t) = \int_0^\infty x F_t \, dx \le 0$, and cone integration | Section 3 (Lemma 3.2) | adapted from [ACH20] + new virial closure | ChatGPT (OpenAI) | Uniform convexity of $L^p \oplus_p L^p$, weak compactness, and ODE integration outside standalone Lean kernel |
| Rescaled $t \to \infty$ convergence $t^{-p/(p+1)} a_t \to \lambda_1^{(p)}(|x|)$, $t^{-p/(p+1)} b_t \to \lambda_2^{(p)}(|x|)$ via $C_c^\infty$ core | Section 3 (Lemma 3.3) | new | ChatGPT (OpenAI) | $C_c^\infty$ form-domain approximation and rescaled variational limits outside standalone Lean kernel |
| Two-estimate large-$p$ proof: descending ramp, $\min(x,1)$ Hölder lower bound, symmetric tent, and trace bound $v(x)^p \le x^{p-1} b_p$ | Section 4 (Theorem 2) | new | ChatGPT (OpenAI) | Lebesgue integration, Hölder inequality, and $W^{1,p}$ trace bounds outside standalone Lean kernel (algebraic identities formalized in `ConeAndLargeP.lean`) |
