# Exact Sharp Constants, Bi-Equiangular Rigidity, and the Non-Analytic Phase Transition in the Lee, Tang, and Zhang Schatten $p$-Norm Inequality

Companion MIT-licensed verification repository for the manuscript:

> **Lluís Eriksson**, *Exact Sharp Constants, Bi-Equiangular Rigidity, and the Non-Analytic Phase Transition in the Lee, Tang, and Zhang Schatten $p$-Norm Inequality* (December 2026).

## Main Results Verified

1. **Theorem 1 (All-Rank Fixed-Dimension Constant for $m \ge n \ge 2$):** Exact determination of $c_p^{\mathrm{abs}}(m,n)$ across all $p \in [1,\infty]$ via polar-factorization Schatten and Hölder inequalities, giving $C_{p,n}^{\star}$ for $1 < p < 2$ and $C_{p,n}^{\mathrm{TZ}}$ for $2 \le p < \infty$, and strictly improving Zhang's (2026) bound $\min\{m,n\}^{1/2-1/(2p)}$ whenever $m \ge n \ge 2$ and $1 < p < \infty$.
2. **Theorem 2 (Exact Sub-Hilbertian Rank-One Constant and Tight-Frame Rigidity):** Complete resolution of $c_p^{\mathrm{rk}1}(m,n) = C_{p,\min(m,n)}^{\star}$ for all $1 < p < 2$, plus complete all-rank equality classification for $m \ge n \ge 2$: every nonzero summand must be rank one, forming the unique bi-equiangular simplex for $m=n$ and an exact isotropic-cone tight frame for $m > n$.
3. **Theorem 3 (All-Dimensional Cubic Constant and Sharp $p=4$ Commuting Threshold):** Unconditional all-dimensional arbitrary-rank proof of $c_3(2) = 2^{-1/3}\varphi^{5/6}$ ($\varphi = (1+\sqrt{5})/2$), plus a complete if-and-only-if characterization among $p \ge 2$ of the commuting $(a,b,D)$-decoupled inequality ($p \in [2,4]$) together with explicit $3\times 3$ commuting diagonal counterexamples for every $p > 4$.
4. **Theorem 4 (Analytic Structure and $C^\infty$ Instanton Phase Transition at $p = 2$):** Unique critical root of the logistic balance equation, strict separation $C_{p,d}^{\mathrm{TZ}} < C_{p,d}^{\star} < d^{1/2-1/(2p)}$, universal large-$d$ limit $2^{-1/p}$, and exact $C^\infty$ non-analytic instanton splitting as $p \to 2^-$.
5. **Theorem 5 (Exact Benchmark Constant at $(d,p) = (2, 3/2)$):** Closed quadratic-surd constant $c_{3/2}^{\mathrm{abs}}(m,2) = c_{3/2}^{\mathrm{rk}1}(2,n) = ((107 + 51\sqrt{17})/256)^{1/6} = 1.0364143573\ldots$, certified by zero-calculus algebraic sum-of-squares identities in $\mathbb{Q}[\sqrt{17}]$ and $\mathbb{Q}[\sqrt{5}]$.

## Five-Layer Verification Architecture

| Layer | Artifact | Scope | Check |
|---|---|---|---|
| 1 | `verify/verify_zero_float.py` | Exact $\mathbb{Q}$, $\mathbb{Q}[\sqrt{17}]$, $\mathbb{Q}[\sqrt{5}]$ certificates, AST `(0,0,0)` | 182 exact checks (`ALL_PASS`) |
| 2 | `verify/hp_check.py` | 60-digit and 140-digit `mpmath` checks (incl. instanton & tight frame) | 119 checks (`HP_ALL_PASS`) |
| 3 | `verify/test_suite.py` | Complex arbitrary-rank tests + adversarial negative controls | 58 passed (`pytest -W error`) |
| 4 | `lean/LeeTangZhangSharp.lean` | Pure `Init`-only Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`, 0 `Classical.choice`) | 26 theorems, axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$ |
| 5 | `paper/main.tex` | Self-contained 21-page manuscript (`pdflatex`, 0 warnings/overfull/underfull) | Clean build (`paper/main.pdf`) |

## One-Command Reproduction

```bash
./run_all.sh
```
