# One-power density cancellation for the complete strength score

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap unrestricted normalization.  This note continues
`overlap_strength_fisher_flow_dec17.md` and
`overlap_strength_score_inverse_obstruction_dec17.md`.

**Status.**  Keeping the complete auxiliary top density inside the
strength-score second moment cancels exactly one dangerous terminal
denominator.  The sharp pointwise power improves from `u^{-3}` to
`u^{-2}`.  After multiplication by the Fisher factor `u^2=a^4`, the
explicit local spectral inverse power disappears.  The remaining density
ratio, full-strength derivative moment, bad-region mark, and other
suppliers may still carry strong strength or cutoff dependence.  They are
not bounded here, so no interacting normalization gate or score is claimed.

## 1. Complete enlarged law

For translated origin `s`, retain the complete transported terminal
matrix and put

\[
 H_s=A_{c,s}^*A_{c,s},\qquad
 F_{s,u}=u+(1-u)H_s,\qquad 0<u<1.
\]

Write the distinct quartet eigenvalues of `H_s` as
`v_{s,1},\ldots,v_{s,l}`, so the full terminal dimension is `n=4l`.
On the positive-density chart,

\[
 p_{s,u}=p_{s,c}\prod_{r=1}^{l}
 [u+(1-u)v_{s,r}].                                           \tag{1}
\]

Density-zero fields remain in the bounded-mark fallback of
`overlap_flat_circle_budget_dec17.md` (PR #619).  Terminal kernels are
allowed because every factor in (1) is at least `u`.

Along a differentiable physical link path, let

\[
 q_s(u)=\partial_u\partial_t\log p_{s,u}.
\]

The exact identity from PR #624 is

\[
 q_s(u)=-\operatorname{Tr}_{q}
       (F_{s,u}^{-2}\partial_tH_s).                           \tag{2}
\]

It gives

\[
 q_s(u)^2\le {1\over2^2}
 \left(\sum_{i=1}^{n}
 {v_{s,i}\over[u+(1-u)v_{s,i}]^4}\right)
 \|\partial_tA_{c,s}\|_{\rm HS}^2.                        \tag{3}
\]

The index `i` in (3) includes fourfold quartet multiplicity.

## 2. Exact cancellation of one denominator

Multiply (3) by the physical density (1).  Grouping the four identical
copies of each quartet gives

\[
 \begin{split}
 p_{s,u}q_s(u)^2
 &\le p_{s,c}\|\partial_tA_{c,s}\|_{\rm HS}^2
 \sum_{r=1}^{l}
 {v_{s,r}\over[u+(1-u)v_{s,r}]^3}
 \prod_{j\ne r}[u+(1-u)v_{s,j}]\\
 &\le p_{s,c}\|\partial_tA_{c,s}\|_{\rm HS}^2
 \sum_{r=1}^{l}
 {v_{s,r}\over[u+(1-u)v_{s,r}]^3}.                           \tag{4}
 \end{split}
\]

No determinant or source factor was replaced: the first line is the
complete density-weighted bound, and the second uses only
`0\le u+(1-u)v\le1`.

The exact scalar maximum is

\[
 \max_{0\le v\le1}{v\over[u+(1-u)v]^3}
 =
 \begin{cases}
 {4\over27(1-u)}u^{-2},&0<u\le2/3,\\
 1,&2/3\le u<1.
 \end{cases}                                                  \tag{5}
\]

The first branch is attained at `v=u/[2(1-u)]`; the second is attained
at `v=1`.  The first-branch expression is an upper bound on the entire
interval.  The interior equality is realized algebraically on the terminal
circle by `v=(1+y^2)^{-1}` and `u=2/(y^2+3)`; this is a sharpness
diagnostic, not a claim that the Wilson/overlap gauge law realizes the
maximizer with positive probability.  Therefore

\[
 \boxed{\;
 p_{s,u}q_s(u)^2
 \le {n\over27(1-u)}u^{-2}\cdot
 p_{s,c}\|\partial_tA_{c,s}\|_{\rm HS}^2 .
 \;}                                                         \tag{6}
\]

Compared with PR #624, the complete density has supplied exactly one
factor of the dangerous quartet denominator.

## 3. Integrated variance with every discarded mean

Let

\[
 Z_u={1\over|S|}\sum_s\int p_{s,u}\,d\mu_\beta,\qquad
 Z_c={1\over|S|}\sum_s\int p_{s,c}\,d\mu_\beta,
\]

and let `E_u` be the normalized law on the complete pair `(s,U)`.
Define the full-strength derivative moment

\[
 R_c={1\over |S|Z_c}\sum_s\int
 p_{s,c}\|\partial_tA_{c,s}\|_{\rm HS}^2\,d\mu_\beta.
\]

Extend (6) by zero on body/top-density-zero configurations.  Such
configurations contribute zero to both density-weighted strength-score
integrals, while their bounded terminal mark is handled separately by
PR #619.  With this full-law convention, integration of (6) gives

\[
 E_u[q_s(u)^2]
 \le {n\over27(1-u)}u^{-2}{Z_c\over Z_u}R_c.                \tag{7}
\]

For any physical conditioning sigma-algebra `G`, the exact total-variance
identity is

\[
 \operatorname{Var}_u(q_s)
 =E_u[\operatorname{Var}_u(q_s\mid G)]
  +\operatorname{Var}_u(E_u[q_s\mid G]).                    \tag{8}
\]

Thus (7) controls the sum of the conditional variance and the variance of
every discarded conditional mean.  Dropping the second term would lose
part of the physical origin/gauge fluctuation; it is retained in (8).
In particular,

\[
 u^2\operatorname{Var}_u(q_s)
 \le {n\over27(1-u)}{Z_c\over Z_u}R_c.                     \tag{9}
\]

The `u^{-1}` loss of the separated estimate in PR #624 is absent.
Pointwise `F_{s,u}\ge u` also gives the cutoff-independent but very
large comparison

\[
 1\le {Z_c\over Z_u}\le u^{-l}.                            \tag{10}
\]

Equation (10) is not a useful numerical normalization margin at the active
tiny strength; it only gives a cutoff-independent upper bound for the
remaining ratio at fixed terminal resolution.  The ratio itself can still
depend on the ultraviolet cutoff.

## 4. Perturbative and cyclic interface

The next sufficient supplier is a quantitative complete-law estimate of
`(Z_c/Z_u)R_c`, or a sharper version of the first line of (4) that keeps
the other quartet factors.  A one- or two-loop calculation must therefore
control the full-strength physical derivative moment with transported
rows, thermal seam, charged sectors, and a bounded nonlinear remainder.
An anomalous dimension of an isolated soft insertion is not enough.

If cyclic transport supplies

\[
 {Z_c\over Z_u}R_c\le C\,\beta^{-3/50},
\]

then (9) transfers the same `\beta^{-3/50}` gain to the complete
strength-score variance, including the discarded means.  Conversely, a
persistent noncontact term of fixed relative strength must still produce
at least `\beta^{3/50}` cyclic growth to defeat that gain.  An extensive
clipped-pressure error does not control the individual quartet factor in
(4).

Thermal resonance is not removed: it remains inside `R_c`.  Accidental
kernels are retained by `F_{s,u}\ge u`.  Charged-sector saturation and
all image multiplicities occur in the products and sums of (1)--(7).
There is no colour, momentum, or field-space projection.

## 5. Reproduction

Run

```sh
python3 n1/research/overlap_adjoint_20261205/check_overlap_strength_density_one_power_dec17.py
```

The checker verifies the density-weighted inequality on complete quartet
matrices, both branches of (5), the sharp `u^{-2}` exponent, and (8) with
a nonzero discarded-mean variance.

## 6. Independent review

- Technical review: `/root/origin_fisher_technical`, PASS after checking
  every quartet factor, constant, optimizer branch, integrated density
  ratio, total-variance term, beta-power transfer, and checker output.
- Scope review: `/root/origin_fisher_scope`, SCOPE PASS after checking the
  complete enlarged physical law, zero extension, #619 fallback, kernels,
  resonance, charged/image sectors, cyclic warning, and no-gate/no-score
  conclusion.
