# Chiral quartet count for unrestricted overlap normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C18 at B08.5. Li Botao, human operator. OpenAI Codex,
16 December 2026. Input main
`f2759e34cc432ce4a0492dd0ae0aea8f9ba7b993`.

This note sharpens the comparator-free criterion of
[`overlap_fine_gap_mark_dec16.md`](overlap_fine_gap_mark_dec16.md).
It uses the exact adjoint chiral quartet structure before any blocking. It
does not estimate the remaining interacting expectation and requests no
score change.

## 1. Exact quartet count

Keep the complete massless thermal adjoint half-overlap operator `D=D(U)`,
the physical antiperiodic temporal seam, and the unrestricted terminal top
law `mu_c`. The exact mass polynomial in
[`overlap_fine_susceptibility_dec14.md`](overlap_fine_susceptibility_dec14.md)
and [`overlap_weighted_marks_dec16.md`](overlap_weighted_marks_dec16.md)
is

$$
 \operatorname{Pf}(C[D+u(1-D)])
 =\prod_{l=1}^{3V}\big[v_l+u^2(1-v_l)\big],                    \tag{1}
$$

where each squared singular value `v_l` in `0<v_l<1` occurs once per chiral
adjoint quartet, hence on four complex dimensions. On the present
`N=32c`, `c>=3` family, fix `0<a<96`; then `a^2/N^2<1`, and

$$
 \operatorname{rank}1_{\{0<D^*D<a^2/N^2\}}
 =4\,\#\{l:0<v_l<a^2/N^2\}.                                  \tag{2}
$$

Define the two-list mark

$$
 {\cal Q}_a(U)=1_{\{\ker D\ne0\}}
 +{1\over4}\operatorname{rank}1_{\{0<D^*D<a^2/N^2\}}.        \tag{3}
$$

By (2), `Q_a` is a nonnegative integer. The first list records the whole
kernel event once; the second records every nonzero low quartet once. In
particular,

$$
 \{{\cal Q}_a=0\}=\{\ker D=0,\ \sigma_{\min}(D)\ge a/N\}.     \tag{4}
$$

No physical mode is omitted: the factor `1/4` is exactly the proved common
complex multiplicity, rather than a restriction of the operator or its
gauge law.

## 2. Improved sufficient supplier

Since `Q_a` is integer-valued, Markov's inequality gives

$$
 \Pr_{\mu_c}\{{\cal Q}_a=0\}\ge1-E_{\mu_c}{\cal Q}_a.         \tag{5}
$$

Equivalently, writing the expectation as the two physical lists,

$$
 E_{\mu_c}{\cal Q}_a=
 \Pr_{\mu_c}\{\ker D\ne0\}
 +E_{\mu_c}\#\{l:0<v_l<a^2/N^2\}.                            \tag{6}
$$

On the event (4), the exact terminal normal form

$$
 A_c=(1+i x_cQ_c\operatorname{Im}(D^{-1})Q_c^*)^{-1},\qquad
 x_c={64\over N+32},\qquad Q_cQ_c^*=1,
$$

obeys

$$
 x_c\|Q_c\operatorname{Im}(D^{-1})Q_c^*\|_{\rm op}<64/a.
$$

Thus the argument of the preceding fine-gap note proves the sharpened
criterion

$$
 \boxed{\quad
 \Pr_{\mu_c}\{\ker D\ne0\}
 +E_{\mu_c}\#\{l:0<v_l<a^2/N^2\}\le1-\epsilon
 \quad\Longrightarrow\quad
 \Pr_{\mu_c}\!\left\{\sigma_{\min}(A_c)\ge
 {1\over\sqrt{1+(64/a)^2}}\right\}\ge\epsilon .\quad}        \tag{7}
$$

Consequently,

$$
 {Z_c\over Z_0}\le
 \left({1+(64/a)^2\over\epsilon}\right)^{3\cdot32^4}.       \tag{8}
$$

For the raw-rank mark `M_a` of the preceding note,

$$
 {\cal Q}_a=1_{\{\ker D\ne0\}}+k,\qquad
 {\cal M}_a=1_{\{\ker D\ne0\}}+4k,                          \tag{9}
$$

when `k` nonzero low quartets occur. Hence (7) is pointwise no stronger
than the old mean hypothesis and is strictly weaker whenever a positive
low quartet occurs. For example, a law with probability `3/10` of exactly
one nonzero low quartet and probability `7/10` of no mark has
`E Q_a=3/10`, while `E M_a=6/5`; (7) supplies `epsilon=7/10`, whereas the
old raw-rank condition supplies none.

## 3. Obstruction tests and interfaces

* **Thermal resonance.** A resonant exact kernel gives the first term of
  (3) equal to one, independently of its multiplicity. It cannot be hidden
  by the quartet division. Generic spatial torons that lift the kernel are
  charged only when their actual positive quartet lies below `a/N`.
* **Accidental kernels.** The first term of (3) includes charge-zero
  accidental kernels as well as topological kernels. The exact relation
  `dim ker D=4h` is not used to dilute their event.
* **Charged-sector saturation.** Every positive low quartet is retained
  once, including all four complex modes in its exact symmetry
  multiplicity. Coincident distinct quartet labels, including image
  multiplicities, remain separately counted. The kernel list is deliberately an
  event because the normalization target needs invertibility, not a moment
  of topological charge.

The remaining unconditional target is now exactly the two-list estimate in
the left side of (7), under the actual unrestricted top law. It may be
supplied by a topological/accidental-kernel probability bound plus a
microscopic quartet Wegner count. Existing one- and two-loop pressure
estimates are extensive and do not imply either term. A perturbative proof
must retain a bounded remainder at scale `a/N` on the coupled trajectory;
the `beta^{-3/50}` translated gain alone cannot exclude one quartet.

The accompanying exact checker enumerates kernel and positive-quartet
states, verifies the arithmetic consequences (3)--(9) given the quartet
theorem (2), checks the probability inequality for rational laws, and
exhibits the strict factor-four improvement. No interacting
expectation, C14--C18 gate, or canonical score increase is claimed.

