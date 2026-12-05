# Distinct internal AI review of the fixed-floor compensation hierarchy

Issue #305; adjoint overlap C14 supplier. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
Proof author: `/root/vacuum_margin`; ultraviolet-window subsection: `/root`.
This is a separately tasked internal AI review, not external human refereeing
or formal verification. Input main:
`5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.

## Exact reviewed files

| File | SHA-256 |
|---|---|
| [fixed_floor_compensation_hierarchy.md](fixed_floor_compensation_hierarchy.md) | `db0d11ef6884a400aa8e898d501f7d6c92ba1d8aa26c09bafd63b5bfd918fe03` |
| [check_fixed_floor_compensation.py](check_fixed_floor_compensation.py) | `46852d3e55f4204c0db484a7e9cfcb5573a02d9bba4075f1d3352c69c458cf16` |

## Analytic checks

**Order comparison.** I derived the exponential-maximum representation
from the finite binomial sum in the logarithm integral. Its normalization
is exactly `c_k=exp(-gamma_E-E log M_k)`. Differentiating the displayed
quantile with respect to `log k` gives equation (7), with the positive
sign written there. The series for its denominator has positive first
derivative and negative second derivative, and vanishes at zero. This
makes the difference of quantiles decrease with the quantile parameter.
After centering it has one crossing; the supporting-line argument then
has the correct direction for convex expectations. The integrand in (6)
has strictly positive second derivative. It follows that the fixed-floor
scalar strictly decreases at every `0<u<1`. This argument concerns an
auxiliary one-variable probability only and never replaces the gauge law.

**The floor.** The perspective derivative is
`(x/c_k)^2 f_k''/u^3`, with no missing affine factor. The large-argument
constant term of `f_k` is `c_k` times the harmonic sum, using the exact
identity for the sum of binomial weights divided by their indices.
Therefore the derivative at zero is precisely the expression in (9).
Jensen's inequality gives its stated positive lower bound on `N>=96`.
Convexity then proves `g_k>=x`; the previous sharp derivative bound
gives `g_k<=u+x(1-u)`. These facts independently justify keeping the
order-three source constant while decreasing its comparison numerator.

**Limit and variance.** I checked the three ranges used in (13):
`M_k>=log(k)/2`, `1<=M_k<log(k)/2`, and `M_k<1`. For the first range
the upper and lower centered tails give second moments at most `2` and
`2/e`, hence the coefficient `8(1+e^{-1})/(log k)^2`. For the remaining
ranges, the combined constant part is at most
`2(log log k)^2 exp(-sqrt k)`, and the integral of the squared logarithm
against the density bound contributes `4/k^2`. This bounds the squared
deviation from `log log k`, and therefore also bounds the variance.
The one-Lipschitz integrand proves the limiting scalar. Its second
derivative is at most `1/e`, which proves the finite-order logarithmic
error `Var(log M_k)/(2e)`. The full determinant multiplies this by exactly
`12N^4/4=3N^4`. The manuscript explicitly keeps this cutoff factor.

**Original sources and singular fields.** The matrix comparison uses
`g_k(D^*D)>=D^*D` and `g_k(D^*D)>=x`, acting on the entire fine space.
The original terminal perturbation retains rank `r`; normality gives
the first contraction, and its second summand is bounded by
`1/(bc_b sqrt(x))`. Restoring the Pfaffian square root and original
contact gives (11), followed by the complete complementary-Pfaffian
bound (12). No zero mode is deleted: its comparison factor remains
exactly `x`, at every finite order and in the limit. The Gram factor for
arbitrary original row tests is unchanged. The higher orders outside
the stated mass interval are explicitly auxiliary scalar functions,
not a newly claimed physical mass trajectory.

**Ultraviolet window.** In (14), a squared singular value `u` has lower
integration endpoint `(8 exp(-gamma_E)/3)N^2 u/(1-u)`. The inequalities
`u/(1-u)>=u` and `integral_A^infinity exp(-t)dt/t<=exp(-A)/A`, together
with the full dimension `12N^4`, give (16). At the threshold in (17),
the endpoint exceeds `8 log N`; hence its total contribution is at
most `3/(8N^4 log N)`. The special value `u=1` contributes zero.
This estimates terms of the full determinant, without restricting its
field content or the original gauge domain.

**Integration.** Dominated convergence is applied at each fixed cutoff,
where the original compact gauge measure is finite and `0<G_k<=1`.
The same-field product is formed before that integration. The strict
improvement holds on a positive-weight open neighborhood of thermal
identity links. No uniform passage in the fine cutoff is asserted.

## Independent finite replay

I ran the following command on the reviewed bytes; it exited with code zero:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_fixed_floor_compensation.py
```

It reported 8 harmonic/binomial identities, 4 exact polynomial checks
for adjacent orders at all nonnegative arguments, 168 rational scalar
grid entries, 12,288 even source words in complete twelve-coordinate
Majorana fixtures, and 30 source-compensation order comparisons.
The fixtures retain the original four spin and three color coordinates;
their one-cell sizes are disclosed. Their source inequalities are
absolute-value tests, so the explicit charge-orientation factor in the
fixture does not assert an even-volume physical realization. These are
finite algebra checks, not a computation of the unrestricted gauge integral.

## Decision and remaining acceptance

**Accept the stated bounded theorem at these hashes.** It supplies a
strictly smaller positive same-field numerator, an all-order proof with
the original source constant, and the stated limiting ultraviolet bound.
It does not establish a cutoff-uniform upper bound for
`integral G_infinity dmu_beta/Z_0`, the required physical source norm,
or actual next-input membership. C14 and C15 remain open. No scientific
gate, score, regulator prescription or canonical ledger change is accepted
by this review.

Signed: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
