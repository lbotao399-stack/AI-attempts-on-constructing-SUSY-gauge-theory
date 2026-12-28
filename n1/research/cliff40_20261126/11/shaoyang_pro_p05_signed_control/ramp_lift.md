# A smaller positive comparison for the full original source norm

Task: C14, P05; original unblocked thermal Wilson–Majorana regulator.
Human operator: Guo Shaoyang. Derivation: ChatGPT GPT-6 Astra Pro,
delegated agent `/root/denominator`. This is a bounded contribution, with
independent review left to the integrating agent. No score or ownership change.

The input is the complete original comparison in
`n1/research/team_20261124/c14/negative_mass_spectrum/{README.md,reduction.md}`
and the scalar Green estimate in
`n1/research/stage41_physical_20261125/sources/complete_canonical_curvature_bound.md`,
read at PR246 head `e5bb30e5900fd62b7ee42264d974b0359404d75d`.
Those files already prove a source bound with a spatial low-mode projection
at threshold `1024(t+128/V)`. The mass-reflection bound and its finite
first-order cancellation are also existing results; neither is claimed here.

## 1. New quantitative statement

Use every original compact link, the original Wilson gauge weight, all twelve
Majorana coordinates per site, periodic space and antiperiodic time on the
`N^4` torus, `N >= 3`. Put `V=N^4`, `m=-t`, `0 <= t <= 1/2592` and

\[
 \epsilon=8/V,\qquad u=t+\epsilon,\qquad
 B(U)=2\big(u-W_{\rm sp}(U)/3\big)_+ .                 \tag{1}
\]

Here the positive part is spectral calculus on **each separate time slice**;
the result is extended by the identity on spin. It changes only an auxiliary
positive comparison, not the original fermion matrix, gauge action, source
radius, or physical denominator. Write

\[
 D=D_W(-t),\quad D_*=D+B,\quad H_*=\operatorname{Re}D_*,\quad
 p_*=\operatorname{Pf}(CD_*)
\]

in the inherited oriented normalization, and `Z_* = integral p_* d gamma`,
`Z = integral p d gamma`, with the **same original positive gauge weight**
`d gamma` in both integrals. Then `p_* > 0` on every field and

\[
 Z\ge e^{-E_N(t)} Z_*>0,\qquad
 {\int M_{1/2}\,d\gamma\over Z}\le e^{E_N(t)},           \tag{2}
\]

where `M_(1/2)=max_I 2^(-|I|)|p_I|` includes the vacuum, all zero-mode
strata, and the fully saturated coefficient, and

\[
 E_N(t)= {24e^{3/2}\over5(1-t)}Nu
           \left(1+N\sqrt{3\pi u/20}\right)^3 .         \tag{3}
\]

Consequently the original negative-sector mass satisfies

\[
 {\int(-p)_+\,d\gamma\over Z}\le {e^{E_N(t)}-1\over2},\qquad
 \mu_{\rm abs}(p<0)\le {1-e^{-E_N(t)}\over2}.           \tag{4}
\]

The equivalent full-polynomial statement uses the unchanged canonical
weight `h=2` and all original external radii:
`|| <Q>_(-t) ||_rho <= exp(E_N(t)) ||Q||_(2,rho)`.
Gauge-dependent coefficients may jointly depend on the whole history. Actual
transport rows and contact coefficients remain in the original polynomial
norm; no uniform bound on a repeated physical source dictionary is inferred.

This is an all-field, finite-regulator **integrated** bound. Its constants
are explicit. It is valid at any mass in the stated window, including an
independently certified tuned mass there, but it neither identifies that
mass nor substitutes the fixed-terminal conditional law for this original
thermal integral.

## 2. An improved scalar Green bound

For every `N >= 3`, let `w(p)=2 sum_mu sin^2(p_mu/2)` on the periodic scalar
`N^4` momentum grid. The new elementary bound is

\[
 G_N={1\over N^4}\sum_{p\ne0}{1\over w(p)}\le {3\over4}.
                                                               \tag{5}
\]

For centered integer representatives, `w(p) >= 8 |n|^2/N^2`. Set
`H=floor(N/2)`. Overcount a nonzero integer vector by selecting a coordinate
of maximum modulus `j`; there are eight signed choices. For
`I_k=integral_[0,1]^k (1+|x|^2)^(-1) dx`, coordinatewise monotonicity gives

\[
 \sum_{q\in[-j,j]^3}{1\over j^2+|q|^2}
 \le j^{-2}+6I_1j^{-1}+12I_2+8jI_3.
\]

Indeed, in each coordinate a decreasing even summand is bounded by its
value at zero plus twice its integral from zero to `j`; expand the three
operators. Summing shells and using `N >= 2H` yields

\[
 G_N\le I_3(1+H^{-1})+3I_2H^{-1}
            +{3I_1\over2H^2}\sum_{j=1}^Hj^{-1}
            +{1\over4H^2}\sum_{j=1}^Hj^{-2}.             \tag{6}
\]

Convexity of `x -> (1+x)^(-1)` gives
`I_k <= integral_0^1 (1+k x^2)^(-1) dx`. Thus
`I_1 < 4/5`, `I_2 < pi/(3 sqrt(2)) < 3/4`, and
`I_3 <= pi/(3 sqrt(3)) < 61/100`. The middle strict inequality uses
`arctan(sqrt(2)) < pi/3`. The rational comparisons follow already from
`pi < 22/7`. Also `sum j^(-2) < 2`. The resulting upper bound is

\[
 {61\over100}(1+H^{-1})+{9\over4H}
       +{6\over5H^2}\sum_{j=1}^Hj^{-1}+{1\over2H^2}.     \tag{7}
\]

It decreases for integer `H >= 1`: each displayed positive term decreases,
including the harmonic sum divided by `H^2`. At `H=25` it is strictly less
than `3/4`, as checked by the exact rational verifier. This proves (5) for
`N >= 50` by an analytic bound, without numerical extrapolation.

For the remaining **finite** set `3 <= N <= 49`, form the integer polynomial

\[
 \left(\sum_{j=0}^{N-1}z^{\min(j,N-j)^2}\right)^4
       =\sum_{s\ge0}c_s z^s .
\]

The rational certificate checks `sum_(s>0) c_s/s <= 6N^2` for every one of
those 47 integers. This proves the remaining instances of (5), since their
sine lower bound is `G_N <= sum c_s/s /(8N^2)`. The verifier performs only
integer polynomial multiplication and exact rational comparisons. No
floating-point trigonometry enters this certificate.

## 3. Positivity and the unchanged source radius

For every nonnegative spatial eigenvalue `w`, the ramp in (1) gives

\[
 w-t+2(u-w/3)_+\ge {2w\over3}+\epsilon,\qquad
 2(w-t)+2(u-w/3)_+\ge {4w\over3}+2\epsilon.
\]

Adding the positive temporal Wilson form proves, without commutation of
the spatial and temporal shifts,

\[
 H_*\succeq W_{\rm tm}+{2\over3}W_{\rm sp}+\epsilon I
       \succeq {2\over3}W+\epsilon I,
 \qquad 2H_*-B\succeq0 .                                \tag{8}
\]

The ramp is real, symmetric, spin scalar and gauge covariant. Hence the
original charge antisymmetry and gamma-five Hermiticity remain valid for
`D_*`. Its strict accretivity fixes its positive Pfaffian orientation by
the same homotopy as the inherited comparison theorem.

The inherited exact contraction/cofactor argument applies to any such
`B >= 0`, `B <= 2H_*`. For `2k` original rows `R_j`, it gives

\[
 |p_R|\le p_*3^k\prod_{j=1}^{2k}\|R_jH_*^{-1/2}\|_2.     \tag{9}
\]

For clarity, the argument uses
`J_z=I-z B^(1/2) D_*^(-1) B^(1/2)`, `0 <= z <= 1`, which is a
contraction by (8). Its charge form is skew and its singular values occur
in pairs. The product of the full vacuum Pfaffian and an insertion
covariance cancels the selected inverse pairs in the bound. Complementary
Pfaffians are polynomials in `z`, so (9) extends through every singular
physical `D_*-zB`. Only the auxiliary matrix is inverted in the final
bound; no kernel or saturated source is deleted. This imports the existing
full-degree lemma, not a new inverse formula at a physical zero.

The covariant heat-kernel diagonal majorant and (5),(8) now imply for every
unit canonical row `e`

\[
 \|eH_*^{-1/2}\|_2^2
 \le {3\over2}G_N+{1\over V\epsilon}
 \le {9\over8}+{1\over8}={5\over4}.                    \tag{10}
\]

The periodic scalar zero mode is retained as the last `1/8` term; the
original antiperiodic spin seam is retained before the heat-kernel norm
bound. Equations (9),(10) give
`2^(-2k)|p_I| <= (15/16)^k p_* <= p_*` at every degree. Thus
`M_(1/2) <= p_*` on every original field, including exact zeros and full
saturation. Summing the absolute polynomial coefficients before taking
the gauge supremum gives the claimed complete canonical source bound.

## 4. The actual thermal comparison and its Riesz cost

On a slice, the original canonical positive matrix is
`b=1-t+W_sp` on `6N^3` one-particle modes. The auxiliary kernel shifts it
to `b+B` while keeping the actual pairing factors, Wilson spatial gauge
weight, and time transfer unchanged. Because `b` and `B` commute, the
occupation-sector ratio of the middle Fock factors is the product of
`1+B_j/b_j` over the unoccupied modes. Its largest value is the complete
product, so its logarithm is at most

\[
 \sum_j\log(1+B_j/b_j)
 \le {2\over1-t}\operatorname{Tr}(u-W_{\rm sp}/3)_+ .    \tag{11}
\]

For any `s>0`, `(u-x)_+ <= exp(su-1) exp(-sx)/s`. The unitary path expansion
of the covariant heat kernel and the elementary Gaussian sum give

\[
 \operatorname{Tr}e^{-sW_{\rm sp}/3}
 \le6\left(1+N\sqrt{3\pi/(8s)}\right)^3.
\]

The factor six is the complete two canonical spin components and three
adjoint colors. With `s=5/(2u)`, (11) is bounded by `E_N(t)/N`, with (3).
The same gauge-convolution congruence preserves the slice Fock order;
restriction to the unchanged physical Gauss-law Hilbert space preserves
it too. Min–max orders the eigenvalues of the two positive compact
transfers. Taking their scalar `N`th powers and summing proves
`Z <= Z_* <= exp(E_N(t)) Z`. No claim that noncommuting operator powers
preserve order is used. This proves (2). Equations (4) follow from
`Z_abs-Z=2 integral(-p)_+ d gamma` and `Z_abs <= Z_*`.

## 5. What improves, and the remaining estimate

There is also an explicit optimization without changing the source radius.
Choose `9/16 < a < 1` and `c0 > 0` with

\[
 {3\over4a}+{1\over c_0}\le {4\over3},\qquad
 \epsilon=c_0/V,\quad u=t+\epsilon,\quad
 B=2\big(u-(1-a)W_{\rm sp}\big)_+ .                     \tag{12}
\]

The identical proof gives `H_* >= aW+epsilon`, and replaces (3) by

\[
 E_N(t;a,c_0)= {24e^{3/2}\over5(1-t)}Nu
      \left(1+N\sqrt{\pi u/[20(1-a)]}\right)^3.          \tag{13}
\]

For example, `a=4/7,c0=49` has strict per-pair canonical cost
`3135/3136`, and `a=3/5,c0=13` has cost `207/208`. The source and sign
ratios may use the infimum over these admitted explicit budgets. A
denominator comparison must keep the particular `Z_*` associated with
its chosen pair `(a,c0)`; auxiliary reference partitions cannot be mixed.
The simple stated pair `a=2/3,c0=8` has the wider source margin `15/16`.

The exact pressure expression also obeys

\[
 E_N(t)\le {96e^{3/2}\over5(1-t)}
       \left[Nu+(3\pi/20)^{3/2}Vu^{5/2}\right].          \tag{14}
\]

The original projection estimate used `u_old=t+128/V`, and bulk coefficient
`48e(128 pi)^(3/2)/(1-t)`. Our expanded bound has bulk coefficient
`96e^(3/2)(3 pi/20)^(3/2)/(5(1-t))`; their ratio is exactly
`(5/(2 sqrt(e)))(2560/3)^(3/2)`, over 37,000. The unexpanded bound (3)
has a further factor four improvement in its bulk leading term. This
comparison concerns explicit proof constants and the smaller regulator
shift `8/V`; it is not a measured improvement in the physical average sign.

The volume exponent still contains `Vt^(5/2)`. On an admitted trajectory
with `t` of order `g^2` and `g^2` of order `1/log N`, this upper bound grows
like `N^4/(log N)^(5/2)` and supplies no volume-independent C14 conclusion.
The existing worst-background and worst-occupation obstruction to this
style of spatial lift remains relevant. A useful next input must exploit
the actual joint distribution of the low spatial spectrum and occupation
response, or an auxiliary comparison that avoids paying for sign-safe flat
low modes. The N=432 negative field is compatible with this theorem; its
pointwise sign is not converted into a probability or a thermodynamic claim.

To use the exact identity of PR246 with the positive reference `p_*`, put
`a=E_* |p|/p_*`, `b=2E_* (-p)_+/p_*`, and
`s=E_* (M_(1/2)-|p|)/p_*`. The new certified inputs are directly
`a-b >= exp(-E_N(t))` and `a+s <= 1`. This supplies (2) even when separate
coarse bounds on `a` and `b` would fail the sufficient test `a0>b0`.
It concerns the original thermal integral. No conditional-history version
or identification with the physical Ward root is asserted.

## Verification

Run `python3 -I -B verify_ramp_lift.py` in this directory. It checks the
47 exact Green certificates, rational shell constants, the source budget,
ramp inequalities, noncommuting positive spatial/temporal forms, all
occupation subsets of a small Fock control, and complementary Pfaffians
including a negative body, a zero body and saturation. The latter matrix
controls are algebraic controls, not samples from the physical gauge law.
The analytic arguments above establish the all-regulator statement within
the explicitly stated domain.
