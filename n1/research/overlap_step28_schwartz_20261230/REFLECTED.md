# A reflected clover pair with a quantitative lower bound

[Current coordinates](CURRENTS.md) · [Free kernel](REFERENCE.md) · [Breaking](BREAKING.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

This addresses the argument immediately before the equation rows in
[Step 25, lines 609–633](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/391dec4e50f14597f981812e0fc038c269f79af5/paper/details.tex#L609-L633).
All names below are in `ChargeLimit.FreeGram`. The two main results have
different scopes.

* [`reference`](ChargeLimit/FreeGramReference.lean) constructs one smooth
  test with an explicit lower bound on **every** complex input row at
  every positive dilation. This theorem is unconditional for the free
  kernels defined below.
* [`calibrated`](ChargeLimit/FreeGramResult.lean) transfers the signal to
  the actual signed clover integral under stated comparison and column
  estimates. It chooses one separated profile before quantifying over
  source decompositions. The source identity and deletion bounds imply
  the claimed estimate on the opposite-charge coefficient. The physical
  estimates are still required.

## The 24-dimensional free matrix

Write $a=(d,\alpha)$ and $b=(e,\beta)$, where $d=(k,l)$ and $e=(i,j)$
are increasing index pairs in $\{0,1,2,3\}$. The spin index ranges over
the same four values and time is coordinate 3. For $x=y-p$ use the
[Dirac and curvature kernels](REFERENCE.md) $D$ and $B$ and put

\[
 K_{(d,t),b}(x)=-B_{ij;kl}(x)\,(D(x)C)_{\beta t},
 \qquad c_d=\prod_{u\in d}\begin{cases}-i & u=3,\\1&u\ne3.\end{cases}
\]

This fixes the overall sign in the free comparison. In particular the
$t=1$ slice is the negative of `Born.freePair`, by
[`convention`](ChargeLimit/FreeGramPair.lean). The common color and
propagator constants are factored out. Any identification with a
different convention must include these factors and the sign.

For a two-point table $A$ define the linear operation
\[
 {\cal J}(A)_{ab}=\sum_t -(C\gamma_3)_{t\alpha}\,
                       A_{(d,t),b}/(c_dc_e).
\]
[`os_entry` and `os_test`](ChargeLimit/FreeGramWords.lean) identify it
with the one-letter reflection recursion and its quadratic reading
for any ordered data. The full field sum reduces to these four terms.
For $A=K(x)$, using $C^2=-1$, this is
\[
 G_{ab}(x)=-\frac{B_{ij;kl}(x)}{c_dc_e}
                         (D(x)\gamma_3)_{\beta\alpha}.
\]
The clocks are essential on the electric components.

At $x=-e_3$, $D\gamma_3=-1$. The exterior-square expression for $B$
uses the diagonal reflection with entries $s_i=1-2\delta_{i3}$.
For increasing pairs its crossed minor vanishes and
$s_ks_l=c_d^2$. Hence [`axis`](ChargeLimit/FreeGramDiag.lean) gives
$G(-e_3)=2I_{24}$. For $\theta$ reversing time,
[`order`](ChargeLimit/FreeGramOrder.lean) proves
$G(-\theta x)=G(x)^*$. The
[spin computation](ChargeLimit/FreeGramSpin.lean) uses the actual
Euclidean matrices. The curvature transforms by the product of the
four $s$ factors, canceled by conjugating the clocks.

## One bump for every row

Let $g\ge0$ be a real smooth compactly supported negative-time test,
$\int g=1$. Write $\widetilde g(p)=\overline{g(\theta p)}$ and
$g_r(y)=g(y/r)$. Define
\[
 A_g=\iint \widetilde g(p)g(y)K(y-p)\,dp\,dy,\qquad
 H_g={\cal J}(A_g).
\]
The integrals are absolutely convergent because the compact supports
are separated. [`recover`](ChargeLimit/FreeGramBare.lean) passes
$\mathcal J$ inside the integral. The measure-preserving substitution
$(p,y)\mapsto(\theta y,\theta p)$ proves
[hermiticity](ChargeLimit/FreeGramHermitian.lean).

For every $\varepsilon>0$, [`near`](ChargeLimit/FreeGramNear.lean)
chooses such a test on a small closed ball about $-e_3/2$. By continuity
away from zero and finiteness of the label set, all 576 entries of $G$
are within $\varepsilon$ of $2I$ throughout the resulting product
support. [`estimate`](ChargeLimit/FreeGramSmear.lean) gives the same
bound after smearing. For $\varepsilon=1/24$ one has
\[
 \left|v^*(H_g-2I)v\right|\le
 \frac1{48}\sum_{a,b}(|v_a|^2+|v_b|^2)=\|v\|_2^2.
\]
The [error estimate](ChargeLimit/FreeGramBound.lean) is valid for
arbitrary complex matrices obeying the entry bound, even before
proving hermiticity. The bare matrix is
[also invertible](ChargeLimit/FreeGramIsometry.lean).
Since $K$ is homogeneous of degree $-7$ and the volume contributes
$r^8$, [`scaling`](ChargeLimit/FreeGramDilation.lean) gives
$H_{g_r}=rH_g$. Thus $H_{g_r}\ge rI$ for all $r>0$.

For a spin row $u$ put
\[
 W_u(d,t)=2(u\gamma_k\gamma_l)_t,\qquad
 v_u(d,t)=c_d W_u(d,t).
\]
The 2 counts both orientations of each clover. The six gamma products
are unitary. [`vector_energy`](ChargeLimit/FreeGramGamma.lean) gives
$\|v_u\|_2^2=24\|u\|_2^2$. The real reflected value
$v_u^*H_{g_r}v_u$ is at least $24r\|u\|_2^2$.

For comparison with a signed table one can instead choose the bump
with tolerance $1/48$. If every entry of $zA$ is within $1/48$ of
$A_g$, the same argument gives
$\operatorname{Re}v_u^*{\cal J}(zA)v_u\ge24\|u\|_2^2$ and $zA$ is
invertible. Indeed $\mathcal J$ is a row permutation with unit phases
on the entries. See [`Within.lower`](ChargeLimit/FreeGramStability.lean).
The theorem does not assert finite-cutoff reflection positivity.

## Which columns occur on the signed lattice?

Let $X(x)$ be the [actual 24 clover coordinates](CLOVER.md). Use
$\Gamma_\alpha(x)=W_{e_\alpha}X(x)$. With the orientation convention
above, [`site_trace`](ChargeLimit/FreeGramSite.lean) proves the
identity $\sum_t(\gamma_\mu)_{\alpha t}T_{\mu t}=\Gamma_\alpha$
for each fixed $\mu$. Summing over $\mu$ gives $4\Gamma_\alpha$.

Let $p(\alpha)=(3,2,1,0)_\alpha$ and
$\rho_\alpha=(-1,1,1,-1)_\alpha$. Write
$W_\alpha=W_{e_\alpha}$. The reflected Euclidean coefficient row is
\[
 W'_\alpha(d,t)=
  \sum_s \overline{v_{e_\alpha}(d,s)}
          ( - C\gamma_3)_{ts}/c_d
  =\rho_\alpha W_{p(\alpha)}(d,t).
\]
Here $-C\gamma_3=\gamma_1$. The
[intertwining calculation](ChargeLimit/FreeGramMate.lean) and
[`mirror_unit`](ChargeLimit/FreeGramMirror.lean) prove this formula.
For a table $A$ write
$T_\alpha(A)=\sum_{a,b} W'_\alpha(a) A_{ab} W_\alpha(b)$.
[`adj_form`](ChargeLimit/FreeGramAdj.lean) identifies this with
$v_{e_\alpha}^*{\cal J}(A)v_{e_\alpha}$.

On the grid of periods and cutoffs let $Z^c$ commute with the six
specified quarter turns and let $t_\pm$ denote its two `scaleT`
values. Use $c$ for the chirality of $\alpha$ and $\bar c$ for the
opposite chirality. [`normalize` and `mirror_normalize`](ChargeLimit/FreeGramTrace.lean)
give
\[
 W_\alpha Z^c=t_{\bar c} W_\alpha,\qquad
 W'_\alpha Z^c=t_c W'_\alpha .
\]
There is no need to identify the two eigenvalues. The external
single-plaquette matrix of the construction stays unchanged.

For a test $f$, `Flow.measured` is the signed two-point table of
\[
 a^4\sum_x\widetilde f(X_a(x)) Z^c X(x),\qquad
 a^4\sum_y f(X_a(y)) Z^c X(y),
\]
where $X_a(x)$ denotes `Paper.position`. The measure and denominator
are exactly those of `Paper.expectation`. [`test_pair`](ChargeLimit/FreeGramProduct.lean)
passes the row sums through this integral using smoothness and the
article's integrability theorem. Let $w=h_Nt_N$ and $w'$ be the two
nonzero slot weights, and define
\[
 R=w^{-1}\sum_y f(X_a(y))\Gamma_\alpha(y),\qquad
 R'=(w')^{-1}\sum_x \widetilde f(X_a(x))\rho_\alpha
                            \Gamma_{p(\alpha)}(x).
\]
[`compare_eq`](ChargeLimit/FreeGramCompare.lean) proves the exact
identity
\[
 T_\alpha(A_{d,N}(f))=(a^4t_c w')(a^4t_{\bar c} w)\,
                             \omega_{d,N}(R'R).
\]
By [`swap`](ChargeLimit/FreeGramSwap.lean),
$\omega_{d,N}(RR')=-\omega_{d,N}(R'R)$. Each factor lies in the
linear image of the generating space of the exterior algebra. This
explains the order change when the source is written first.

## Fixed test before source splitting

For the $1/24$ bump use the single scalar window
\[
 |z T_\alpha(A_{d,N}(f))-T_\alpha(A_g)|\le 12
\]
eventually in the iterated filter. This means all sufficiently large
outer indices and then all sufficiently large inner indices, with
the inner threshold allowed to depend on the outer index.
[`Close.signal`](ChargeLimit/FreeGramGrowth.lean) proves $z\ne0$ and
$|T_\alpha(A_{d,N}(f))|\ge12/|z|$. A signed reading suffices.

Here is one sufficient way to obtain that window.

1. At each fixed $r_n>0$ compare the finite pair on $f=g_{r_n}$ to
   an ordered two-point table, taking the cutoff limit and then the
   period limit. The limits may be different at different radii.
2. As $r_n\to0$ send a scalar multiple $z_n$ of that limiting reading
   to $T_\alpha(A_g)$. The factor may include the inverse power of the
   radius and a running normalization. It is fixed before taking either
   lattice limit.
3. [`Matched.fixed`](ChargeLimit/FreeGramMatched.lean) gives a fixed
   radius below any prescribed positive distance with the desired
   signal. The two error allowances of 6 are for the short-distance
   step and the nested comparison respectively.

One can supply just the active entries to each comparison, by
[`Entries.matched`](ChargeLimit/FreeGramEntries.lean). For a fixed spin
component [`reads_iff`](ChargeLimit/FreeGramPorts.lean) reduces them
to $6\times6$ pairs. Each gamma row has one nonzero entry. The
indices used at the two ends are explicit in `route` and `port`.
This condition involves two clover insertions. The earlier
[one-clover calibration](CLOVER.md) on its own does not supply it.

## The powers and the remaining physical estimates

Put $M=a_0/a>0$. The [column hypothesis](ChargeLimit/FreeGramFlow.lean)
bounds the two absolute prefactors by $C M^{-1/2+2\delta}$.
A [sufficient operator estimate](ChargeLimit/FreeGramControl.lean) is
\[
 \max(|w|,|w'|)\,\|Z^c\|_{2\to2}\le C_0 M^{7/2+2\delta}.
\]
Indeed [`scaleT_norm`](ChargeLimit/FreeGramNorm.lean) proves
$|t_c|\le\|Z^c\|$ from the intertwiner identity and a nonzero packed
current matrix. Use $C=a_0^4 C_0$. The proof allows period-dependent
constants. Invertibility of $Z^c$ is unnecessary for this implication.

If the signal lower bound is $\kappa>0$, then
\[
 |\omega(RR')|\ge(\kappa/C^2)M^{1-4\delta}.
\]
For a source $B$ and remainder $G'$ evaluated **on this same lattice**,
suppose $B-G'=yR$ and the two products with $R'$ are integrable
against the signed density. [`Split.scalar`](ChargeLimit/FreeGramSplit.lean)
proves the corresponding scalar identity including the sign from
the ordering. If
\[
 |\omega(BR')|+|\omega(G'R')|\le K M^{-1+2\epsilon},
\]
then [`upper_power`](ChargeLimit/FreeGramPower.lean) gives
\[
 |y|\le (KC^2/\kappa)M^{-2+4\delta+2\epsilon}.
\]
[`calibrated`](ChargeLimit/FreeGramResult.lean) combines these steps
and [`threshold`](ChargeLimit/FreeGramThreshold.lean) synchronizes
the result with any [tracked selection](THRESHOLD.md) on the same
grid. For an arbitrarily small $\eta>0$, subtract $\eta$ from the
lower exponent and add $\eta$ to the upper exponent to absorb
the period-dependent constants. For any fixed
$q<2-4\delta-2\epsilon$, $M^q|y|$ tends to zero on that selection.

The open inputs are the physical column and slot controls, the
marked comparison or fixed scalar window, and the source splitting
and separated deletion estimate for the actual fine-link variation.
The opposite-channel calculation does not by itself prove the
charge $-1$ transport or the full separated Ward estimate.
