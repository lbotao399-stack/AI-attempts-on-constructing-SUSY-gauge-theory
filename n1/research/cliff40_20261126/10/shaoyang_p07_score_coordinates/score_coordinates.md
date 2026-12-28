# Exact source-weighted coordinates for the two-score sum

Research calculation by OpenAI ChatGPT GPT-6 Astra Pro, separate agent
`/root/score_algebra`, under operator Shaoyang Guo. This is an author-side
calculation, not an independent review. Input: PR #249 at
`2a303587ee6011021006905c0d2c222cb59a3f65`, especially its README and
`source_endpoint_bound.md`; actual ordered-score identity in
`n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md`
at main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## 1. Domain and the minimal representative

Keep exactly the positive-body actual tagged law of #249:

\[
 d\mu_V=\rho_k f_k\,\mathrm{likelihood}\,
        \mathrm{noise}_\beta(\mathrm{prediction},V)\,dU,
 \quad Z=\rho_{k-1}(V)>0,\quad d\nu=d\mu_V/Z.
\]

All tag sums, the physical Pfaffian factor, all rough fields, and the
thermal boundary condition remain inside this measure. A fixed rough event
`E` is measurable in `(U,t)` and is not differentiated. A physical source
coefficient `F` can be any integrable coefficient in the unchanged source
norm, including a coefficient of `D'`, `B` or `T` from #249. The first-step
kernel/mass restrictions and source normalization of #249 remain in force
whenever its endpoint theorem is imported. This calculation itself needs
only positivity and integrability in the displayed actual law.

The minimal representative is

\[
 T_{bc}(G)=\operatorname{cum}_\nu(G,s_b,s_c),\qquad G=1_EF,
\]

where each `s_b` is the actual bounded unit-color score of the literal
noise kernel, `|s_b| <= c = beta*S.kernel.penalty`. Bonds may coincide.
For two distinct bonds this is the full mixed coarse response of a
`V`-independent amplitude. A coincident-bond derivative also has its
ordered logarithmic-noise contact and is retained separately below.

## 2. Positive source weights: an exact identity

First take `G>=0`. If `a=E_nu G=0`, every mixed cumulant with `G` is zero.
Otherwise define the auxiliary probability

\[
 Z_G=\int G\,d\mu_V,\qquad a=Z_G/Z,\qquad
 d\nu_G=G\,d\mu_V/Z_G.
\tag{1}
\]

This is an exact auxiliary reweighting of the actual law, not a replacement
Wilson trajectory. In particular, for `G=1_E`, `a=mu_V(E)/Z=q_E` and
`Z_G=mu_V(E)`; no denominator is deleted or replaced by an unconditioned
rough probability. For `0<=G<=M 1_E`, `a<=M q_E`.

At fixed `V` write

\[
 \delta_b=\mathbb E_{\nu_G}s_b-\mathbb E_\nu s_b,
 \quad \Delta C_{bc}=\operatorname{Cov}_{\nu_G}(s_b,s_c)
                       -\operatorname{Cov}_\nu(s_b,s_c),
\]
\[
 \Delta K_{bcd}=\operatorname{cum}_{\nu_G}(s_b,s_c,s_d)
                    -\operatorname{cum}_\nu(s_b,s_c,s_d).
\]

Then exactly, including repeated indices,

\[
 \operatorname{Cov}_\nu(G,s_b)=a\delta_b,
\tag{2}
\]
\[
 \boxed{T_{bc}(G)=a\,[\Delta C_{bc}+\delta_b\delta_c],}
\tag{3}
\]
\[
 \boxed{\operatorname{cum}_\nu(G,s_b,s_c,s_d)
 =a[\Delta K_{bcd}+\delta_b\Delta C_{cd}
       +\delta_c\Delta C_{bd}+\delta_d\Delta C_{bc}
       +\delta_b\delta_c\delta_d].}
\tag{4}
\]

Proof. For finitely many scalar parameters `t`, put
`M(t)=E_nu exp(sum_b t_b s_b)` and `M_G(t)=E_nuG exp(sum_b t_b s_b)`.
Bounded scores and `G in L1(nu)` justify the derivatives. The generating
function for one insertion of `G` is

\[
 \left.\partial_\epsilon
 \log\mathbb E_\nu e^{\epsilon G+\sum t_bs_b}
 \right|_{\epsilon=0}
 =a\,M_G(t)/M(t).
\]

For unbounded `G`, the left side is understood as the derivative of
`log E_nu[(1+epsilon G)exp(sum t_b s_b)]` at zero, so no exponential
moment of `G` is required. Both have the same single-`G` coefficient.
The derivatives of `log M_G-log M` are `delta`, `Delta C`, `Delta K`.
The first three derivatives of its exponential give (2)--(4). This also
proves the identities for repeated positions by using independently
labelled parameters with equal score functions. No moment factorization
or independence of fine fields/tags has been used.

## 3. Joint weighted sums and the precise missing quantity

Use the unchanged polynomial direction weight
`w_b=(1+sep(b.origin,o))^p`, and define full joint sums

\[
 A_1=\sum_b w_b|\delta_b|,\quad
 A_2=\sum_{b,c}w_bw_c|\Delta C_{bc}|,\quad
 A_3=\sum_{b,c,d}w_bw_cw_d|\Delta K_{bcd}|.
\]

The source-weighted double-score and triple-score sums obey

\[
 S_2(G):=\sum_{b,c}w_bw_c|T_{bc}(G)|
       \le a(A_2+A_1^2),
\tag{5}
\]
\[
 S_3(G):=\sum_{b,c,d}w_bw_cw_d
          |\operatorname{cum}_\nu(G,s_b,s_c,s_d)|
       \le a(A_3+3A_1A_2+A_1^3).
\tag{6}
\]

These are proved quantitative inequalities for the actual law. They are
not assertions that `A_j` are volume independent. In fact the two-sided
norm comparisons

\[
 |S_2(G)/a-A_2|\le A_1^2,
 \quad |S_3(G)/a-A_3|\le3A_1A_2+A_1^3
\tag{7}
\]

make the next supplier exact: once `A_1` is controlled, a joint `A_2`
bound is equivalent up to that stated error to the two-score bound. A
row-sum bound on the unperturbed covariance matrix does not give `A_2`;
both positions of the *change* caused by the source must be summed.
If `delta=0`, (3) gives the exact equality `S_2=a A_2`.

For different score families in different slots use the rectangular
versions: (5) has `A_1^(1) A_1^(2)`; (6) has the three appropriate
`A_1^(i) A_2^(jk)` terms. Therefore no equality of color directions is
needed. Bounds for the full directional norm must hold uniformly in those
unit directions, or be summed over a fixed color basis with its actual
component factors. This is not inferred from a single tested direction.

### Finite-volume fallback for the coordinates

Let `W=sum_b w_b`. Without additional mixing,

\[
 A_1\le2cW,\qquad A_2\le2c^2W^2,
 \qquad A_3\le4c^3W^3.
\tag{8}
\]

The covariance bound uses `Var(s_b)<=c^2` under each probability law.
For the third cumulant under either law, center all three scores, bound
one centered factor by `2c`, and apply Cauchy--Schwarz to the other two;
the result is at most `2c^3`. Thus its difference is at most `4c^3`.
Equations (5)--(6) then give `6 a c^2 W^2` and `24 a c^3 W^3`. These
retain the same volume losses. The direct sharp bounds in Section 3a
improve these fallback constants further, without any Jordan loss.
Keeping actual variances gives the stronger
fallback `A_2 <= (sum w_b sd_nuG(s_b))^2 + (sum w_b sd_nu(s_b))^2`.

## 3a. Sharp direct constants 2, 4, 8 in the actual law

For any integrable Banach-valued amplitude `F` and real scalar scores
`|S_i|<=L_i`, the following universal estimates hold:

\[
 \boxed{\left\|\operatorname{cum}_\nu(F,S_1,\ldots,S_p)\right\|
 \le 2^p\left(\prod_{i=1}^pL_i\right)\mathbb E_\nu\|F\|,
 \qquad p=1,2,3.}
\tag{10}
\]

They apply directly to `F=1_E K_XY` in the actual law and to the complete
even coefficient norm. No decomposition of `F`, sign change in the
Pfaffian, or complex-source factor is needed. A zero `L_i` makes the
cumulant zero; otherwise rescale each score and reduce to `L_i=1`.
The constants are sharp for the stated general probability/envelope
hypotheses, not a claim that their extremizers lie on the Wilson trajectory.

Write `bar S=S-E S`, `C_ST=Cov(S,T)` and `K_STU=cum(S,T,U)`. The exact
scalar polynomials multiplying the single amplitude inside the expectation
are

\[
 B_1(s)=s-\mathbb ES,
\]
\[
 B_2(s,t)=(s-\mathbb ES)(t-\mathbb ET)-C_{ST},
\]
\[
 B_3(s,t,u)=(s-\mathbb ES)(t-\mathbb ET)(u-\mathbb EU)
 -C_{ST}(u-\mathbb EU)-C_{SU}(t-\mathbb ET)
 -C_{TU}(s-\mathbb ES)-K_{STU}.
\]

For `p=1,2,3`, the cumulant is exactly `E[F B_p(S_1,...,S_p)]`.
This follows by expanding the signed partition definition, and continues
to hold when score functions or positions repeat. Triangle inequality
therefore reduces (10) to pointwise bounds on these real polynomials.

`B_1` is bounded by 2. Since `B_2` is separately affine in its point
arguments `(s,t)`, its extrema in absolute value on `[-1,1]^2` occur at
corners. Sign changes of the two score functions reduce each corner to
`(1,1)`, without changing the absolute value. Put
`X=(1-S)/2`, `Y=(1-T)/2`, `a=EX`, `b=EY`, `h=EXY`. Then

\[
 B_2(1,1)/4=2ab-h\in[-1,1].
\]

Indeed `0<=h<=1`, `h>=a+b-1`, and `2ab<=a+b`. This proves the sharp
two-score constant 4 analytically.

For `B_3`, the same multi-affine corner argument reduces to `(1,1,1)`.
Put `X=(1-S)/2`, `Y=(1-T)/2`, `Z=(1-U)/2`, with means `a,b,d`. Expansion
gives

\[
 B_3(1,1,1)/8=P,
 \quad P=\mathbb E XYZ
 -2(a\mathbb E YZ+b\mathbb E XZ+d\mathbb E XY)+6abd.
\tag{11}
\]

Here is a finite exact certificate for `|P|<=1`, together with its
analytic transfer to arbitrary probability laws. Introduce four
independent copies `(X_i,Y_i,Z_i)` of the *same* joint triple; this is
only a tensor-product device for multiplying moments, not independence
of the physical insertions. Define the multiaffine polynomial on twelve
variables

\[
 h_4=\frac14\sum_i X_iY_iZ_i
 -\frac16\sum_{i\ne j}
   (X_iY_jZ_j+Y_iX_jZ_j+Z_iX_jY_j)
 +\frac14\sum_{i,j,k\ {\rm distinct}}X_iY_jZ_k.
\tag{12}
\]

Counting the 4, 12 and 24 terms proves `E h_4=P` exactly. The polynomial
is affine in each of its twelve scalar variables. Its extrema on
`[0,1]^12` therefore occur at Boolean vertices. At those vertices

\[
 12h_4=3\sum_i X_iY_iZ_i
 -2\sum_{i\ne j}(X_iY_jZ_j+Y_iX_jZ_j+Z_iX_jY_j)
 +3\sum_{i,j,k\ {\rm distinct}}X_iY_jZ_k
\]

is an integer. Exhaustive exact evaluation at **all 4096 Boolean
vertices** gives `-9 <= 12h_4 <= 12`. The transparent integer enumeration
is in `verify_coordinates.py`; row permutation symmetry also compresses
the same certificate to 330 multisets. Thus `-3/4<=h_4<=1` throughout
the continuous cube, `|P|<=1` for every joint probability law, and
`|B_3|<=8`. This is a finite polynomial-inequality certificate supporting
an arbitrary-law theorem; it is not a sampled approximation to a gauge
integral or an inference of spatial mixing from a finite lattice.

The analogous three-copy polynomial has vertex extrema `+/-4/3`, so
that first certificate attempt does not prove the desired constant. The
four-copy identity (12) is the independent refinement that resolves it.

Sharpness: for `R~Bernoulli(q)`, take `F=R` and all scores `2R-1`.
The ratios of the absolute cumulants to `E|F|=q` are
`2(1-q)`, `4|(1-q)(1-2q)|`, and
`8|(1-q)(1-6q(1-q))|`. As `q` decreases to zero they approach 2, 4 and 8.
Exact rational `q=2^(-n)` controls are included; the displayed formulas
prove the limiting sharpness, rather than extrapolating a finite test.

Consequently, for the actual rough event and #249's kernel envelope,

\[
 \|\operatorname{cum}_\nu(1_EK_{XY},s_{b_1},\ldots,s_{b_p})\|
 \le 2^p c^p q_E(V)\,k_K(d(X,Y)),\qquad p\le3.
\tag{13}
\]

This imports, rather than re-proves, #249's source-endpoint envelope.
For complete physical amplitudes replace `q_E k_K` by their actual
source-weighted posterior mass `M_E`; all denominator and support losses
remain. The ordered-direction contact polynomials improve to

\[
 P_1=2cW_1,\quad
 P_2=2cW_2+4c^2W_1^2,\quad
 P_3=2cW_3+12c^2W_1W_2+8c^3W_1^3.
\tag{14}
\]

The three `(2,1)` partitions each pay 4, with the original matrix order
inside their contacts. These constants do not cure the `W_j`, complete
support or root-cell volume losses. Equation (5) can use the stronger
fallback `min{a(A_2+A_1^2), 4c^2 W^2 a}` for positive `G`; similarly
(6) can use `min{a(A_3+3A_1A_2+A_1^3),8c^3W^3 a}`.

### Support, contacts, roots and restoration

For the original connected-support price, every event/source/prediction
read must be included. Without a proved local output activity, the safe
output is all `Lambda`; hence multiply (5)--(6) by
`exp(a_s coverNumber(B,Lambda))`. The endpoint exponent from #249 is
independent of this support exponent. An unrooted source sum still pays
the actual number of source-root cells; no root factor is removed here.

For two ordered bond-local derivatives at coincident positions, the
actual identity is

\[
 D_bD_c\mathbb E_\nu G
 =T_{bc}(G)+1_{b=c}\operatorname{Cov}_\nu(G,s_{bc}),
\]

with the original ordered `colorMat(B)colorMat(A)` in `s_bc`. Its contact
sum adds exactly `a sum_b w_b^2 |E_nuG s_bb-E_nu s_bb|`, bounded by
`2ac sum_b w_b^2`. Third ordered responses retain each of the three
two-plus-one contact terms and the triple contact in the source identity
(10); (4) only handles their all-singleton partition.

For a finite exact forced-restoration identity sum each copy's actual
`a(A_2+A_1^2)` or `a(A_3+3A_1A_2+A_1^3)` with its coefficient modulus,
including multiplicities and the full event footprint. No product of
single-warning probabilities substitutes for any `Z_G/Z`. Infinite
restoration requires convergence of the displayed sum. Auxiliary
Gaussian flags require the exact enlarged law and extra scores whenever
its conditional distribution depends on `V`.

## 4. Signed and complex physical coefficients

Never replace `rho_k f_k` by its absolute value. Instead decompose only
the single inserted scalar amplitude, coefficient by coefficient:

\[
 G=G_{R+}-G_{R-}+iG_{I+}-iG_{I-},\quad
 G_{R\pm}=1_E(\pm\operatorname{Re}F)_+,\quad
 G_{I\pm}=1_E(\pm\operatorname{Im}F)_+.
\]

Apply (1)--(8) to each positive component with nonzero mass and sum by
multilinearity. For a real coefficient the total mass is exactly
`E_nu[1_E |F|]`; for a complex coefficient it is
`E_nu[1_E (|Re F|+|Im F|)] <= sqrt(2) E_nu[1_E |F|]`.
It is permissible to retain the four exact masses without this loss.
Taking positive/negative parts introduces no new input read footprint.
Multiply by the original source weights and sum coefficients, preserving
the placement of each Healthy-field supremum. No source normalization or
Majorana component is dropped. The auxiliary tilted probabilities are
diagnostic coordinates only, with no claim to be new physical inputs.

## 5. Exact negative controls: pairwise information is insufficient

### 5a. Vanishing rough probability, perfect covariance locality, divergent two-score sum

Let `N>=2` be even, with scores `S_i in {−1,+1}` and a rough flag `R`.
Take `q=P(R=1)=1/N`, `0<epsilon<1`. Conditional on `R=1`, use a mixture
of independent fair spins (weight `epsilon`) and the two all-equal
configurations (weight `1-epsilon`). Conditional on `R=0`, use the same
independent component and uniform spins with exactly `N/2` plus signs.
Every joint state `(R,S)` has positive probability.

Both conditional score means vanish. For `i!=j`, the rough conditional
covariance is `1-epsilon`, while the healthy one is
`-(1-epsilon)/(N-1)`. Their mixture cancels exactly, so

\[
 \operatorname{Cov}_\nu(S_i,S_j)=1_{i=j},\qquad
 \operatorname{Cov}_\nu(1_{R=1},S_i)=0.
\]

Nevertheless for `G=1_{R=1}`,

\[
 T_{ij}(G)=(1-\epsilon)/N\quad(i\ne j),\qquad T_{ii}(G)=0,
\]
\[
 \sum_{i,j}w_iw_j|T_{ij}(G)|
 =\frac{1-\epsilon}{N}
      [(\sum_iw_i)^2-\sum_iw_i^2].
\tag{9}
\]

In particular the unweighted sum is `(1-epsilon)(N-1)`, despite
`q -> 0`, unit covariance row sums and zero first source response.
This saturates `S_2=a A_2`, so the new covariance-difference term cannot
be replaced by `A_1^2` or removed by ordinary susceptibility control.

This is an abstract strictly positive finite probability model. It does
**not** use the original Wilson gauge action/Pfaffian and does not refute
physical mixing. It refutes the claimed inference from the listed
lower-order diagnostics alone, even before a support penalty is applied.

### 5b. The next independent obstruction at three scores

Let `R=±1` be fair and, conditional on `R=r`, let independent triples
have density `2^(-3)(1+theta*r*X_jY_jZ_j)`, `0<theta<1`.
All state weights are strictly positive. All score means vanish; the
score covariance is the identity; all first source responses and all
two-score cumulants with `G=1_{R=1}` vanish. Each triple's ordered
three-score cumulant is nevertheless `theta/2`, so the full unweighted
sum over the six permutations in every triple is `3m theta`.
Thus control through `A_2` does not provide the independent `A_3` input.
This is again only an abstract finite obstruction to that inference.

## 6. Executed controls and remaining estimate

`verify_coordinates.py` uses exact `Fraction` arithmetic and an
independent signed set-partition definition. It checks (2)--(7) on
nonuniform positive laws; all repeated two/three-score positions; exact
Jordan recombination of a complex source; polynomial weights; scale
invariance under multiplying the unnormalized physical measure; and the
two explicit negative families above. It also checks the pointwise
polynomial representations, every Boolean vertex needed for (12), and
the exact sharpness sequence for (10). The finite 4096-vertex check is
exhaustive for the polynomial inequality by the preceding multiaffine
argument. These controls are not physical SU(2) gauge integration and
do not give a thermodynamic mixing theorem.

The remaining physical supplier is a source-rooted, full joint weighted
bound on the actual score covariance change `Delta C`, and for the next
order the third score cumulant change `Delta K`, with the same physical
rough conditional denominator and support prices. No value for those
quantities on the interacting trajectory, W5 (41) smallness margin,
local activity identity, all-order theorem or C15 acceptance is claimed.
