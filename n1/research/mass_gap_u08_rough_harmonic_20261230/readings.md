# Reflected normalization and retained source readings

This completes the [fibre theorem](chart.md). The ingredients are
[the two low-volume estimates (10)](resolvents.md) and
[the angular curvature bound](density.md).
The high Pfaffian is part of $w$ throughout.

## 1. The same low determinant in both integrals

The transported low Cayley matrix has two quaternionic singular
values $s_1\le s_2$ in its normalized Weyl block. The full skew
operator has these singular values times $a$, each with complex
multiplicity four, including coincident or zero values by continuity.
Inverting the Cayley transform and using the GW relation gives

$$
 c_i^2=\frac{a^2s_i^2}{1+a^2s_i^2},\qquad
 d_i^2=c_i^2+a^2\rho^2(1-c_i^2),\qquad
 p_{\rm low}=d_1^2d_2^2.
$$

These are the massless and massive heights, respectively.
For late cutoffs the bounded low singular values give

$$
 a^2 s_i^2/2\le d_i^2\le a^2(s_i^2+\rho^2). \tag{14}
$$

Choose $u_0<c_*$ from the high separation. On $S_u$, with
$\rho\le u\le u_0$, we have $c_1\le au$, hence $s_1\le2u$.
Since the normalized Weyl block is $qI_2+E_1(q)$ with
$\|E_1\|\le\alpha$, we have $|q|\le 2u+\alpha$ and
$s_2\le 2u+2\alpha$. It follows from (10) that

$$
 |S_u|\le C u^2(\alpha+u)^2,\qquad
 d_1^2\le 2a^2u^2,\qquad d_2^2\le C a^2(\alpha+u)^2
 \quad\text{on } S_u. \tag{15}
$$

## 2. Using both signs of the displacement

Choose $r=c_0 M^{-1/2}$ with $M=1+\beta+\log n$,
$c_0$ small enough for every cube $B_r=\theta_0+[-r,r]^4$
about $\theta_0\in I$ to lie in $J$. For $h\in[-r,r]^4$
the log density along the segment,
$f(t)=\log w(\theta_0+th)$, satisfies $f''\ge-2$ on $[-1,1]$
by the curvature bound and $|h|\le2r$, decreasing $c_0$ once
if necessary. Convexity of $f(t)+t^2$ at the midpoint and AM–GM
give

$$
 w(\theta_0+h)+w(\theta_0-h)\ge 2e^{-1}w(\theta_0). \tag{16}
$$

By (10) the set $D_r=\{s_1s_2\le\kappa r^2\}\cap J$ has
measure at most $r^4/4$ for $\kappa>0$ fixed small.
Discard from $B_r$ both $D_r$ and its reflection in $\theta_0$.
This removes measure at most $r^4/2$. On the remaining reflected
pairs each low Pfaffian is at least $a^4\kappa^2 r^4/4$ by (14).
Integrate their sum of densities and divide by two, using invariance
of **Lebesgue measure on the cube**. Even the crude cube volume
bound $|B_r|\ge r^4$ gives

$$
 Z_B\ge \frac{\kappa^2 e^{-1}}8 a^4 r^8 w(\theta_0). \tag{17}
$$

The large odd variation of the density in
[packet 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet107_20261230/U08-U09-actual-rough-small-amplitude-harmonic-fibre-log-score-counterexample-helical-residual-dec30.md) is allowed in (16).
For any nonnegative reading $Y$ whose conditional mean obeys
$p_{\rm low}\mathbb E[Y\mid U]\le a^4 H$ on $S_u$,
(17) at each point of that event gives

$$
 \langle 1_{S_u}Y\rangle_B
 \le \frac{8 e}{\kappa^2 r^8} |S_u| H. \tag{18}
$$

For $Y=1$ use $H=C u^2(\alpha+u)^2$ from (15). This proves the
probability bound (3).

## 3. Two lines with arbitrary joint masks

Keep the [original charge and centered covariance, (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/overlap_adjoint_20261205/PositiveHistory/finite.md).
For two measured rows $f,g$ and a whole massless height projector
$E_c$ put

$$
 z_c=f E_c K E_c C^{-1}g^{\mathsf T}.
$$

Here $C$ is the unitary charge matrix. Work with each row of squared
counting norm $\le a b_0$ at the actual draw. In the application these
are the padded adapted $T$ rows on the original bare space. Use
[the adjacent product §6 and the final precision note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_linear_gaussian_packet104_20261230/U08-actual-variable-adapted-upper-carrier-product-and-original-Tangent-scalar-telescope-dec30.md),
[the complete source receipt §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_linear_gaussian_packet104_20261230/U08-actual-variable-complete-grouped-critical-absolute-variation-original-physical-application-receipt-dec30.md)
and [packet 108, paragraph 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet108_20261230/U08-U09-actual-one-retained-pair-source-weighted-ultrasoft-localization-and-critical-two-pair-threshold-dec30.md).
For a finite set of fixed matching labels at fixed period and
observing level one can then take $b_0=C/\beta$. A variable
matching start carries the additional prefix polynomial of the
precision note. One must retain it in $b_0$ when using these bounds
with a moving roster.

On $S_u$, $d_1$ is the smallest massive height because the high
block is separated and the massive height increases with $c$.
The GW identity gives $\|K E_c\|\le 1/d_1$. Consequently

$$
 d_1\sum_c |z_c|
 \le\sum_c\|f E_c\|\,\|E_c C^{-1}g^{\mathsf T}\|
 \le\|f\|\,\|g\|\le a b_0 .
$$

For a second pair with coefficients $z'_h$ and any measurable
$|m_{ch}|\le1$, even depending on the draw, use
$Y_2=\sum_{c,h}|m_{ch} z_c z'_h|$. Repeated heights are permitted.
Then $d_1^2Y_2\le a^2 b_0^2$ before taking the conditional mean, hence

$$
 p_{\rm low}Y_2\le a^2b_0^2 d_2^2\le C a^4 b_0^2(\alpha+u)^2.
$$

Insert this in (18) and use (15) to get (4).
Measurability can be seen by ordering the singular values and
partitioning by multiplicity pattern. Each projector onto a distinct
height is then a polynomial in $D^*D$ with Borel coefficients. The
number of heights at a given cutoff is finite. One may pad the list
with zeros. All finite-cutoff integrability assertions here follow
from $m>0$, the deterministic row bound and the finite gauge volume.

For $u=K_0\rho$ put $P_u=1_{|D|\le au}$, and let $P'$ be any
enlarged-height projection. For every scalar quadratic partition
$\sum_j\chi_j^2=1$ with real multipliers, including shrinking scales,

$$
 \mathcal L=\sum_j\|(1-P')\chi_j P_u\|_{\rm HS}^2
 \le\operatorname{Tr} P_u\le8.
$$

For $\theta\in I$ it is zero outside $S_u$. Therefore
$\langle 1_I Y_2\mathcal L\rangle_B$ satisfies eight times the
same upper bound in (4). The analogous estimate for any indicator
inside $I$ supported on nonzero leakage follows without the factor
eight. This addresses the two-line obstruction in packet 108 **on
these fibres**. No bound for an arbitrary rough field follows from
the rank inequality on this chart.

The [Lean theorem](RoughHarmonic/Integral.lean) uses
$b=b_0$, $D\ge\sup_{S_u}(s_2^2+\rho^2)$ and $V\ge |S_u|$ in
its local notation. Its `LocalTest` follows by taking the segment
in (16) with the two endpoints interchanged if needed. Its
`HeightRead` uses the two lists of projected lengths above.

## 4. A grouped consequence at every fixed degree

For $2k$ retained rows arranged in a matrix $R$ with the same row
budget, use one variable per **whole** height and let

$$
 \mathcal P(z)=
 \operatorname{Pf}\left(\sum_c z_c R E_c K E_c C^{-1} R^{\mathsf T}\right),
 \qquad Y_k^{\rm grp}=\sum_\lambda |[z^\lambda]\mathcal P(z)|.
$$

Each height term is skew. Indeed $D^{\mathsf T} C=CD$ by the
Majorana identity. Since $D$ is normal on a finite-dimensional
space, $K$ and each $E_c$ are polynomials in $D$ by spectral
interpolation at the distinct eigenvalues, and $C^{\mathsf T}=-C$.
We claim

$$
 \langle 1_{S_u}Y_k^{\rm grp}\rangle_B
 \le C_k M^4 b_0^k u^2
             (\alpha+u)^{2+\max(4-k,0)}. \tag{19}
$$

For one height the rank of its alternating form is at most
$\operatorname{rank} E_c$. Its exterior power beyond half that
rank vanishes, by writing the form in a basis of its support.
In the $k$th power of the sum of the two-forms, this bounds the
degree in $z_c$ by $\operatorname{rank} E_c/2$. The Pfaffian is
the top coefficient divided by $k!$ in this expansion.

When the two low heights are distinct, each has rank four. Thus in
a surviving monomial their multiplicities $k_1,k_2$ are each at
most two. When the two coincide, the combined multiplicity is at
most four. In this case split that count into two parts of size at
most two for the estimate, since $d_1=d_2$. This step uses the
cancellation among matchings before any absolute value is taken.

For fixed such counts, bound the remaining coefficients by expanding
in matchings and taking absolute values. A prescribed low factor
costs at most $a b_0/d_i$. On any pair the sum of absolute coefficients
over all high heights is at most $a b_0/(c_*a)$ by the orthogonality
argument in §3. Dropping the high multiplicity restrictions in this
upper bound lets the high sums factor. The number of choices of
pairs and their low labels is bounded in terms of $k$. Thus after
multiplication by $p_{\rm low}$ the total for these counts is at most

$$
 C_k a^{k_1+k_2} b_0^k d_1^{2-k_1} d_2^{2-k_2}
 \le C_k a^4 b_0^k (\alpha+u)^{\max(4-k,0)} .
$$

We used (15), $\alpha+u\le1$ and $k_1+k_2\le k$.
Equations (15) and (18) prove (19).
This argument also allows bounded masks on the grouped coefficients.
An independent mask before grouping can destroy the degree restriction.

**All heights in the inner box.** For $k\ge3$ fixed, $b_0=C/\beta$,
$M=O(\beta)$ and the plateau mass of Start, we obtain

$$
 \langle 1_I Y_k^{\rm grp}\rangle_B
 \le C_k\,\beta^{-k(k-2)/(k+2)}. \tag{20}
$$

Indeed outside $S_u$ in $I$ every absolute line sum is at most
$b_0/u$ by the massive lower bound $au$, so the matching expansion
costs $C_k(b_0/u)^k$. On $S_u$ use (19) with
$u=\beta^{-4/(k+2)}$. This lies between $\rho$ and $u_0$ at
late cutoffs. The two costs are bounded by $C_k\beta^{4-k}u^2$
and $C_k\beta^{-k}u^{-k}$ respectively. Their exponents agree.
At $k=2$ this split gives only a bounded cost on the whole inner
box. For that degree (4) gives decay on $u=o(\beta^{-1})$,
including the prescribed multiple of $\rho$.

## 5. Integration and limits

For the fixed plateau of [Start (1)](chart.md), $\log n=O(\beta)$
and $\beta$ grows linearly up to lower-order terms in the terminal
index. The prescribed $\rho$ decreases faster than every inverse
power of that index, so the right sides of (3) and (4) at $K_0\rho$
are rapid. For a measurable family of complete fibres of bounded
overlap, integrate the unnormalized inequalities using the
disintegration in §1 of [the chart](chart.md). The integral of
$Z_B$ is bounded by the overlap multiplicity times the original
$Z_m$. This gives the corresponding restricted same-sea estimates.

The conclusions use the exact row budget as an input. They do not
construct those rows, perform a comparison with a separately chosen
bare reading, estimate contact terms or sum over matching starts.
There is no exchange of volume and cutoff limits. In particular
(20) gives no vanishing assertion on the full unrestricted ensemble.
