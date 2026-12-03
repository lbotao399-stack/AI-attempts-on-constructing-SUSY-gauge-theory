# Changing both the sea and valence mass on the running trajectory

Wilson–Majorana B08/C14, [issue 107][issue], input [5bc26fa6][input]. Human operator Li Botao. Calculation by OpenAI Codex. The [November massive-QCD calibration][qcd] transports the marker multiplied by the original density. The [chiral SU(5) marked reading][su5] uses the partition of that density. Here the physical field is one thermal adjoint Majorana fermion and the gauge links are compact fundamental SU(2) links.

Let $V=N^4$, $3\mid N$, $\beta=4\log N/K$ with fixed $K>0$ and let $p_m$ denote the oriented Pfaffian at bare mass $m$, divided by the fixed charge Pfaffian. Its signed partition $Z_m$ is the integral against the Wilson weight $e^{-\beta E}$ times product Haar probability, where $E$ sums the fundamental plaquette defects. It is positive by thermal transfer. Take $d>0$ with $c_1/\beta\le d\le c_2/\beta$ for any fixed $0<c_1<c_2$. In particular $-d=z/N-\alpha_*g_N^2$ with bounded $z$ lies in such a strip. At $+d$ the Pfaffian is everywhere positive since $\operatorname{Re}D_{+d}\ge dI$ for the original Wilson operator $D_{+d}$, and the orientation continues from positive large mass. Write $\mathbb E_{+d}$ for expectation in this physical positive-mass measure.

For every field let $H_{d/2}$ be the product of the singular values of $D_{-d}$ clipped from below at $d/2$, counting each skew pair once. For each fixed $B>0$, uniformly over real $1\le q\le B\beta$ at sufficiently large admitted $N$,
$$
 0\le \frac1q\log\mathbb E_{+d}\!\left[
     \left(\frac{Z_{+d}}{Z_{-d}}\frac{H_{d/2}}{p_{+d}}\right)^q\right]
 \le C_{B,c_1,c_2,K}\,Vd\,\beta^{-1/2}(1+\log\beta).
 \tag{1}
$$
This controls the second moment of the exact normalized signed weight under a different physical sea, since $|p_{-d}|\le H_{d/2}$. For the integrated first moment at the negative mass the [spatial spectral lift][prior] already gives the sharper exponent $C V\beta^{-5/2}$. Its positive auxiliary field differs from the positive-mass Wilson sea specified in (1).

## The signed vacuum response through zero mass

Write $f_N(m)=V^{-1}\log(Z_m/Z_0)$, and let $A$ be the [free scalar tangent][anchored], the infinite-volume limit of $(2V)^{-1}\operatorname{Tr}D_0(I)^{-1}$ in the thermal seam convention. For every fixed $M$, the true signed scalar insertion obeys
$$
 \sup_{|m|\le M/\beta}|f_N'(m)-A|
        \le C_M\beta^{-1/2}(1+\log\beta).
 \tag{2}
$$
Indeed the anchored upper bound for the undivided vacuum in [equation (5)][anchored] gives $f_N(m)-Am\le C_{M+1}\beta^{-3/2}(1+\log\beta)$ on the larger real interval $|m|\le(M+1)/\beta$. Its constant prefactor two is absorbed since $V=N^4$. The [scalar transfer curvature proof][curvature] gives $f_N''(m)\ge-24$ also through zero: the spatial middle block has lower bound $1+m>1/2$ and the exterior pair factors stay fixed. Thus $f_N(m)+f_N(-m)\ge-24m^2$. Applying the upper bound at $-m$ gives the matching lower bound for $f_N(m)-Am$, since $m^2$ is bounded by $(M+1)^2/\beta^2$.

The convex function $f_N(m)-Am+12m^2$ now has oscillation at most $C_M\beta^{-3/2}(1+\log\beta)$ on that larger interval. Its two secants with displacement $1/\beta$ bound its derivative at each point of the smaller interval. Removing $24m$ proves (2). In particular the signed partition, at the same two masses used in (1), satisfies
$$
 \log\frac{Z_{+d}}{Z_{-d}}
 =2dVA+O_{c_2}\bigl(Vd\beta^{-1/2}(1+\log\beta)\bigr).
 \tag{3}
$$

## Reflected Pfaffian and clipped-source comparison

Let $W=\operatorname{Re}D_0$ be the covariant Wilson half-Laplacian. The [mass-reflection identity][reflection] gives $D_{-d}^{\dagger}D_{-d}=D_{+d}^{\dagger}D_{+d}-4dW$ on every compact field. In increasing order let $a_i,b_i$ be the squared singular values of $D_{+d},D_{-d}$, once per pair. By min–max $a_i\ge b_i$, and $a_i\ge d^2$. Take $r=d$. Then
$$
 \frac{\max(b_i,d^2/4)}{a_i}\le\frac{b_i+r^2}{a_i+r^2}.
$$
For $b_i\ge d^2/4$ this follows from $b_i\le a_i$; otherwise $a_i r^2\ge(d^2/4)(a_i+r^2)$ because $a_i,r^2\ge d^2$. Take the product of the square roots. With the trace counting all $12V$ indices,
$$
 \log\frac{H_{d/2}}{p_{+d}}
 \le \frac14\log\det\!\left[I-4d(D_{+d}^{\dagger}D_{+d}+r^2 I)^{-1/2}W(D_{+d}^{\dagger}D_{+d}+r^2 I)^{-1/2}\right]
 \le -d\,\operatorname{Tr}\!\left[W(D_{+d}^{\dagger}D_{+d}+r^2 I)^{-1}\right].                 \tag{4}
$$
The matrix inside the determinant is positive definite by the added $r^2 I$. This also proves $H_{d/2}/p_{+d}\le1$ on the full field space.

Choose a sufficiently large fixed $C_0$ depending on $B,c_2$. The event $E>C_0V/\beta$ has probability at most $e^{-JV}$ under the positive reflected law, for any prescribed fixed $J$, by increasing $C_0$. Exponential Markov with $\beta/2$ costs $e^{-C_0 V/2} Z_{+d}(\beta/2)/Z_{+d}(\beta)$. The [pure half-stiffness ratio and signed lower comparison][pressure], and $p_{+d}\le9^{6V}$, bound the partition ratio by $e^{CV}$ uniformly on the bare cap.

Let $G_d=D_{+d}^{-1}$. The accretive factorization through $(W+dI)^{1/2}$ places a contraction between the two inverse square roots. Schatten Hölder and the scalar periodic heat bound give on every field
$$
 \|G_d\|_{\rm HS}^2\le \operatorname{Tr}(W+dI)^{-2}
          \le CV\bigl(1+|\log d|+(Vd^2)^{-1}\bigr).
$$
Indeed the Laplace integral with weight $t e^{-dt}$ of the covariant heat diagonal is bounded by that of its periodic scalar majorant $C[(1+t)^{-2}+N^{-4}]$. The norm on the left is the Hilbert–Schmidt norm, with the full spin and color trace.

On $E\le C_0 V/\beta$, use the [rooted frame comparison, equations (2)–(4)][anchored], at positive mass $d$ throughout. For each diagonal block compare $G_d$ to $D_{+d}(I)^{-1}$ in a frame rooted at that site. The resolvent identity inserts one changed hop. At displacement $z$ the squared norm of the changed hop averaged over roots is at most $C_{0}'(1+\mathrm{dist}(z,0))^2/\beta$, by telescoping plaquettes along the two ordered paths. Cauchy–Schwarz over roots and displacements bounds the normalized trace discrepancy by the product of $\|G_d\|_{\rm HS}/\sqrt V$ and $C_0'\beta^{-1/2}$ times the square root of the free sum of squared inverse blocks weighted by $(1+\mathrm{dist}(z,0))^2$. The latter sum is at most $C(1+|\log d|)$ by [the free difference-quotient estimate (3)][anchored], since $d\ge1/N$ eventually. The [positive-mass version][positive] uses the same frame at mass $1/\beta$. Changing the flat thermal half-trace from $d$ to zero costs $C Vd$: the flat singular value at any mass in $[0,d]$ is at least $c|p|$, and the normalized sum of inverse squared distances to zero on the four-dimensional thermal grid stays bounded. Its mass-zero half-trace divided by $V$ differs from $A$ by $O(N^{-1})$. Thus $\operatorname{Re}\operatorname{Tr}G_d/(2V)=A+O(\beta^{-1/2}(1+\log\beta))$ on this whole event.

A unit right singular vector of $D_{+d}$ at singular value $\sigma$ has expectation of $W$ between zero and $\sigma$, since $W+dI=\operatorname{Re}D_{+d}$. Replacing $\sigma^{-2}$ by $(\sigma^2+d^2)^{-1}$ in the trace weighted by $W$ therefore loses at most $(d/2)\sigma^{-2}$ per vector, by $2d\sigma\le\sigma^2+d^2$. The trace of $W(D_{+d}^{\dagger}D_{+d})^{-1}$ is exactly $\operatorname{Re}\operatorname{Tr}G_d-d\|G_d\|_{\rm HS}^2$. This yields the one-sided bound needed in (4),
$$
 V^{-1}\operatorname{Tr}\!\left[W(D_{+d}^{\dagger}D_{+d}+d^2I)^{-1}\right]
 \ge 2A-C\beta^{-1/2}(1+\log\beta).
 \tag{5}
$$
Equations (3)–(5) cancel the extensive tangent on the low-energy event. On its complement (4) and (3) bound the normalized clipped weight by $e^{C Vd}$. Since $q\le B\beta$ and $\beta d\le c_2$, choose $J>1+C B c_2$; that complement contributes at most $e^{-V}$ to the moment. This proves the upper bound in (1). For its lower bound use $\mathbb E_{+d}[(Z_{+d}/Z_{-d}) H_{d/2}/p_{+d}]\ge Z_{\rm abs}(-d)/Z_{-d}\ge1$ and Jensen.

## The two complete Ward histories

At independent fields $U,V'$ sampled with mass $+d$, reweight **each** undivided marked reading by the density of its own history. The [separated clover estimate][locality] at $s=d/8$ bounds one complete two-gluino cofactor divided by $H_{d/2}$ by
$$
 C N^C d^{-1}
  \exp\!\left[-\frac{\log(5/4)}{\log(5/2)}
                    \log(1+d/256)(N/3-1)\right].
 \tag{6}
$$
The polynomial pays for spatial sums, projections and the stipulated canonical scalings. This includes both clovers, both spin readings, both adjacent times and the thermal seam. Substitution of (1) with $q=2$ gives a bound on the $L^2$ norm of the correctly reweighted single reading in units of $Z_{-d}$: multiply (6) by $\exp[C Vd\beta^{-1/2}(1+\log\beta)]$. By independence the bound for either original two-history determinant is a constant times its square. In particular the logarithm of the second moment of either normalized estimator is bounded above by $o(Vd)$ throughout this running strip. The positive error in the exponent can exceed the separation exponent in (6). A signed denominator-relative bound and the lower-endpoint sign remain open.

If instead one changes only the mass in the propagators, the full projected contractions can lack a first moment at a single finite cutoff. At a prescribed negative valence mass in the cap use the [double-zero witnesses][crossing] separately for the two physical determinants. Each symmetrized two-history contraction has the form $K(U,V')/[p_m(U)p_m(V')]$, with the undivided full cofactor $K$ real and bounded away from zero on a product neighborhood of the two regular zeros. For each history the oriented Pfaffian is a local real coordinate, say $u$ or $v$. Any smooth positive sea density bounded below on this box gives
$$
 \Pr\!\left(\frac{K}{uv}>L\right)\ge c\,\frac{\log L}{L},
 \qquad
 \Pr\!\left(\frac{K}{uv}<-L\right)\ge c\,\frac{\log L}{L}
$$
at all sufficiently large $L$. Indeed choose positive or negative $uv$ according to the sign of $K$. In each matching quadrant integrate $0<|u|,|v|<a$ with $|uv|<b/L$, where $|K|\ge b>0$. Its coordinate area is $(b/L)[1+\log(a^2L/b)]$. The two observable signs use different quadrants. Thus both signed first parts diverge. Every positive-mass thermal Majorana sea meets the density hypothesis. For a positive-mass Dirac sea on the same link variables the actual reweighting divisor is its Dirac determinant, with every sea flavor retained. The native November gauge and spin domains enter only through the cited method.

This failure affects derivatives too. At either one-history witness with the other history regular, the transfer factor in [the crossing calculation][crossing] has nonzero derivative with respect to $\delta=m+1-\cos\theta$ with the other link parameters held fixed. Thus the zero is simple as a function of mass as well as transverse in the field. The small pulse preserves both strict derivatives; the fundamental center flips leave the entire adjoint Wilson operator unchanged. Locally the mass root $m_*(U)$ is smooth and $u=x-m_*(U)$ is a transverse coordinate at the fixed negative mass $x$. Hold the second history and both integration weights fixed at $x$ while varying the valence mass of the first history. The full divided contraction has a simple pole with smooth nonzero residue at $m_*(U)$, by division of its smooth polynomial cofactor by its mass-simple Pfaffian. The order-$k$ valence Taylor coefficient at $x$ therefore has leading term equal to this residue times $(-1)^k u^{-k-1}$, with locally bounded analytic remainder for each fixed $k$. The original absolute sea density at $x$ is comparable to $|u|\,du$ times smooth transverse volume. Hence even the first absolute moment of this coefficient diverges for each $k\ge1$. In contrast the exact undivided marked coefficient is a Berezin polynomial in the varied mass. Its derivatives can be integrated at every finite cutoff. Reweighting as in (1) keeps this cancellation inside the integral.

## Quadratic extrapolation from positive masses

Take $t=d/2$, $\delta=m-d$ and $|\delta|\le Ld$ for fixed $L$. Write $H_t(m)$ for the clipped product at this target mass. On every compact field, also when $p_m=0$,
$$
 \left|\log\frac{H_t(m)}{p_d}
 -\frac{\delta}{2}\operatorname{Re}\operatorname{Tr}G_d
 +\frac{\delta^2}{4}\operatorname{Re}\operatorname{Tr}G_d^2\right|
 \le C_L d^3\operatorname{Tr}|G_d|^3\le C_L(Vd^2+1).                 \tag{7}
$$
Here $|G_d|=(G_d^\dagger G_d)^{1/2}$. For the last inequality factor $G_d$ through the two inverse square roots of $W+dI$ as above. Schatten Hölder gives $\|G_d\|_3^3\le\operatorname{Tr}(W+dI)^{-3}$. The heat integral with weight $u^2e^{-du}/2$ bounds this by $C(V/d+d^{-3})$.

Divide $\det(D_m^\dagger D_m+t^2I)^{1/4}$ by $p_d$ and conjugate the Gram matrix by $G_d$ on the right and $G_d^\dagger$ on the left. The fourth power of the ratio is $\det(I+X)$ with
$$
 X=\delta(G_d+G_d^\dagger)+(\delta^2+t^2)G_d^\dagger G_d,\qquad
 I+X=(\delta^2+t^2)
 \left(G_d+\frac{\delta I}{\delta^2+t^2}\right)^\dagger
 \left(G_d+\frac{\delta I}{\delta^2+t^2}\right)
 +\frac{t^2 I}{\delta^2+t^2}.
$$
Its spectrum stays in a fixed compact subinterval of $(0,\infty)$ since $\|G_d\|\le1/d$. Taylor's theorem on this interval bounds the trace remainder in $\log(I+X)-X+X^2/2$ by $C_L\operatorname{Tr}|X|^3$ in absolute value. Since $d\|G_d\|\le1$, the linear and quadratic parts of $X$ each have Schatten 3-norm at most $C_Ld\|G_d\|_3$. In $\operatorname{Tr}X^2$ the cross and fourth-degree terms cost at most $C_Ld^3\operatorname{Tr}|G_d|^3$ by Hölder and $d|G_d|\le I$. Expanding the retained square gives
$$
 \tfrac14\operatorname{Tr}(X-X^2/2)=
 \tfrac{\delta}{2}\operatorname{Re}\operatorname{Tr}G_d-
 \tfrac{\delta^2}{4}\operatorname{Re}\operatorname{Tr}G_d^2+
 \tfrac{t^2}{4}\operatorname{Tr}(G_d^\dagger G_d)
 +O_L(d^3\operatorname{Tr}|G_d|^3).
$$

For one ordered singular value $\sigma$ at mass $d$, let $s$ be the corresponding singular value at $m$. Weyl's bound gives $|s-\sigma|\le|\delta|$. When $\sigma>2(|\delta|+t)$, $s>\sigma/2$ and $s>t$, so
$$
 \log\frac{s^2+t^2}{\max(s,t)^2}=\frac{t^2}{\sigma^2}
    +O_L(d^3/\sigma^3).
$$
Indeed the reciprocal-square difference costs $C|\delta|/\sigma^3$ and the log remainder costs $Ct^4/\sigma^4$. For the remaining values, $d\le\sigma\le 2(|\delta|+t)$, the logarithm lies in $[0,\log2]$ and $t^2/\sigma^2\le1/4$. The same error bound holds after increasing $C_L$. Subtract one quarter of the full singular-value sum from the softened log. This cancels the $t^2$ trace and proves (7).

Let $T$ be $p_d$ times the exponential of the two retained trace terms in (7). Its partition $Z_T$ is taken with the original Wilson weight, and $\mathbb E_T$ denotes its normalized positive law. For the partition $Z_{H_t(m)}$ the [spatial lift][prior] gives $Z_{H_t(m)}/Z_m\le\exp(C_{L,c_2}V\beta^{-5/2})$. Indeed $H_t(m)=\max_k t^k F_k(m)$ for the paired complementary products in that proof. Take its lift size $D=(2M+2c_2+2)/\beta$ with $|m|\le M/\beta$: then $D+2t\le2(m+D)$ and the spatial rank cost is $CND(1+N^3D^{3/2})$. Thus (7), applied once to $H_t/T$ and once to its integrals, gives
$$
 \sup_U \frac{Z_T}{Z_m}\frac{H_t(m)(U)}{T(U)}
 \le \exp[C_{L,c_1,c_2,K}V\beta^{-2}].                                \tag{8}
$$
The same bound holds for the absolute normalized signed weight since $|p_m|\le H_t(m)$. Each complete one-history marked cofactor divided by $H_t(m)$ has bound (6) at large $N$. Multiplying by (8) bounds its exact normalized estimator under $T$ pointwise. For the two independent histories multiply their two weights before the spin contractions. Integration returns the original signed numerator or denominator in units of $Z_m^2$, including the physical sea change on both fields.

For $m\le d$ there is a proposal requiring only ordinary positive-mass Pfaffians,
$$
 T=\frac{p_d^3p_{3d-2m}}{p_{2d-m}^3},\qquad
 m=-d:\quad T=\frac{p_d^3p_{5d}}{p_{3d}^3}.                           \tag{9}
$$
The offsets of its nodes from $d$ are $0,-\delta,-2\delta$. Applied to $1,x,x^2$, weights $3,-3,1$ at these offsets yield $1,\delta,\delta^2$. The positive-node singular gaps are at least $d$, so their clips at $t$ leave their Pfaffians intact. Apply (7) at the target and the three nodes, allowing $2L$ for the offsets. The resulting bound on $|\log(H_t(m)/T)|$ proves (8) with this choice. All normalizations are taken after forming the density in (9). The estimate still permits exponential growth with $N$.

## Directed enclosure of the free scalar tangent

In the free half-trace there are six Majorana pairs per thermal momentum. With $x_\mu=1-\cos p_\mu$ on each of the four Brillouin axes, the Wilson denominator satisfies
$$
 \left(\sum_{\mu\ \mathrm{axes}}x_\mu\right)^2+
 \sum_{\mu\ \mathrm{axes}}\sin^2p_\mu
 =2\left(\sum_{\mu\ \mathrm{axes}}x_\mu+
         \sum_{\mu<\nu\ \mathrm{axis\ pairs}}x_\mu x_\nu\right).
$$
Thus $A$ is the uniform $[0,\pi]^4$ mean of three times the sum of the $x_\mu$ divided by the parenthesis on the right. At fixed three spatial coordinates write $S$ for their sum and $P$ for the sum of their three pair products. The remaining dependence is $3(S+x)/(S+P+(1+S)x)$ with $x=1-\cos p_0$. Its first derivative has numerator $3(P-S^2)\le0$ over the squared denominator, and its second derivative is nonnegative. This applies to each axis by symmetry and extends continuously to the origin with value 3. Integrating the temporal angle gives
$$
 \frac{3}{1+S}\left(1+\frac{S^2-P}
 {\sqrt{(S+P)[S+P+2(1+S)]}}\right).
$$
Here the mean of $1/(a+b(1-\cos p_0))$ is $1/\sqrt{a(a+2b)}$ for $a,b>0$, by $u=\tan(p_0/2)$. The integrated function retains separate convexity and monotonic decrease in each spatial coordinate.

In each of $n$ equal angle cells on each axis use Jensen at the conditional mean of $1-\cos p$ for the lower sum, and the linear chord in $1-\cos p$ for the upper sum. Apply the one-coordinate inequalities successively. Rounding the means up and the endpoint nodes down preserves the directions. The rational upper chord weights are rounded up, and every integrand value is positive. In the displayed formula the square root divides the nonnegative $S^2-P$, so the integer square root is rounded up for the lower value and down for the upper value. The checker uses the [pinned node routine][nodes] at scale $2^{52}$.

| Cells per spatial axis | Lower bound for $10^9 A$ | Upper bound for $10^9 A$ |
|---:|---:|---:|
| 128 | 1408077644 | 1408114499 |
| 512 | 1408089162 | 1408091469 |
| 1024 | 1408089738 | 1408090353 |
| 2048 | 1408089882 | 1408090349 |

Slurm job 6077854 returned [the exact rational endpoints and both program hashes](reflected_scalar_tangent_receipt.txt). Run `python3 -IB check_reflected_scalar_tangent.py 2048 --workers 16` to reproduce a grid. The [receipt checker](check_reflected_mass_receipt.py) verifies all endpoint roundings, recomputes the 128-cell row and checks the quadratic interpolation. Internal OpenAI Codex reviewers `scope_review` and `transfer_review` examined the quadratic proposal estimate. `scope_review` also checked the three-node interpolation argument. The sign of the integrated two-history Ward numerator on the common coupling family remains open.

The [finite mass-pair theorem](absolute_sea_mass_crossing.md) treats both orientations between distinct negative sea masses. Its [mass-response coefficient](absolute_sea_mass_response.md) and the [common positive proposal for all six signed rows](joint_mass_ward_proposal.md) retain the original physical mass in every insertion.

[nodes]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/check_one_loop_mass.py

[anchored]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_anchored_normalization.md
[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_ward_anchor_pressure.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5bc26fa69691f2196ef6cc8b4ef2c986da1c2ef3
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[pressure]: endpoint_pfaffian_pressure.md
[curvature]: fixed_negative_clover_bulk.md
[locality]: physical_clipped_source_locality.md
[crossing]: negative_mass_zero_pair.md
[reflection]: ../../shaoyang-verified-evidence-20261126/C14/c14_finite_average_sign_mass_reflection.md
