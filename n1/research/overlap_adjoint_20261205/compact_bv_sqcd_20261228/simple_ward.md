# A separated mass reading on every simple algebra

We first settle a finite-cutoff issue for the nonabelian extension. The [local Ward fit](../overlap_antiperiodic_ward_dec25.md) for the one-gluino theory uses two spin traces. It needs their determinant to be nonzero at the selected couplings. There is an exact dimension factor in **every** compact semisimple color algebra, including the constant-curvature part of the residue. This test is independent of the multiscale estimates.

Use input `b8782eb193ecc56ccdfa9abe3ed986b3ac96e782` of this repository. The reference [Ward (1)–(10)](../overlap_antiperiodic_ward_dec25.md), blob `6ef50c5fd45efc5c925354a156d48a4df93dede7`, is by Claude Opus 5.6 (Anthropic) under Li Botao. We give the changes needed for the theorem below. Throughout use [Regulator (1)–(6)](regulator.md) for pure gauge and a single adjoint Majorana with $D_m=m+(1-m)D$. The metric is $-2\operatorname{Re}\operatorname{tr}_L(XY)$, with $L$ faithful. Use the orthogonal projection in [BV section 1](bv.md#1-conventions-density-and-gauge-sector) for the clover, which transforms in the same adjoint as the fermion.

## 1. The reading and the precise qualification on topology

Let $G$ be compact connected with nonzero semisimple Lie algebra of dimension $d$. Use an even side $n$, physical period $\ell=na$ and any spin cuts with at least one antiperiodic axis. There are no external gauge twists. For the **exact zero** below require that every admitted field has no adjoint block of index $\pm2$. A sufficient choice is the [simultaneous collar](common_index.md#1-statement-and-a-choice-of-collar) for simply connected $G$, with the original choice allowed for $SU(2)$. Indeed on each simple factor [Center (2)](center.md#1-background-and-normalization) gives the index $2h^\vee k$ with integer $k$ and $h^\vee\ge2$. On quotient groups a sufficient test on a simple factor is $2h^\vee/D>2$, where $D$ is the least common multiple of the denominators of the center pairings on the projected quotient subgroup. The formula in Center gives the divisibility. For instance the test works on $SO(2r+1)$, $r\ge2$, with the vector link representation and a simultaneous collar. It fails for the full quotient $PSU(n_c)$. We allow the [unchanged gauge collar](winding.md) whenever the index test is justified on that collar. For a product the factorwise test suffices even if the **sum** of two nonzero indices is two.

Use the probe $\chi(0)=\gamma(F)\cdot\lambda(0)$ and sinks $\chi(x),S_\mu(x)=\gamma(F)\cdot\gamma_\mu\lambda(x), T_\mu(x)= F_{\mu\nu}\cdot\gamma_\nu\lambda(x)$ with increasing planes in $\gamma(F)$. Lift both to a single spin chart containing the support of smooth nonnegative $f$ in $|y-\rho e_4|\le\rho/4$ and the probe. Use $\rho\le\ell/4$, $a\le\rho/16$, with $f$ nonzero somewhere on the mesh. In the ordered sink then probe matrix apply the traces $\operatorname{tr}(C\,\cdot)$ and $\operatorname{tr}(C\gamma_4\,\cdot)$ with index $i=1,2$. Sum with $a^4 f(ax)$, taking the central divergence (without dividing by the spacing) of each current in its sink. This gives $c_i,s_i,t_i$ respectively, where $t$ here is $\tau$ of Ward. Keep the *single* mass-dependent partition in all six. The measured mass and determinant are
$$
       \mathfrak m=\frac{P}{\delta},\qquad P=s_2t_1-s_1t_2,\qquad
                      \delta=c_1t_2-c_2t_1 .                       \tag{1}
$$
At $m=0$ the moment by moment cancellation $c_1=s_2=t_2=0$ holds. On invertible fields the separated kernel is chirality odd by the Ginsparg–Wilson relation. On a singular field the two chiral nullities in each simple block are even, and their difference is its index. Thus there are at least four zero modes in a singular block. The undivided two-row Berezin integral vanishes by degree. These arguments also hold with the center cuts removed if the same index test holds. Hence $\delta=-c_2t_1$ and $P=0$ exactly. The weighted current identity [Ward (3)](../overlap_antiperiodic_ward_dec25.md) follows by [BV (11)](bv.md) and the extra mass variation in its positive-exponent convention, or simply by using that same current divergence and defining the breaking to include the full remaining mass variation. No link or fermion argument of the probe meets that variation. This argument uses central differences, also on spatial directions.

## 2. The residue, including the harmonic curvature

At each **fixed** side, for $R=c_i,s_i,t_i$ and any fixed number $j$ of derivatives in $m$ at zero,
$$
        \lim_{g\downarrow0}g^{-2}\partial_m^j R_G
             =\frac d3 \lim_{g\downarrow0}g^{-2}\partial_m^j R_{SU(2)} .
                                                                    \tag{2}
$$
The residue itself requires no index restriction for (2). In particular it does not use a lower bound on a mass derivative or on a lattice Pfaffian away from the flat set. Take $g$ in the exponential of Regulator (1) on each side. A collar shift in the inverse coupling does not change this limit.

By [localization (2)](localization.md), all dominant flat data have trivial adjoint holonomies, so their spin shifts in the parallel frame are exactly the free shifts, still with the signs of the spin chart. On this set the free determinant of $D_m$ is independent of the holonomies and nonzero near $m=0$. Multiplying the Berezin coefficient by the common mass polynomial, taking derivatives and then dividing by the common nonzero constant term is legitimate in the limit. Equivalently take the finitely many coefficients **before** applying the formal quotient rule. The free contractions are scalar in color, and the free Pfaffian cancels in their normalization, also after differentiation. The retained color factor is the color trace of the two-clover covariance.

The linearized leaf has coefficient one on a parallel transported plaquette divided by four in the four-leaf average. The Gaussian part in plane indices $P,Q$ thus gives $d$ times the Fourier covariance of the clover curl with its zero mode deleted. It remains to compute the other part in the same units. By [Matrix (6)–(8)](matrix.md#4-curvature-distribution-for-all-factors) the independent constant two-form is $n^{-2}K_*$. Its law is invariant under signed axis permutations by the commutator change of variables, including in the logarithmic case. In particular the cross-plane inner products have zero mean and the six diagonal expectations agree. The radial identity there gives
$$
       \mathbb E\|K_*\|^2=2d,\qquad
       \mathbb E\langle K_{*,P},K_{*,Q}\rangle
                                =\frac d3\,\delta_{PQ}.             \tag{3}
$$
Thus the constant term is $d\,\delta_{PQ}/(3n^4)$ compared with $\delta_{PQ}/n^4$ in Ward. Taking the differences, traces and fixed finite sums proves (2). The argument uses the non-Gaussian zero-mode distribution on the full gauge integral and does not select trivial link holonomies by hand.

## 3. Generic nondegeneracy

For clarity write $\hat R$ for the leading residue of the **single-site** reading divided by $a^7$ for $c_2,s_2',t_2'$ and by $a^8$ for $t_1,s_1$, at $y=ax$ in the support. Write $\epsilon=(|y|/\ell)^2+a/|y|$. In the physical normalization of (2), [Ward (5)–(8)](../overlap_antiperiodic_ward_dec25.md) now give
$$
 \begin{aligned}
 \pi^4\hat c_2/d&=-24\,y_4/|y|^8+O(\epsilon |y|^{-7}),&
 \pi^4\hat t_1/d&=48/|y|^8+O(\epsilon |y|^{-8}),\\
 \pi^4\hat s_2'/d&=48\,y_4/|y|^8+O(\epsilon |y|^{-7}),&
 \pi^4\hat s_1/d&=O(\epsilon |y|^{-8}),\qquad
 \pi^4\hat t_2'/d=O(|y|^{-7}).
 \end{aligned}                                                      \tag{4}
$$
Indeed the half-overlap yields the vector symbol with principal part $-2i\slashed p/|p|^2$ and $-(D^{-1}-1)^2$ with principal scalar $4/|p|^2$ for the mass derivative. The omitted contact in the latter derivative is chirality odd or supported at coincidence for the indicated traces. The spin-plane sums in Ward use exactly these symbols. Color affects neither the dyadic remainders nor the spin traces after the division in (4). The harmonic term (3) lies within the indicated finite-period correction.

Under the index hypothesis $\partial_mP=s'_2t_1-s_1t'_2$ at zero. Consequently for fixed sufficiently small $\rho/\ell$ and $a/\rho$, with thresholds independent of $d$, the limits of $g^{-2}c_2$, $g^{-2}t_1$, $g^{-4}\partial_m P$ at $m=0$ have respective signs $-,+,+$ for all the admitted nonnegative tests. The weak-coupling slope of $\mathfrak m$ is $2+O((\rho/\ell)^2+a/\rho)$. The signs use $y_4\ge3\rho/4$ and the error bounds on the support before summing, so small values of the test do not matter.

At fixed mesh the undivided coefficients of $Z c_2,Z t_1$ and $\partial_m(Z^2 P)|_{m=0}$ are entire in $g^{-2}$ by compactness and finite exterior order. The vacuum is positive for every positive $g$. By the signs these entire functions are nonzero off discrete exceptional sets. Hence away from their union the interacting reading is defined, $\mathfrak m(0)=0$ and $\mathfrak m'(0)\ne0$. Along any countable family of nonconstant analytic coupling fits in one real parameter the excluded parameters have measure zero. A countable list of compact groups and representations is allowed in this selection if the fits share such an interval. No uniform lower bound on the determinant is inferred. The [running construction](simple_flow.md) uses this fact with its own interval for each fixed regulator.
