# Strict signed transversality of the two thermal mass-spinor projections

Use the [original unsplit condition RC](critical_mass_projected_ward_slope_window.md) on the one-antiperiodic Wilson torus at $g^2=K/\log N$, $K>0$. Its mass column is $c=(c_1,c_2)$, its differentiated supercurrent and mixing columns are $s=(s_1,s_2)$ and $\tau=(\tau_1,\tau_2)$. All three columns use the same physical signed vacuum, zero spatial momentum and original bare clovers. Write $\partial^c c_i(t)=[c_i(t+1)-c_i(t-1)]/2$. There exists $m_0>0$ such that at every sufficiently large $N$, for every $|m|\le m_0$ and every interior disjoint time $t$ with disjoint neighbors,

$$
 \Delta_\chi(t)=c_1(t)\partial^c c_1(t)-c_2(t)\partial^c c_2(t)
               =\det[c,s+2\tau],\qquad
 \operatorname{sgn}\Delta_\chi(t)=\operatorname{sgn}(N/2-t).        \tag{1}
$$

Here $\det[x,y]=x_1y_2-x_2y_1$. At $t=N/3$ the two measured vectors $c$ and $s+2\tau$ are therefore independent, including at every prescribed sea mass $m=-b/\beta$ for fixed $b>0$ and large $N$. At any zero of the actual Ward numerator $s_2\tau_1-s_1\tau_2$, its fitting determinant $\det[c,\tau]$ is nonzero **if and only if** $\tau\ne0$. This eliminates a separate pointwise determinant hypothesis at any numerator crossing where the mixing response is nonzero.

**Thermal frequencies of the actual projected full row.** Let $u=N/2-t$. For the full zero-momentum mass spinor projected onto positive temporal spin, write $A(u)=(c_2(t)+c_1(t))/2$. The [spin-reflected spectral representation](critical_mass_projected_ward_slope_window.md) gives $A(u)=\sum_{p\;\mathrm{transitions}}a_p e^{uE_p}$, where the index denotes a pair of physical transfer eigenstates and the projected spin component, $E_p$ is the real logarithm of their eigenvalue ratio, and $a_p\ge0$ is its midpoint squared-matrix-element weight including division by the genuine positive thermal partition. Reflection gives $(c_2(t)-c_1(t))/2=A(-u)$. These formulas interpolate the midpoint also for odd $N$. Positive injectivity of the physical transfer means that every nonzero squared matrix element has a strictly positive midpoint weight.

We verify that at least two distinct $E_p$ have positive weight for this particular spin projection, spatial sum and sea mass. Pad its open kernel at the two ends by the same fixed neutral factors as in the cited projection proof. Let $L_m$ be the original uniform time transfer in the boundary electric frame. One extra step on the left or on the right gives the two equally long open kernels $L_m X_\alpha$ and $X_\alpha L_m$, where $\alpha$ enumerates the spin outputs after the positive temporal projection. A common frequency would imply $L_mX_\alpha=e^E X_\alpha L_m$ for all $\alpha$ (with reciprocal if the ratio is ordered oppositely). If the whole projected row vanished the two kernels would vanish as well. It suffices to prove linear independence of the two kernel lists.

Test their two-by-two reflected Gram with a fixed positive mass $\mu$ on the exterior intervals and the original mass $m$ on both common marked intervals, *including the extra step*. The kernels just displayed are therefore unchanged. The [auxiliary exterior-mass test](critical_mass_full_reflected_ward_rank.md) and its [zero-momentum extension](critical_mass_projected_ward_slope_window.md) apply to every entry with its own time placement. At fixed $\mu>0$ in the indicated transfer interval the deterministic auxiliary gap gives exponential spatial summability at the bounded time offsets and the original signed auxiliary Gram tends to its flat layered Wilson–Maxwell value. At limiting marked mass zero, sending $\mu$ down to zero yields the free massless Gram also for these time shifts: the bound by the integrable spatial multiplier $1/W_s$ for local inverse entries and the summable separated spatial clover covariance are exactly those of the zero-momentum extension.

In that free Gram take a transverse photon and an opposing massless gluino at momenta near $k=h e_3$, in fine units for small fixed $h>0$. The explicit clover calculation in the projection proof gives nonzero overlap after **each** temporal spin projection on an open three-dimensional set: the leading vector is in one eigenspace of $i\gamma_0\gamma_3$, which anticommutes with $\gamma_0$. Its positive temporal projection has squared norm half its leading squared norm. Both time placements have the same nonzero matrix element there up to the one-step factor $e^{-E_{\rm B}(k)-E_{\rm F}(k)}$. The two positive free transfer energies tend to zero at $k=0$ and their sum is strictly increasing along the axis sufficiently near zero, by their free dispersion relations. Choose two small open patches with disjoint ranges of this factor. A nonzero linear polynomial cannot vanish on both patches. The free reflected quadratic form in the two placement coefficients is therefore strictly positive definite at a fixed disjoint gap. First fixing a sufficiently small $\mu$, and then a compact interval $|m|\le m_0$ by continuity of the gapped test, preserves this rank uniformly at all sufficiently large cutoffs. A vanishing linear combination of the actual open kernel lists would give a null vector for the auxiliary Gram, which proves their independence. Reinstating the true exterior gives the two distinct frequencies required above.

**Central difference and the zero criterion.** Differencing $A(u)$ with respect to the *lattice* time multiplies each term by $-\sinh E_p$. Differencing $A(-u)$ multiplies it by $+\sinh E_p$. Expanding (1) and exchanging the two transition labels gives exactly

$$
 \Delta_\chi
 =2\sum_{\substack{p,q\\\mathrm{thermal\ transitions}}}
  a_p a_q\,\sinh[u(E_p-E_q)]\,(\sinh E_p-\sinh E_q).                \tag{2}
$$

Absolute convergence follows from the four neighboring positive projected correlations. Strict increase of $\sinh$ and the two frequencies fix the sign for either side of the midpoint. The identity $S_0+2T_0=\gamma_0\chi$ interchanges the two original spin traces, giving $s+2\tau=(\partial^c c_2,\partial^c c_1)$ and the stated determinant orientation.

At any such interior time away from the midpoint, expand the actual mixing vector in this everywhere regular measured basis:

$$
 \tau=
 \frac{\tau_1\partial^c c_1-\tau_2\partial^c c_2}{\Delta_\chi}\,c
 +\frac{\det[c,\tau]}{\Delta_\chi}\,(s+2\tau).                       \tag{3}
$$

The first numerator equals $s_2\tau_1-s_1\tau_2$. At its zero $\tau$ is therefore exactly the second multiple of $s+2\tau$, which is nonzero by (1). This proves the equivalence, and where $\tau\ne0$ the RC mass is the ratio of the first coefficient in (3) to the second, with the original sign convention. All entries in (3) are signed observables in the actual sea and depend real analytically on the bare mass on the stated interval. Strictness of (1) alone does not imply that a real numerator zero exists or that $\tau$ is nonzero there.

**Size on the strict subpole thermal refinements.** At every $u\ge1/2$ the inequality $\sinh(uv)\ge2u\sinh(v/2)$ for $v\ge0$ and the difference-of-hyperbolic-sines identity in (2) give

$$
 \Delta_\chi(t)\ \ge\
       4u\,\big[A(1)A(-1)-A(0)^2\big].                              \tag{4}
$$

The bracket is the midpoint Gram determinant of the two one-step-padded kernel lists above. In the transfer eigenbasis their factors are the left or right transfer eigenvalue multiplying $X_\alpha$. The common extra padding divides their old midpoint weights by the product of the two eigenvalues, so the two diagonals are $A(1),A(-1)$ and the off-diagonal is $A(0)$. For odd periods one may use the positive fractional power in this spectral midpoint pairing.

Fix $0<b<b_{\rm pole}$ and the regular even mesobox refinements of the [signed subpole sheet estimate](critical_mass_subpole_ward_sheet.md). In this band the bracket has a lower bound $\exp[-o(N)]$, uniformly for $-b/\beta\le m\le0$. Here are the details needed for this stronger statement. Divide each source by $g$ initially. For a unit pair of placement coefficients take the corresponding linear combination of the two positive-spin kernel lists. In its independent test insert the same two coefficients and the transported fourth-order spatial gluino filter $[\sum_{i\;\mathrm{spatial\ axes}}(1-\cos k_i)]^2$. The [fixed-gap filtered mixed and test Grams](critical_mass_signed_window_zero_momentum.md), with the strict-subpole two-sheet bound, converge to their free values for the two placement matrices and hence uniformly on this unit coefficient sphere. At every fixed $\varepsilon>0$ take the two disjoint small free momentum patches already used, both now at energies below $\varepsilon$. The filter is strictly positive there. The mixed free pairing with this test is a positive spectral integral of the filter times the absolute square of the placement polynomial, since a single opposite spatial momentum runs in the gluino line. The integral on the two patches gives $c_\varepsilon e^{-\varepsilon l}$ uniformly in unit coefficients at any fixed integer exterior gap $l\ge1$. The free test-square pairing is bounded above by a constant uniform in $l\ge1$ by its gap-one integral at infinite time. Signed reflected Cauchy–Schwarz consequently gives a lower $c_\varepsilon' e^{-2\varepsilon l}$ in lower limit for the actual unfiltered norm of each unit placement combination, uniformly on that sphere and the stated mass interval. The actual unfiltered upper at a fixed initial gap is uniform by the [full spatial profile bound](critical_mass_full_current_spatial_profile.md), also for the finite extra placements.

Each such unfiltered quadratic norm is log-convex in the gap by the positive transfer spectrum, including real interior interpolation. From the upper at the initial gap and the lower at a sufficiently large fixed $l$ its forward secant slope is at least $-3\varepsilon$ eventually. Log-convexity carries that lower slope to the midpoint, uniformly for every unit coefficient pair. Thus the two-by-two midpoint Gram has least eigenvalue at least $\exp[-O(\varepsilon N)]$ eventually. Restoring the factor $g^2$ costs $o(N)$ in the logarithm. Letting $\varepsilon\downarrow0$ proves the claimed lower for both eigenvalues, and hence for their product. At any fixed interior fraction strictly before the midpoint the actual $c_1,c_2$ and their central differences also decay faster than every inverse power in this band by the separated odd bound, which allows the two neighboring physical gaps. For $\Delta_\chi$ these conclusions combine to give

$$
  N^{-1}\log\Delta_\chi(t)\longrightarrow0,\qquad
            N^a\Delta_\chi(t)\longrightarrow0\quad(a>0).
$$

In particular the denominator of the two analytic coordinates (3) has subexponential cost at the original $t=N/3$ on the entire strict subpole interval. Its positivity at general prescribed negative masses follows already from (2); the uniform size estimate just proved uses the strict subpole signed sea.
