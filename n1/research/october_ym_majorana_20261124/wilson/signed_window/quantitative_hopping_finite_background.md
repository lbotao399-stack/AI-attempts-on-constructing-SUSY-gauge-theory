# Quantitative accumulated response for a finite non-Abelian background

Keep the original signed window, $g^2=K/\log N$, $|m|\le C_0 g^2$, and ordered hopping response $\Gamma_N(sA;R)$ of the [finite-amplitude theorem](uv_hopping_finite_amplitude.md). Fix a real $s$ and smooth compactly supported $A$ satisfying its continuum zero-mode exclusion (1). For any $R\to\infty$ with
$$
                          g R^{10}\log(1/g)\longrightarrow0,          \tag{1}
$$
one has, with the genuine original signed orientation,
$$
 \Gamma_N(sA;R)=\Gamma_\infty(sA;R)+o(1)
 = \frac{\log R}{12\pi^2}
    \int_{\mathbb R^4}\sum_{\substack{\mu<\nu\\{\rm coordinate\ planes}}}
                   -2\operatorname{tr}_{\bf2} F_{\mu\nu}(sA)^2\,d^4x
           +c(s,A)+o(1).                                            \tag{2}
$$
Here $\Gamma_\infty$ is the full finite supported response of the free infinite Wilson lattice, and $c(s,A)$ is independent of $R$. In particular the non-Abelian finite-step formula holds at $R=(\log N)^{1/20}/\log\log N$, and the accumulated length in logarithmic units obeys $\log R/\log\log N\to1/20$. This is a quantitative physical-running window for the complete induced matter action.

**All moment orders on the positive good event.** In the [quantitative inverse estimate](quantitative_hopping_scale_interval.md), the absolute vacuum face bound is in fact an exponential moment, $\mathbb E_{\rm abs}\exp(c\|U_P-I\|^2/g^2)\le C$, by the [signed one-face calculation](rooted_plaquette_reflection.md). Thus its $L^p$ chord, for any $p\ge2$, costs $C\sqrt p\,g$. The rooted tree telescoping carries over unchanged. In the scalar positive kernel estimate, the $L^p$ norm of the square root of the quadratic form in the random envelope is bounded by the same square root applied to its pointwise $L^p$ norms: expand against the entrywise nonnegative kernel, then use the triangle inequality in $L^{p/2}$ and Hölder for each pair. Therefore for each inverse entry in the source box on the good event, its difference from the free entry costs
$$
 C_A\{L^{-1}+\sqrt p\,g L+(\sqrt p\,g(1+R)+|m|)\log(2L)\}
              \le C_A\sqrt{p g},\qquad L=\lceil g^{-1/2}\rceil .
$$
Each marked rooted-link chord costs $C_A\sqrt p\,g(1+R)\le C_A\sqrt{pg}$. Take the maximum $M$ of the finitely many link chords and inverse-entry differences in a box of fixed physical size in $R$ units, and put $M=0$ off the good event. Fixed spin and color dimensions only affect constants. The $L^p$ estimates, Markov's inequality optimized over $p$, and the number of entries show that for $u\ge C_A\sqrt g$,
$$
                  \Pr_{\rm abs}(M>u)\le C_A R^8 e^{-u^2/(C_A g)}.    \tag{3}
$$

**Real deformed integral on an ordinary good configuration.** Compress original and free inverse matrices $G_U,G_0$ to the support box, retaining both endpoints of each affected link. Write $V_U,V_0$ for their true, finite Wilson hopping changes with the same fixed source $B(sA;R)$. The free reference $G_0$ is massless; the original change of gauge hopping is independent of $m$. At any good configuration the normalized local Grassmann insertion is the polynomial square root of $\det(I+G_U V_U)$ fixed at the identity source. More explicitly, expansion of the exponential of its antisymmetric quadratic change gives a polynomial in the local skew covariance $G_U C^{-1}$ and the local skew perturbation $C V_U$. This polynomial squares to the displayed determinant, by the finite Grassmann identity, and the identity extends to all skew covariances and perturbations by polynomial continuation. This fixes the sign without taking square roots configuration by configuration.

Uniformly at fixed $s,A$, $\|V_U\|,\|V_0\|\le C_{A,s}/R$ and $\|V_U-V_0\|\le C_{A,s}M/R$, since the difference at a changed hop contains one factor $B-I$ and one original rooted-link chord. On the support of dimension $C_A R^4$, $\|G_U-G_0\|_{S_2}\le C_A R^4 M$, and $\|G_0\|\le C_A R$ by the row and column sums of (2) in the all-degree theorem. On the line interpolating the two skew covariances and the two skew perturbations, let $H(t)$ be their corresponding inverse-times-hopping product, $0\le t\le1$, from the free to the original one. Provided $M\le1$ its derivative satisfies
$$
    \|H'(t)\|\le C_{A,s} R^3 M,\qquad
    \|H'(t)\|_{S_1}\le C_{A,s} R^5 M .
$$
For the first-factor derivative use the preceding Hilbert–Schmidt bound times $C/R$, then $\|D\|_{S_1}\le\sqrt{\operatorname{rank}D}\|D\|_{S_2}$ for its trace norm. The term $G_0(V_U-V_0)$ costs at most $CM$ in operator norm and $CR^4 M$ in trace norm; the cross term costs at most the same bounds as the first-factor term when $M\le1$. These estimates hold also with the local charge matrix factors in the polynomial formulation.

By the compact $S_8$ convergence in the finite-amplitude theorem and the nonzero-mode assumption, $\|(I+H(0))^{-1}\|\le C_{A,s}$ eventually. If $M\le c_{A,s}R^{-3}$ with a sufficiently small fixed $c_{A,s}>0$, all the interpolated matrices $I+H(t)$ remain invertible with uniformly bounded inverse. Logarithmic differentiation of the local polynomial square root gives half of $\operatorname{Tr}[(I+H(t))^{-1}H'(t)]$. Its integral bounds the deviation of the original local ratio divided by its strictly positive free value from one by
$$
                             e^{C_{A,s}R^5 M}-1.                      \tag{4}
$$
The continuations use only the square polynomial identity and the explicitly zero-free interpolation, so (4) applies also if the chosen continuum field has other amplitudes with a zero mode along its ray. Original and free complex matrix conventions give the same absolute-error estimate.

The expectation of (4) tends to zero under (1). In (3) take $u_0=C'_A\sqrt{g\log(2R)}$ large enough to dominate the prefactor, giving $\Pr(M>u_0+v)\le e^{-v^2/(C_Ag)}$ for $v\ge0$. Integration of the tail of $e^{C R^5(M-u_0)_+}$ costs $1+O(R^5\sqrt g\exp(C'R^{10}g))$. Both $R^5 u_0$ and $R^5\sqrt g$ tend to zero by (1).

**Both exceptional contributions before taking a logarithm.** On the rest of the good event bound the absolute local ratio by $(1+C_{A,s}/(R d_0))^{C_A R^4}$ from the determinant and the accretive inverse norm $2/d_0$. Divide by the positive free local ratio, bounded below by $e^{-C_{A,s}(1+R^4)}$ in the finite-amplitude theorem. By (3) this exceptional relative contribution is at most
$$
       C R^8\exp\{C_{A,s}R^4\log(1/g)-c_{A,s}/(g R^6)\}=o(1)
$$
by (1).

On the original bad event expand the changed Pfaffian directly (without dividing by the original background Pfaffian) in its local hopping perturbations. The [exceptional comass proof](sign.md) for $2k$ unit source rows bounds each bad complementary-minor integral relative to the vacuum by $C\varepsilon(2/d_0)^k$; its exceptional probability is uniform in $k$. All terms are bounded by these comasses times their perturbation entries. There are at most $C_A R^4$ distinct perturbed quadratic entries in a fixed spin-color basis and at most $C_A R^4$ bilinears in a nonzero product. Expanding the finite exponential costs at most $\exp(C_A R^4\log(2R))$ possible ordered terms, even ignoring the factorial and using only a fixed bound on each perturbation entry. The total divided by the free value is thus at most
$$
       \varepsilon\exp\{C_{A,s}R^4[1+\log(2R)+\log(1/g)]\}=o(1),
$$
since $\varepsilon\le C e^{-c_K(\log N)^2}$ and (1) holds. This comparison includes the exact singular backgrounds. On the good event the vacuum weight has its positive orientation and absolute and signed normalizations agree to $O(\varepsilon)$. Integrating (4) and adding the two exceptional estimates proves that the actual normalized source ratio divided by the free one tends to one. It is consequently positive eventually, and their real effective actions differ by $o(1)$.

Finally, the free proof of the [non-Abelian source formula](uv_hopping_nonabelian_source.md) determines each of the finitely many subtracted traces in the [regularized determinant](uv_hopping_finite_amplitude.md) through its constant term plus $o(1)$. Their logarithmic coefficient is the displayed complete curvature square, and the nonzero limiting regularized determinant adds a finite constant. Hence the absolute free expansion in (2), as well as its fixed-scale difference, holds under (1).
