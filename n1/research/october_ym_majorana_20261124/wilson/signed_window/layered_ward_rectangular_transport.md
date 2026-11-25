# Rectangular transport in the true shrinking-mass Wilson Ward test

In the [complete zero-momentum Ward comparison](critical_mass_zero_momentum_ward_rate.md), the full auxiliary signed three-current Gram converges to its specified massless Maxwell–Wilson value with the original marked operators and no extra factors on their gluinos, for

$$
 \mu=C_b|m_N|+\beta^{-1/5}(\log\beta)^\rho,\qquad \rho>6/5,
 \qquad \beta=4/g^2=4\log N/K,
$$

at every prescribed $m_N\to0$. Here $b$ counts the fixed set of marked time sheets, $C_b$ is the temporal-telescoping constant and $\mu$ is the exterior mass. In particular the original all-gap log bound from that comparison holds with stiffness term $\beta^{-1/5}(\log\beta)^\rho$, or $\beta^{-\alpha}$ for each $\alpha<1/5$. This result concerns the complete auxiliary physical correlator itself as well as the lower bound after restoring the original exterior transfer.

**The area of a narrow rectangle.** Start with its long direction any original spatial axis $j$, and take its width one along any other coordinate $i$. Give the auxiliary layered theory an ordinary thermal spin seam along $j$, retaining every other desired spatial seam. The mass is constant along this new thermal direction. Its transfer is positive with the same slice weight at every time, including for an original plane involving the layered coordinate. For length $0\le r\le N$ write $C(r)$ for the expectation of half the fundamental trace of the rectangle. In the rotated physical transfer, the multiplication by the one-link fundamental transport at an initial time is an isometry $A$ from the neutral Hilbert space to the sector with one static fundamental and one static dual at the two edge endpoints. Indeed its two external indices comprise the matrix $U_i/\sqrt2$ of Hilbert–Schmidt norm one, and the endpoint gauge transformations act in the indicated representations. Let $T$ and $T_{2}$ be the original positive transfers restricted to these two sectors. The trace with $A$ and $A^*$ inserts the two static parallel transports along the rectangle's long sides. Temporal gauge leaves their two endpoint Gauss projectors on restoring the seam, giving exactly

$$
 C(r)=\frac{\operatorname{Tr}(T^{N-r}A^*T_{2}^{r}A)}{\operatorname{Tr}T^N}.
$$

Equivalently expand the two Gauss projections and restore the temporal links on the two lines; the external color contraction is $\operatorname{tr}_{\mathbf2} U_\square/2$, including the oppositely oriented return. This positivity concerns the charged transfer on one interval only; no comparison of charged and neutral partition functions is needed. Its eigenbasis expansion has nonnegative coefficients and is log convex in integer $r$. Also $C(0)=1$. The rotated one-plaquette exponential moment yields $C(1)\ge1-C/\beta$. Thus $C(r)\ge C(1)^r\ge1-Cr/\beta$ for all sufficiently large $N$. In this auxiliary theory the Pfaffian is positive on each gauge history, because of the common lower numerical-range bound. Consequently the squared fundamental chord has mean at most $C r/\beta$. Returning the spin seams to the original ones preserves this upper bound: the [pointwise auxiliary seam comparison](critical_mass_zero_momentum_ward_rate.md) is a relative $1+o(1)$ comparison for either normalized positive vacuum and hence for nonnegative tests. The fixed multiple of the squared fundamental chord bounds the adjoint chord in the same estimate. The temporal gap and the derivative requirement of that comparison hold for the displayed $\mu$.

**The tree error.** In every four-dimensional box of the translated partition put the original temporal coordinate first in its ordered tree and the three spatial coordinates later. For an internal edge in direction $i$ the tree loop commutes this edge through each of the later coordinate segments. Each such commutation produces one (possibly inverse or conjugated) width-one rectangle whose long axis $j$ is spatial, of length at most $2l$. There are at most three such rectangles. Subadditivity of the chord under group multiplication, unitary conjugation and the preceding bound give, uniformly for every internal edge at every fixed box position,

$$
 \mathbb E\|U'_e-I\|^2\le C l g^2 .
$$

Here $U'_e$ is the original link in the adjoint tree gauge. A clover coefficient $F_y$ includes its original $1/g$ normalization. The uniform plaquette exponential bound and the finite clover sum give $\mathbb E e^{c|F_y|^2}\le C$, including the attached bounded spatial or temporal transports. For any bounded chord squared $X$ with mean at most $u<1/2$, splitting at $|F_y|^2=C'\log(1/u)$ and using the exponential tail gives $\mathbb E(X|F_y|^2)\le C u(1+|\log u|)$. This uses no independence. The random translated partition gives probability $C/l$ of crossing a box boundary; conditioning on that partition first and using the uniform second clover moment bounds its contribution by $C/l$. With $l=\lceil g^{-1}\rceil$, the estimate replacing (4) in the full source proof is therefore

$$
  \big(\mathbb E\|U'_e-I\|^2 |F_y|^2\big)^{1/2}
                       \le C g^{1/2}(1+|\log g|)^{1/2}.
$$

The same bound on a finite path in one box, with the boundary probability for its fixed length, tends to zero. It therefore also suffices for the fixed-offset Fourier covariance convergence there. The temporal inverse, the spatial row-sum kernel and the comparison of the *complete original* two-source matrix now give absolute resolvent error at most

$$
 C_b g^{1/2}(1+|\log g|)^{1/2}\mu^{-5/4}(1+|\log\mu|).
$$

With the displayed exterior mass this tends to zero: the powers of $\beta$ cancel at the lower endpoint and the remaining logarithmic power is at most $3/2-5\rho/4<0$. The fixed-time free multipliers and the positive spatial clover Fourier measure pass to their joint limit by the same small-ball argument. Thus the full auxiliary Gram converges, the two independent free-shell tests retain their strict lower bound, and [the original exterior transfer comparison](critical_mass_zero_momentum_ward_lower.md) costs $C_d[N^4|m_N-\mu|+N^3+N\log N]$ in the absolute all-gap logarithms. No power lower for the original physical mass column or sign for the soft-mass numerator is asserted.
