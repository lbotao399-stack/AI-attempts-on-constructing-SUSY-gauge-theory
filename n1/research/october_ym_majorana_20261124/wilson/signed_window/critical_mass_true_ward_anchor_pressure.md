# A sharper pressure scale for the exact one-third-period Ward denominator and numerator

In the [exact-time mass anchor](critical_mass_true_ward_mass_anchor.md), with all of its mass, time and cutoff quantifiers, the conclusion strengthens to

$$
    |\log|\tau_1||+|\log|B||+|\log|D||
                    \le C V\beta^{-1/6}(1+\log\beta)^2 .             \tag{1}
$$

The same upper holds for the absolute logarithm of the fitted mass. All quantities have the original signed thermal normalization, at exactly $t=N/3$.

**Local resolvent comparison.** Retain the original normalized rational function $H_N(z)$, the pure action cutoff, and the interpolation of the original and flat Wilson matrices in that proof. Put $r=\beta^{-1/12}$. For $\operatorname{Re}z>r/4$ the Hermitian part of the interpolant at zero mass is $W_\alpha=(1-\alpha)W_{\rm flat}+\alpha W_U$, with $\alpha\in[0,1]$. It dominates half of one of the two half-Laplacians, whichever coefficient is greater. Thus the diagonal site blocks of $(W_\alpha+\operatorname{Re}z)^{-1}$ have norm at most $C[1+1/(V r)]$ by the periodic scalar diagonal heat bound, also for any compact unitary $U$. The interpolated Wilson inverse factors through these two inverse square roots with a contraction in between by accretivity, including at complex mass. Cauchy–Schwarz therefore bounds **every** two-site inverse block by $C$, uniformly in $\alpha$. The logarithmic derivative of the determinant pairs just these fixed-size blocks with the individual changed hops. The tree-frame estimate for their sum now gives $CV\beta^{-1/4}$ on the pure good event. For $|z+4|>20$ the simple global inverse bound suffices as before. All rough-field, spatial-profile and compensating-power estimates of the original theorem remain valid. In particular the upper throughout that same exterior union, including infinity, improves to

$$
                        \log|H_N(z)|\le U=C V\beta^{-1/4}+CN .       \tag{2}
$$

The same local comparison for the vacuum at the positive mass $1/\beta$ has a bounded diagonal estimate $C(1+\beta/V)$. The rough event is absorbed as in the original proof. Monotonicity from mass zero and the flat harmonic comparison then give

$$
       \log[(Z_0/Z_{\rm g})/Q_N(0)]\le C V\beta^{-1/4},             \tag{3}
$$

since $\log[Q_N(1/\beta)/Q_N(0)]\le C V/\beta$ by the thermal momentum sum of $1/W$.

**Harmonic measure on the accessible mass half-plane.** The fixed finite chain out of the regular point at infinity in the original proof supplies some $z_0$ in a fixed compact disk of positive real parts with $\log|H_N(z_0)|\ge-C(U+N)$. In the half-plane $\operatorname{Re}z>r/4$ define

$$
                 G(z)=\log\left|\frac{z+3r/2}{z-2r}\right| .          \tag{4}
$$

This is its positive Green function centered at $2r$. It vanishes on the vertical boundary and at infinity. On $|z-2r|=r/4$ its supremum is bounded by an absolute constant $C_0$; on the compact disk of the point $z_0$ it is at least $c r$, by the difference of the squared numerator and denominator distances. Let $J$ be the supremum of $\log|H_N|$ on the small closed disk. On the complement of that disk, the harmonic function $U-(U-J)G/C_0$ majorizes $\log|H_N|$ by the maximum principle. It is at least $J$ on the small circle and is $U$ on the other boundary, including at infinity. Evaluating it at $z_0$ gives some $|z_*-2r|\le r/4$ with

$$
                  \log |H_N(z_*)|\ge -C(U+N)/r .                    \tag{5}
$$

In particular $\operatorname{Re}z_*/|z_*|$ has an absolute positive lower bound.

Let $A$ be the massless free scalar tangent of the [anchored pressure theorem](critical_mass_anchored_normalization.md). Along the segment from zero to $z_*$, each flat eigenvalue obeys $|\lambda+s z_*|\ge c|\lambda|$ for $0\le s\le1$: its real part is nonnegative and the argument of $z_*$ stays in a fixed cone strictly inside the right half-plane. The thermal massless free inverse has squared Hilbert–Schmidt norm $O(V)$, by summation of $C/|p|^2$ at small momenta. The second-order Taylor integral of the flat log determinant on that segment is therefore $O(V r^2)$; its linear term differs from $A V z_*$ by $O(Vr/N)$ as in the anchored theorem. Combining (3)–(5) with the compensating powers gives for each authentic polynomial $P_N$ and its $k$ of the original proof

$$
 \log\left|\frac{P_N(z_*)e^{-k A V z_*}}{(Z_0/Z_{\rm g})^k}\right|
                    \ge -C[V r^2+(U+N)/r]\ge -C V\beta^{-1/6}.     \tag{6}
$$

**A shrinking disk with its linear pressure removed.** On the whole disk $|z|\le40r$ the left expression in (6) has logarithmic upper at most $CV\beta^{-1/6}(1+\log\beta)$. To check this without a signed complex probability use the real comparison mass $v=1/\beta$ on every field. Its inverse $G_v=(D_0+v)^{-1}$ satisfies $\|G_v\|_{\rm HS}^2\le C V(1+\log\beta)$ by the scalar heat count for $W+v$ and singular-value min–max. On $E\le JV/\beta$ the [rooted per-site trace comparison](critical_mass_anchored_normalization.md) gives

$$
                 |(2V)^{-1}\operatorname{Tr}G_v-A|
                                      \le C_J\beta^{-1/2}(1+\log\beta).       \tag{7}
$$

Indeed take the comparison resolvent at mass $s=\beta^{-1/2}$. The exact per-root subtraction uses only the action cap for the squared displaced hop differences and the squared Hilbert–Schmidt bound for $G_s$, now deterministic. From $G_s$ to $G_v$ resolvent subtraction in the trace costs $C V s(1+\log\beta)$ by the two Hilbert–Schmidt bounds. The two flat masses are compared to the free massless trace by the thermal flat bound above. Thus (7) requires no pointwise inverse of $D_0$ and no positive spectral event for this argument.

In the positive determinant regulating a complementary two-row tensor at $z$, conjugate by $G_v$ exactly as in (7) of the original anchor proof with regulator $v$. The term linear in $z-v$ is $\tfrac12\operatorname{Re}[(z-v)\operatorname{Tr}G_v]$, where the trace is real by $\gamma_5$-Hermiticity. The quadratic terms cost at most $C V (r^2+v^2)(1+\log\beta)$. Using (7) on the good event, its normalized integral therefore costs $A V\operatorname{Re}(z-v)+ C V r^2(1+\log\beta)$ in the logarithm, relative to $Z_v$, up to factors polynomial in $N$. The signed real derivative bound gives $|\log(Z_v/Z_0)|\le CVv$, which is smaller than the allowed error. On the complement the bare two-row tensor costs at most a fixed constant to power $V$ in the pure integral, while $Z_0/Z_{\rm g}\ge e^{-C V}$ by the ordinary thermal vacuum pressure. Even after the displayed tangent is removed, the pure exponential action tail absorbs this contribution by a large fixed $J$. Apply this single-row estimate to the two independent factors of each product to obtain the claimed upper.

Finally use (6) and this upper on the scaled disk $w=z/r$. The same real-interval Jensen–Harnack argument and Jacobian $r\beta^p$ in the exact-time theorem give the asserted lower after paying one more factor $1+\log\beta$ for the summable exceptional sets in the fixed displacement $c$. At the measured real masses the signed vacuum response differs from its linear reference by at most $C V/\beta$, which is absorbed in (1). The estimate bounds the magnitude at a.e. displacement and preserves the question of a numerator sign crossing.
