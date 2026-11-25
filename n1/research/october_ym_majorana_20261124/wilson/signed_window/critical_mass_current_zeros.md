# Wilson hopping-current sources across Pfaffian zeros at every prescribed mass

Retain the adjoint Wilson–Majorana Pfaffian $P_m$ on the original thermal lattice, with periods at least three, Haar gauge measure and Wilson weight $w=e^{-\beta E}$. Let $Z_{\rm abs}=\int |P_m|w\,dU>0$, and let $\mathbb P_{\rm abs}$ be this probability after normalization. For a single oriented fine bond $e$ use left or right multiplication of its fundamental link by $\exp(sX)$, where $X$ is a Lie algebra generator with $X^2=-I_2$ and $s$ is real. Its directional derivative on the fermion polynomial is $X_e$. Independently marked links refer to displacement of the original Wilson operator only. All other links, the gauge action and the thermal seam are retained. Where the Pfaffian is nonzero the original hopping-current contraction is

$$
        (X_eP_m)/P_m=\tfrac12\operatorname{Tr}(D_m^{-1}X_eD_m).
$$

In the original Grassmann integral $X_eP_m$ inserts the bilinear $-\lambda^TC(X_e D_m)\lambda/2$ into the exponent convention $-\lambda^TCD_m\lambda/2$. Higher derivatives insert the ordered derivatives of that same Grassmann exponential, including every coincident-link contact. They are complementary polynomials at the original zeros. Uniformly in every real prescribed mass, volume, marked bond and generator, the actual first current satisfies

$$
 \mathbb P_{\rm abs}\left( |X_eP_m/P_m|>u\sqrt{1+\beta}\right)
     \le \min(1,C/u^2),\qquad u>0 .                                 \tag{1}
$$

Assign any value to the quotient on its absolute-vacuum null set. For $k\ge0$, arbitrary ordered marks (including repeated marks) and every measurable joint spacetime event $A$,

$$
 \frac{\int_A |X_{e_k}\cdots X_{e_1}P_m|w\,dU}{Z_{\rm abs}}
   \le [C\sqrt{1+\beta}]^k\,\mathbb P_{\rm abs}(A)^{2^{-k}}.         \tag{2}
$$

Thus even in the presence of the first singular pair all these source numerators are uniformly integrable in the normalized absolute ensemble after their indicated current scaling. For the original signed normalization multiply (2) by exactly $Z_{\rm abs}/Z_m$. The ratio is finite in the physical transfer interval, and its [proved upper bound](critical_mass_contractive_cofactors.md) is extensive at a general $|m|\le M/\beta$. The estimate also applies after extending the event to all auxiliary compact variables by the original normalized gauge transitions. These may be arbitrary history spectators: integration over those variables replaces its indicator by a fine function in $[0,1]$, and the indicator estimates extend to such weights by layer cake and concavity. The argument uses the original unpinned vacuum and its actual hopping-current contact polynomials.

**One conditional orbit.** Fix the other bonds and disintegrate Haar of the selected link along circles $s\mapsto\exp(sX)U_0$ (or the right action). At fixed orbit the original Wilson conditional weight is a common positive constant times $e^{\xi\cos(s-s_0)}$, with $0\le\xi\le6\beta$, since at most six plaquette terms are fundamental traces linear in the varying quaternion coordinates. Translate $s_0$ to zero. The restricted physical Pfaffian is a trigonometric polynomial $f(s)$ of a fixed numerical degree at most $D$, independent of the lattice or other bonds. Indeed only the blocks at the two ends of the edge change, their entries have fundamental degree two, and every Pfaffian term uses those site indices only a bounded number of times. One may use $D=48$ from the 24 affected spin-color coordinates. Every preceding Lie differentiation on these or other bonds preserves the same finite representation space on the selected link, because it differentiates a linear substitution on its quaternion coordinates. Thus the same assertions hold with $P_m$ replaced by any successive derivative $F$.

Set $h=(1+\xi)^{-1/2}$. Write a non-identically-zero orbit polynomial as $f(s)=c e^{-iDs}\prod_{l=1}^{d}(e^{is}-z_l)$ with $d\le2D$, allowing zero roots. Its absolute orbit partition has the lower bound

$$
 \int_{-\pi}^{\pi} |f(s)| e^{\xi\cos s}\,ds
       \ge c_D e^\xi h |c|\prod_{l=1}^d (h+|1-z_l|).                \tag{3}
$$

To see this, restrict to $|s|\le h$, where the exponential is at least $e^{\xi-1/2}$. Roots with $|1-z_l|\ge 2h$ already obey $|e^{is}-z_l|\ge |1-z_l|/2$. For each other root discard the arcs with $|e^{is}-z_l|<\epsilon h$. A chord ball of radius $\epsilon h<1/4$ intersects the unit circle in total length at most $C\epsilon h$, uniformly in its center (any two points in the intersection have chord distance at most $2\epsilon h$). Choose $\epsilon$ small relative to $D$; a set of length at least $h$ survives, with every factor bounded below by a fixed multiple of $h+|1-z_l|$. This proves (3), including a constant $f$.

Away from the roots, $|f'/f|\le D+\sum_{l=1}^{d}|e^{is}-z_l|^{-1}$. For $u\ge2D+1$ the event $|f'/f|>u/h$ therefore requires some root within $4Dh/u$. Increase the fixed lower cutoff for $u$ so this chord radius is at most $1/4$. For that root its admitted arc length is at most $C_D h/u$, and the root factor there is at most $C_D h/u$. All other factors satisfy $|e^{is}-z_j|\le(1+|s|/h)(h+|1-z_j|)$. On $|s|\le\pi$ one has

$$
 \sup_s (1+|s|/h)^{2D}e^{-\xi(1-\cos s)}\le C_D.
$$

This follows from $1-\cos s\ge 2s^2/\pi^2$ for $\xi\ge1$, and bounded $|s|/h$ otherwise. Dividing this event integral by (3) and using $h+|1-z_l|\ge h$ gives $C_D/u^2$ after summing over the at most $2D$ possible roots. Enlarge the constant for smaller $u$. A conditional orbit on which $f$ is identically zero also has $f'$ identically zero. Combining the orbits with their own absolute partitions and using $h^{-1}\le\sqrt{1+6\beta}$ proves (1), also for any $F$ of the same degree under its own absolute weight.

**Mixed currents and physical normalization.** For the absolute measure of any such $F$ normalize its total mass, apply (1), and integrate the smaller of its $A$-probability and the bound $C/u^2$ over $u$. Restoring that mass gives

$$
 \int_A |X_eF|w\,dU\le C\sqrt{1+\beta}
      \left(\int_A|F|w\,dU\right)^{1/2}
      \left(\int |F|w\,dU\right)^{1/2} .                            \tag{4}
$$

A nonzero polynomial on the connected product of gauge groups has a zero set of Haar measure zero; if $F$ vanishes identically the left side is zero. Iterating (4), with and without $A$ at every preceding order, gives (2). For $k=1$ the normalized contraction has every absolute moment of order $0<q<2$ bounded by $C_q(1+\beta)^{q/2}$. Equation (4) controls explicitly the exceptional contribution of a rare near-zero stratum under the actual absolute measure, irrespective of the number of other small singular pairs. It controls the bond current traced against $X_eD_m$; an arbitrary ordinary two-gluino row has no such derivative identity.

At $A$ equal to the whole space the bound is simultaneous in every derivative order. For finitely many specified ordered independent group displacements with complex parameters $s_i$, the sum of the integrals of absolute Taylor coefficients times $\prod_i|s_i|^{k_i}$ of the complete unnormalized Wilson source is therefore bounded by

$$
       Z_{\rm abs}\,\exp\!\left(C\sqrt{1+\beta}\sum_i|s_i|\right).
$$

Here the Taylor coefficients include $1/\prod_i k_i!$; consecutive displacements of the same link use the indicated group order. This bound uses one absolute vacuum at all orders, with its original signed conversion cost occurring once. The scalar Ward mass and the average sign at that mass are separate quantities.

**Actual sign-changing fibers.** For $0<\delta\le(1+6\beta)^{-1/2}$ rotate just the chosen link by angles $|s|\le\delta$. Let $A_\delta$ be the event that this arc from the given configuration encounters any real zero of its restricted nonzero Pfaffian. Uniformly in the mass,

$$
 \mathbb P_{\rm abs}(A_\delta)\le C(1+\beta)\delta^2,
 \qquad
 0\le \frac{\int[|P_m(U_\delta)|-\operatorname{sgn}(P_m(U))P_m(U_\delta)]w(U)\,dU}{Z_{\rm abs}}
       \le C(1+\beta)\delta^2 .                                    \tag{5}
$$

Here $U_\delta$ is the actual configuration rotated by $\delta$ on the given link, with the original Wilson weight still evaluated at $U$. For a real circle root $z_l=e^{ir}$ the starting angle on $A_\delta$ has circle distance at most $\delta$ from $r$. Its root factor in either $|f(s)|$ or $|f(s+\delta)|$ is at most $2\delta$. Its possible starting angles have length at most $2\delta$. Every other shifted factor is at most $(2+|s|/h)(h+|1-z_j|)$ since $\delta\le h$. The same weighted bound and orbit denominator (3) give $C\delta^2/h^2$ for both integrals on this event. Off this event the two oriented polynomial values have the same sign. Identically zero orbits give zero throughout. This proves both statements with the physical orientation and the actual sign.

The one-bond quadratic gauge variation of the absolute vacuum consequently has a controlled positive term supported on its true nodal set. Along every non-identically-zero real orbit, distributional derivatives give

$$
 (|f|)''=\operatorname{sgn}(f)f''+2\sum_{r\;\rm simple\ circle\ zeros}|f'(r)|\,\delta_r .
$$

A multiple zero contributes no derivative jump. At a simple root the derivative has modulus $|c|\prod_{j\ne l}|e^{ir}-z_j|$. Its weighted value divided by (3) is at most $C/[h(h+|1-z_l|)]\le C/h^2$ by the same Gaussian bound, uniformly even with other roots nearby. The sum has at most $2D$ terms. Thus after reassembling the orbits the positive nodal term, evaluated on any test of supremum at most one with the physical Wilson weight, is bounded by $C(1+\beta)Z_{\rm abs}$. This one-bond formula holds even when the full real nodal set has singular strata.
