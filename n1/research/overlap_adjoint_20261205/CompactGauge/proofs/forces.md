# Ordered physical edge forces

## The two pieces

Use the [elementary tests and ball](endpoints.md). In a grid edge
$e$ of $b$ fine bonds let $P_j=U_0\cdots U_{j-1}$ be the prefix.
For an orthonormal-frame direction $v$ at its start with $|v|\le1$
use the divergence-free lift

$$
 L_e(v)=b^{-1}\sum_{\substack{0\le j<b\\\mathrm{edge\ positions}}}
             X_{U_j}(\operatorname{Ad}_{P_j^{-1}}v).
$$

The direction omits its own link. Thus $L_e(v)P_j=(j/b)vP_j$
and on terminal products the lift is the left derivative $X_e(v)$.
Use $L_1 L_2$ with $L_2$ acting first, differentiating its prefixes.
Write $S_g=-\log G_\beta$, $S_f=-\lambda^T C D_m\lambda/2$,
$S=S_g+S_f$. A fine mark at $u$ with its given direction inserts

$$
 \sum_{\substack{p\ni u\\\mathrm{incident\ faces}}}
 X_u\left(\frac{\|1-L(P_p)\|_{\rm HS}^2}{g_0^2}
                    -\log w(P_p)\right),\qquad
 -\tfrac12\lambda^T C(X_uD_m)\lambda
$$

respectively on the relevant orbit, with the physical corrected
lifts. Products times the original weight extend by zero, by
[the margin bounds](gluing.md). The spin term on a central
direction is zero. We estimate the two pieces before applying
any density identity.

Let $K$ be the corrected elementary word, $h$ its terminal multiplier
kept separate, and $J(h,\Phi)$ their limit in endpoints.md, with
component frames still shared. Let $v_i^o$ denote the part of
direction $v_i$ on kinetic orbit $o$, with metric $(\ ,\ )_o$.
For $r$ lifts, $g=\max_o g_o$ at these comparable couplings,

$$
 \left\langle hK\prod_{i=1}^r L_i S\right\rangle
 =
 J(h,\Phi)\sum_{\substack{\pi\\\mathrm{perfect\ pairings}}}
 \prod_{ij\in\pi}\left[
 \frac{6\delta_{e_i e_j}}b
 \sum_{\substack{o\\\mathrm{kinetic\ orbits}}}
              \frac{(v_i^o,v_j^o)_o}{g_o^2}\right]
 +o((b g^2)^{-r/2}).
$$

For odd degree the sum is empty. We prove this with the two force
mechanisms separate. All errors are uniform on the joint test ball
and bounded terminal multipliers. For a pure finite group the list
of directions is empty.

## Semisimple placements

Expand each marked direction by orbit and then in the simple copies
of the component frames. The fixed-order absolute moments of the
gauge terms are polynomial in $\alpha$. Marked fermion kernels
have the absolute summable bounds of endpoints.md. Use exact
equation hits then the local polynomial replacements there. First
take $r_s$ semisimple force pieces with no central forces. The
argument also allows fixed additional central multipliers with
polynomial moments after the central expansion below.

If $q$ equations hit $t$ fermion bilinears, $q\ge t$.
Place these $t$ bonds with their averaging weights first.
Local kernel sums fix the equation sites up to polynomially
many choices, gaining $a^{3q/2}$. The other mixed hits cancel
the two transports at equal arguments. Write $p$ for remaining
ordinary slots. Include all already determined paths among the
fixed ones in the endpoint count. Ordinary slots contribute
$O(\alpha^D a^{p/2})$ besides that count. For central ordinary
slots this follows also from the local covariance range for
each pair. A slot contracted with a marked bilinear outside
the hit list in a simple block has a semisimple endpoint, so
the same placement rule applies. Central smeared curvatures are
bounded in moments by [neutral.md](neutral.md). Their local terms
can be expanded before any long-interval replacement.

On each grid line mark the two ends, the previously placed bonds,
the ends of grid portions of all placed paths and projections of
their local balls. A six-run path follows grid bonds only on an
initial run. Group the remaining bonds at successive gaps at most
$10A$, $A=\lceil\alpha^{12}\rceil$. A cluster near a mark costs
only polynomially many placements. For an unmarked singleton
replace a long interval in each of its two gaps at distances
$2A$ to $4A$ by independent Haar, avoiding the local balls.
Every continuing prefix or terminal product using one gap uses
both. Absorb the first fresh matrix into the second in the
continuing products. The single transported direction has zero
average. Every free surviving cluster thus has at least two members
and costs at most $C b\alpha^D$ placements. The total exponent of
$b$ obeys

$$
 -(r_s-t)+\lfloor(r_s-t)/2\rfloor-3q/2-p/2
                   \le-\lceil r_s/2\rceil .
$$

This gives $C\alpha^D b^{-\lceil r_s/2\rceil}$ for **any**
selection of the two pieces, including the undifferentiated
fermion backreaction.

At even $r_s$ only $q=p=0$, clusters of two at unmarked equal
edges and the leading curvature coincidences survive at order
$b^{-r_s/2}$. Require gaps $100(r_s+1)A$ from other pairs and
marks, and the exclusions on the curvature pairs in endpoints.md.
The loss is at least a lattice power up to fixed polynomials.
One may also omit curvature anchors near these grid bonds.
Project coincident curvature pairs jointly to their scalar dots.
Haar intervals in the remaining gaps make the prefixes of the
first members of the force pairs and the terminal arguments
independent conditionally on the component frames. Each pair
at $j\le l$ in the same simple copy then supplies the direction
metric times

$$
 \frac1{d_i}
 \sum_{\substack{I\\\mathrm{orthonormal\ colors\ of\ copy}\ i}}
    (X_{U_j}(T_I)S)
    (X_{U_l}(\operatorname{Ad}_{(U_j\cdots U_{l-1})^{-1}}T_I)S).
$$

Other copy pairings vanish. This product uses the actual action.
Undo the covariance and kernel truncations, then integrate the
later derivative by parts. It omits its own bond even at equality.
Other relative prefixes and clover factors are disjoint.
An action derivative joining separate clusters costs $C e^{-c A}$
by the marked-kernel estimate, also under additional fixed derivatives.
At distinct collinear positions no gauge face is shared. The
fermion Hessian costs $C e^{-c|l-j|}$ in absolute coefficient sum.
On the diagonal the Wilson term multiplied by $g_o^2$ is

$$
 -\frac{2}{d_i}
 \sum_{\substack{p\ni U_j,\ I\\\mathrm{faces,\ colors}}}
     \operatorname{Re}\operatorname{tr}_L
        (dL(T_I)^2 L(P_p))
$$

in transported plaquette frames. The generators on an inverse
occurrence are conjugated and negated before squaring. At identity
each color gives one per face by the metric, for reducible
representations as well. The six-face limit is six in every fixed
moment by the rough bound and bounded chords. The log collar part
after this multiplication is $O(g_o^2)$ in fixed moments.
The summed fermion Hessian, after extracting $1/(bg_o^2)$ per
pair, costs $C g_o^2/m=o(1)$ using the summable lag and the
$1/m$ conditional moment bound per two remaining slots.
These estimates iterate with the clover dots by Hölder and
their bounded absolute sums. Restore all excluded placements
for the leading constants, since each pair has $b$ diagonal
positions counted once. This proves the semisimple terms and
keeps their dependence on edge coincidence.


## Central forces and mixed orders

In a component frame the central directions are constant on the
observed patch and their lifts commute. The link variables inside
any fixed central correction and simple sector separate as in
[neutral.md](neutral.md). For each term with local insertions
expanded, remove the dependence of $h$ on the continuous torus
variables by independent long intervals avoiding the finitely many
marks. Use only the toral Haar replacement on these intervals.
The resulting error absorbs the site sums. It leaves the component
law and all simple dependence intact. Ordinary and equation
transport and the spin matrix have zero central link derivative.

For a product of $r_T$ central first derivatives apply integration
by parts to one derivative at a time. It either hits the curvature
test or joins an existing action derivative. Equivalently sum
partitions with blocks of size $q\ge2$ on $S_g$ and leftover
derivatives on the test. A two-element block has multiplicity one. For larger blocks
keep every derivative history. For instance three commuting
first derivatives give two copies of the triple derivative.
Choose the first remaining singleton at each step. In a
prescribed final block of size $q$ the first singleton has
$q-1$ choices. Each later singleton of that block must hit
its one existing higher derivative, since two nonsingletons
never merge. Thus the multiplicity is $q-1$. The
integration-by-parts sign is positive because the density is
$e^{-S_g}$. A block of size $q$ acts on a common face. It has
at most $C b$ placements, and thus costs
$C_q\alpha^{D_q} b^{1-q}$ in every fixed moment. A derivative
group of size $q\ge1$ on one central curvature smear costs
$C_q\alpha^{D_q} a^2 b^{1-q}$ since the affected clovers
are within two steps of a marked bond. The other curvature smears
stay bounded in all moments. The same estimates hold on joint
tests by the Fourier norm. They are uniform for every allowed
component and correction, since the harmonic sum was retained.
Consequently any test hit gains at least one extra power of
$b^{-1}$ relative to pairing its derivatives, and $q>2$ on
$S_g$ gains at least a half power. Odd $r_T$ gives at most
$C\alpha^D b^{-\lceil r_T/2\rceil}$.

Only repeated-edge Hessian pairs survive. Distinct grid edges
can share faces only within bounded distance of an endpoint
and then have $O(1)$ placements. Repeated positions give
$6(v_i^T,v_j^T)_T/(b g_T^2)$ with a vanishing relative error
in every fixed moment, by the same identity Hessian, central
chord and log bounds. Here superscript $T$ means the central
direction. To combine with the preceding count, at fixed
component frames take the central calculation first after the
finite Fourier separation. Its bounds are uniform and give the
central power before the semisimple placement count. On a joint
test supported in the patches the spin inverse may be replaced
by the local polynomial before separating, so no wrap couples
two different copies in the lift. Its errors absorb all fixed
powers. Leading central factors are constants independent of
the twists apart from the displayed component transports. This
proves the moment formula for all directions including the odd
orders. One can equivalently run the simple placements in the
original sum: the failed-interval estimate is uniform for each
simple conditioning and all central multipliers above.

## Ordered Hessian and the rows it differentiates

For $Y=L_2 S_g,L_2 S_f$ or their sum, the following stronger
bound holds at $\|h\|_{C^1}\le1$:

$$
 |\langle hK((L_1 S)Y-L_1Y)\rangle|\le C\alpha^D b^{-2}.
$$

First $|\langle hK Y\rangle|\le C\alpha^D b^{-2}$ even for
bounded $h$. For a central $Y$ use the single test derivative
above. For a simple $Y$ a hit on the bilinear has
$3q/2+p/2\ge2$ by parity. At zero hits any residual ordinary
pair or lost curvature placement gives the extra power. In the
remaining case every curvature projects to a scalar dot or is a
central smear. Project other observed edges away from the one
force edge. Gauge rotation in $H$ at its far endpoint averages
that last argument. Rotation at its start kills the remaining
single simple direction. To see this also with permutations,
do this within the connected simple copy in the local component
frame. All projected dots are invariant there.

For the row derivative, prime only the links in the elementary
word, including its self-correction. Use $D=D_m(U)$ in this
paragraph, $D'=D_m(U')$, $\Delta=D'-D$. Stack equation rows
before $D'$ in $F'$ and the other rows, including the frozen
fermionic force slots, in $G'$. Charge transpose gives the exact
source identity

$$
\begin{aligned}
 &e^{-\xi^T F'D'C^{-1}F'^T\xi/2}
 \int d\lambda\,
   e^{\lambda^T CD\lambda/2+\xi^T F'D'\lambda+\eta^T G'\lambda}\\
 &\quad =
 e^{\xi^T F' C^{-1}G'^T\eta+\xi^T F'\Delta C^{-1}F'^T\xi/2}
 \int d\lambda\,
   e^{\lambda^T CD\lambda/2+\xi^T F'\Delta\lambda+\eta^T G'\lambda}.
\end{aligned}
$$

Indeed $D'D^{-1}D'-D'=\Delta+\Delta D^{-1}\Delta$ and
$D'D^{-1}=1+\Delta D^{-1}$. Differentiate in $U'$ and set it
equal to $U$. A hit on $\Delta$ places one or two equation sites
near its bond at summable cost. That bond has $b$ choices with
weight $1/b$. These terms gain $b^{-3/2}$ besides the single force
count $b^{-1}$ or a force hit of cost at most $b^{-3/2}$.
Paired elementary mixed paths cancel even under differentiation.
A clover hit costs $1/b$ per bond and fixes its argument within
two steps, hence costs $C\alpha^D b^{-2}$ before the remaining
placement. A path hit on a grid bond inserts the generator at
the corner times the fractional length of the initial shared
run. The singleton and pair counts remain valid. For a surviving
coincident pair the sum of both path derivatives vanishes since
the infinitesimal adjoint generator is skew on its metric.
Central paths have zero such derivative. This proves
$|\langle h(L_1 K)Y\rangle|\le C\alpha^D b^{-2}$.
Finally the exact right side for the displayed ordered difference
is $\langle(X_{e_1}h)K Y+h(L_1 K)Y\rangle$ by Haar divergence.
This includes the derivative of every inner prefix in $L_1Y$.
It proves the equal leading Hessian with an error smaller than
$1/(bg^2)$ on both coincident and distinct edges. The estimates
at fixed insertion order also hold for larger surrounding cubes
with these masses and the same compact lift.

