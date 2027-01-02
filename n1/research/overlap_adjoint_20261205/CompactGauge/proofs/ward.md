# The bare current on the physical integral

## Force and product identity

Work in one invariant kinetic orbit, with its coupling $g_0>0$ and
orthonormal skew Lie frame $T_i$. Use the physical real form
$(X,Y)=-2\operatorname{Re}\operatorname{tr}_L(XY)$.
For each increasing plane $p=(r,s)$ use the four cyclic shifts of
$(+r,+s,-r,-s)$ based at $x$. For each loop take its corrected lift
on the unique small sheet at the base and its matrix in $L$.
Project onto the represented real Lie algebra by the orthogonal
Hilbert–Schmidt projection $\Pi$. Thus

$$
 F_{rs}(x)=\tfrac18\Pi
 \sum_{\substack{u\\\mathrm{four\ clover\ loops}}}(L(u)-L(u)^*),\quad
 F_{sr}=-F_{rs},\qquad
 G_x=\sum_{\substack{r<s\\\mathrm{planes}}}\gamma_r\gamma_s F_{rs}(x).
$$

For the defining $SU(n)$ this removes the trace. For all types
the projection intertwines the links, since both the representation
metric and the Lie subspace action are invariant. For a representation
preserved only up to duality use the equivalent real projection,
or the complete orbit sum of [the physical prescription](finite.md).
Write the metric contraction of color entries as a dot, preserving
matrix and odd order. Use

$$
 S_\mu(x)=G_x\cdot\gamma_\mu\lambda_x,\qquad
 J(x)=\lambda_x^T C\cdot G_x .
$$

For a single unitary block the first color contraction equals minus
twice the real color trace of the product of skew generators, extended
linearly to spinors. In particular summing both orders of the plane
with $\gamma^{rs}=[\gamma_r,\gamma_s]/2$ removes the two.

Write $X_{ei}$ for left differentiation by $T_i$ and
$R_{x\mu}=\operatorname{Ad}U_\mu(x)$. Use the covector of end forces
$\mathcal X_\mu(x)=X_{x\mu}+R_{x-\hat\mu,\mu}^{T}X_{x-\hat\mu,\mu}$
in orthonormal arrays. With $W=G_\beta$ the gauge density and $S_W$
the sum of squared chords in the chosen orbit, define the force by

$$
 WE_\mu=\tfrac{g_0^2}2\mathcal X_\mu W
  =-\tfrac12 W\mathcal X_\mu S_W+
    \tfrac{g_0^2}2 W_{\rm Wilson}
     \sum_{\substack{p\\\mathrm{faces,\ blocks}}}
       (\mathcal X_\mu w_p)\prod_{q\ne p}w_q .
$$

Here $W_{\rm Wilson}$ includes all orbit constants and exponentials.
The expression uses the supported lifted terms and their smooth
zero extensions. Orbit-external derivatives vanish. The coefficient
follows from $\beta/l=2/g_0^2$. Replace a forward factor by $T_i U_e$
and its reverse by $-U_e^{-1}T_i$, projecting the variations also
in each clover. There is no logarithm of a vanishing weight.

Use the centered difference $\nabla_\mu=(T_\mu-T_\mu^*)/2$ with
periodic adjoint transport on the curvature and spin cuts on fields.
Here $T_\mu$ is the hop, distinguished from the Lie frame by its
direction label. Write $K=\sum_{\substack{\mu\\\mathrm{axes}}}
\gamma_\mu\nabla_\mu$, $\partial_\mu$ for the scalar centered difference
and $\Delta_\mu^\pm$ for each transported neighbor minus the field.
In the following displays the axis sums are indicated explicitly.
Antisymmetrization of a triple has unit weight.

$$
\begin{aligned}
 R_p&=\tfrac12\sum_{\substack{1\le\mu\le4,\ \epsilon=\pm1\\\mathrm{signed\ axes}}}
  \epsilon(\Delta_\mu^\epsilon G)\cdot\gamma_\mu
                           (\Delta_\mu^\epsilon\lambda),\\
 R_b&=\sum_{\substack{\mu,r<s\\\mathrm{axis,\ plane}}}
 \gamma^{[r}\gamma^s\gamma^{\mu]}(\nabla_\mu F_{rs})\cdot\lambda,\\
 R_f&=-\sum_{\substack{\nu\\\mathrm{axes}}}
 \gamma_\nu\left(\sum_{\substack{\mu\\\mathrm{axes}}}
 \nabla_\mu F_{\mu\nu}-E_\nu\right)\cdot\lambda,\qquad
 R=R_p+R_b+R_f,\\
 \sum_{\substack{\mu\\\mathrm{axes}}}\partial_\mu S_\mu
 &=-\sum_{\substack{\nu\\\mathrm{axes}}}\gamma_\nu E_\nu\cdot\lambda
   +2G\cdot D_m\lambda-2mG\cdot\lambda
   +G\cdot[K-2(1-m)D]\lambda+R .
\end{aligned}
$$

Indeed the product of the two signed shifts has two first differences
and the displayed double difference. Use
$\gamma^{rs}\gamma_\mu=\gamma^{[r}\gamma^s\gamma^{\mu]}
+\delta_{s\mu}\gamma_r-\delta_{r\mu}\gamma_s$ in the curvature derivative.
The other first difference gives $G\cdot K\lambda$.
The equality holds multiplied by $W$, including at the collar.

## Separated and coincident pairs

Let $O$ be any ordered spectator and $f$ an antiperiodic dual test.
For the current placed first, left Berezin differentiation gives
$\langle(D_m\lambda)_x O\rangle=-C^{-1}
\langle\partial_{\lambda_x} O\rangle$. With the physical normalized
expectation this yields

$$
\begin{aligned}
 -\sum_{\substack{x,\mu\\\mathrm{sites,\ axes}}}
 (\partial_\mu f)(x)\langle S_\mu(x) O\rangle
 &=\sum_{\substack{x\\\mathrm{sites}}} f(x)
 \left\langle
 \left[-\sum_{\substack{\nu\\\mathrm{axes}}}\gamma_\nu E_\nu\cdot\lambda
       -2mG\cdot\lambda+G\cdot[K-2(1-m)D]\lambda+R\right]_x O
       -2G_x\cdot C^{-1}\partial_{\lambda_x}O\right\rangle .
\end{aligned}
$$

For $O=h(U)\lambda$ with disjoint row support the last term vanishes.
The remaining terms are dynamical. In particular the centered kinetic
symbol at $p_\mu=\pi/2$ on all axes has no scalar part while $2D$
has scalar part $1+3/\sqrt{13}$. The clover Bianchi and product
differences also remain. This identity supplies no bare conservation.

At fixed box the massless limit follows from [the minors](finite.md)
and $Z_0>0$. The empty term can receive contributions only with
invertible $D$. For two rows the other possibility is precisely one
two-dimensional chiral kernel and invertible complement. Indeed
each chiral nullity is even. The index there must be $+2$ or $-2$.
Apply [the orbit residue](index.md) to **each** holonomy orbit.
A single untwisted simply connected factor excludes this possibility.
A quotient can allow it, for example the unit complementary flux
of $PSU(3)$. Retain the wedge of the two kernel restrictions times
the complementary Pfaffian whenever it occurs. The index alone does
not guarantee the absence of extra paired zeros. A flat torus block
has index zero and cannot supply just two zero modes.

For $O=J(y)$ the contact is $-2\delta_{xy}\langle G_x\cdot G_x\rangle$.
The derivative of the row supplies $C$ which cancels $C^{-1}$.
Equal blades square to minus one, intersecting distinct blades
anticommute, and complementary planes give the orientation sign times
chirality. Hence

$$
 G\cdot G=-E_F\,1+
 2(F_{12}\cdot F_{34}-F_{13}\cdot F_{24}+F_{14}\cdot F_{23})
                      \,\mathrm{chir},\qquad
 E_F=\sum_{\substack{r<s\\\mathrm{planes}}} F_{rs}\cdot F_{rs}.
$$

A single axis reversal of the complete vacuum negates the second term.
This need not hold on an isolated flux. Translation gives the contact
matrix $\mathsf M=2\langle E_F(0)\rangle 1_4$ at opposite signed
momenta, using $V^{-1}$ times the double Fourier sum.
For each block $\|F_{rs}\|\le2\sqrt2 r$ in the kinetic metric by
projection. Thus $\|\mathsf M\|\le96\sum_{\substack{i\\\mathrm{blocks}}}r_i^2$.
This gives $1/600$ for the stated defining $SU(3)$ example.

The two engineering powers $a^{-9/2},a^{-7/2}$ cancel the two volume
elements. For a smooth joint test $\Phi$ put $\phi(u)=\Phi(u,u)$,
periodic on the physical torus. Subtract $a^{-4}\mathsf M\int\phi$
from $\mathsf M\sum_{\substack{x\\\mathrm{sites}}}\phi(ax)$.
In unit-period Fourier coordinates only nonzero aliases survive,
with bound

$$
 \|\mathsf M\| V N_{\min}^{-s}
 \sup_k(1+|k|)^s\|\widehat\phi(k)\|
 \sum_{\substack{k\in\mathbb Z^4\setminus\{0\}\\\mathrm{Fourier\ modes}}}
 |k|^{-s},\qquad s>4 .
$$

For fixed shape and $s=6$ the bound is $C_\Phi a^2$.
Apply the same conversions to both terms, including $1/2$ for
two physical spinor factors and $g_0^{-2}$ for two canonical
curvatures. For logarithmic running this still vanishes. For a
faster torus coupling one uses the second moment of the canonical
curvature as in the free-sector argument. This is a vacuum subtraction.
The operator contact is the unsimplified product above.

## First link derivative

Use the actual width-three block on its admitted boxes. To cover
other even sizes one may also insert the normalized equal-size kernel
with mean $Q_0=3/4+(T_1+T_1^*)/8$ and noise precision $C$.
Here $1/2\le Q_0\le1$ gives lift real part at least $1/4$.
For either write the mean map as $T$, noise coefficient as $c$,
lift $L=D_m+T^TT/c$, $G=L^{-1}$, scalar
$p=c^{n_c/2}\operatorname{Pf}(CL)$ and retained skew form
$A=C_c(1-TGT^T/c)/c$. The proof of [the Schur formula](lift.md)
covers both choices.

For two original rows $F_1,F_2$, including any link averages in
those rows, put $r_i=F_iGT^T/c$, $k=-F_1GC^{-1}F_2^T$.
Write $I_j$ for the undivided ordered moment of the indicated $j$
rows against $\exp(\chi^TA\chi/2)$. Thus $P_2=p(kI_0+I_2(r_1,r_2))$.
Writing a dot for an original link derivative, and $e_i$ for a
coordinate row, one has exactly

$$
\begin{aligned}
 \dot P_2={}&\tfrac12\operatorname{Tr}(G\dot L)P_2
 +p\bigg[\dot k I_0+I_2(\dot r_1,r_2)+I_2(r_1,\dot r_2)\\
 &\quad+\sum_{\substack{i<j\\\mathrm{retained\ slots}}}
 \dot A_{ij}\{k I_2(e_i,e_j)+I_4(e_i,e_j,r_1,r_2)\}\bigg],\\
 \dot L={}&(1-m)\dot D+(\dot T^TT+T^T\dot T)/c,\qquad
 \dot G=-G\dot L G .
\end{aligned}
$$

Differentiate every occurrence in $k,r_i,A$ by the product rule.
In a path replace the forward adjoint by
$(\operatorname{ad}T_i)R_e$ or the reverse by $-R_e^T\operatorname{ad}T_i$.
Use the same prescribed path factors and seam signs. The derivative of
$D$ is the marked contour in [lift](lift.md). The differentiated
retained exponential inserts the ordered coordinate pair shown.
Each $I_j$ is precisely the alternating complementary minor of
[finite](finite.md). Hence for a gauge test $h$,

$$
 0=\int [(\dot h W+h\dot W)P_2+hW\dot P_2]\,dU .
$$

The full collar derivative is in Force and product identity. The
quotient derivative also subtracts the normalized coefficient times
$\dot Z_m/Z_m$ for a varying parameter.

A vanishing entry cannot be discarded. At identity links on the
signed $2^4$ box take $m=1/2$, $M_*=CD_{1/2}(1)$ and the fixed rows
$u^TM_*,v^TM_*$. Use phases $e^{\mp ipx}/4$ with all $p_\mu=\pi/2$,
spin slots $1,3$ and two different colors with nonzero off-diagonal
entry $a_{12}$ of some real adjoint generator. Color diagonality gives
$P_2=0$. The derivative divided by the vacuum Pfaffian is
$-u^T\dot M v$. On the simultaneous direction-one variation
$X=3+i\sum_{\substack{\mu\\\mathrm{axes}}}\gamma_\mu$,
$\dot X=-i\operatorname{ad}T_i$ and $(H_W^2)^{\displaystyle\cdot}
=-6i\operatorname{ad}T_i$ at $H_W^2=13$. Thus
$\dot D_{1/2}=i(-13+3X)\operatorname{ad}T_i/(52\sqrt{13})$.
The entry of $C\sum_{\substack{\mu\\\mathrm{axes}}}\gamma_\mu$
is $i-1$ in slots $1,3$. Translation gives each individual link
the nonzero ratio $3(i-1)a_{12}/(832\sqrt{13})$. For neutral color
the adjoint-link term vanishes identically. A row multiplied by a
smooth local coordinate zero with derivative one still has the
unmodified nonzero two-row moment as derivative.

## The full variation

Use a commuting four-spinor $\xi$ with the assigned spin cuts and
place the odd infinitesimal on the left. In an invariant orbit define
the odd variation by

$$
\begin{aligned}
 Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
 v_{x\mu}&=\tfrac{g_0}2
 \{\lambda_x^T C\gamma_\mu\xi_x+
 R_{x\mu}(\lambda_{x+\hat\mu}^T C\gamma_\mu\xi_{x+\hat\mu})\},\\
 Q_\xi\lambda_x&=2G_x\xi_x/g_0 .
\end{aligned}
$$

In the second line the spin pairing leaves a Lie vector, inserted
by its generator in the first. Add the variations with the appropriate
coupling in every orbit. The endpoint signs cancel in $v$ and the
gluino shift has the required sign. Haar divergence vanishes since
the incoming derivative contracts a bracket with two equal frame
slots. The spin translation is independent of the spin variable.
No change of component, center sheet or color basis enters. A seam
crossing by a varied path retains its original transition.

Act on the negative logarithmic exponent, understanding the gauge
derivative only after multiplication by $W$. Its three parts are
$-v\cdot X\log W$, $-(Q_\xi\lambda)^TM_m\lambda$ and
$-v\cdot[\lambda^TC(X D_m)\lambda]/2$ with $v$ on the far left. Summation over links in these
directional derivatives is understood. Using $G^TC=-CG$ in spin
space and symmetry of $C\gamma_\mu$, the result per orbit is
$g_0^{-1}\sum_{\substack{x\\\mathrm{sites}}}\xi_x^TC
(\partial\cdot S+B)_x$, with

$$
 B_x=-R_x+2mG_x\cdot\lambda_x+
 G_x\cdot[(2(1-m)D-K)\lambda]_x
 -\frac{g_0^2}4\sum_{\substack{\mu\\\mathrm{axes}}}
 \gamma_\mu\lambda_x\cdot[\lambda^TC(\mathcal X_\mu(x)D_m)\lambda].
$$

Consequently for that orbit variation and any finite smooth word $O$,

$$
 -\sum_{\substack{x,\mu\\\mathrm{sites,\ axes}}}
  (\partial_\mu\xi)_x^TC\langle S_\mu(x)O\rangle
 =g_0\langle Q_\xi O\rangle-
  \sum_{\substack{x\\\mathrm{sites}}}\xi_x^TC\langle B_xO\rangle .
$$

To add the variations divide this identity by the corresponding
$g_0$ first. Vary each link-dependent row and multiplier by the
directional derivative, and replace each spin row by
$(Q_\xi F_j)\lambda+F_j Q_\xi\lambda$ with the sign of all preceding
odd slots, including tags. Vary contact factors and averaging paths
by the same rule. This makes the variation before pushing densities
unambiguous. Equivalently vary the block exponential too at fixed
retained field, differentiating its mean and all intermediate links.
The latter derivatives of the kernels integrate to zero for no
retained probes and transfer by integration by parts to the retained
probes otherwise. At $\beta=0$ use $Q_\xi/g_0$ and the identity
divided by $g_0^2$, with $g_0^{-2}=\beta/(2l)$, retaining
$WE_\mu/g_0^2=\mathcal X_\mu W/2$. The opposite force terms cancel
before this limit in the separated identity. The explicit cubic
and the other defects above have not been set to zero.

## A moving neutral row

Here is the signed test in the purely toral case, before gauge
integration. Take the $2^4$ identity field and the same waves
and spins as in First link derivative on a single central color.
Choose a smooth real local coordinate $h$ vanishing at identity
with unit chosen link derivative. For instance use the component
of the logarithm of a corrected incident plaquette in the chosen
direction times a smooth cutoff supported in its chart, taking
the forward link first. Take rows $h\,u^TM_*$ and $v^TM_*$.
All spin matrices are independent of the continuous links
there. Using **ordered** fields, the row test gives

$$
 P_2(1)=0,\qquad
 \frac{\dot P_2(1)}{\operatorname{Pf} M_*}
 =-u^TM_* M_*^{-1} M_*^T v
 =u^TM_*v
 =\frac{-1-i}{4\sqrt{13}}\ne0 .
$$

Indeed at $p=(\pi/2)^4$ the matrix is
$C(3\,1+X/\sqrt{13})/4$, whose indicated entry is
$i(i-1)/(4\sqrt{13})$. The two-left-tag coefficient has
the opposite sign. These tests are coordinate readings of
the full covariant tensor prior to the physical projection.
For the simple test with both rows **fixed**, differentiating
the inverse gives the opposite matrix sign $-u^T\dot M v$.
Translation removes all phases on the equal-momentum pair
so one link gives $1/16$ of the direction sum. In
[the minor test](../checks/derivative.py) the block joining
opposite momenta and its negative transpose are integrated
as one skew matrix. Both derivatives are obtained directly
from differentiated minors over the integer ring with $i$
and $\sqrt{13}$. All other modes cancel in these zero-entry
tests. For a finite group the link manifold has no tangent
directions, the empty matrix has Pfaffian one and no
two-source slot exists.

## Canonical center contact on the fast line

Use [the sheet calculation](toral.md) at the specified fast toral
coupling and $0\le m\le1$. Hold the entire component and correction data
before splitting the covering integral. The projected
toral clover in canonical units has norm at most
$C$ times the sum of the four logarithm norms divided by
$g_0$, by the unitary chord bound. On the zero sheet the
Gaussian comparison on $\|X\|\le g_0^{3/4}$ costs at most
two in density in Gaussian units. Every single face
projection of $X/g_0$ has covariance at most the identity.
On the tails even the deterministic cost $C/g_0^2$ for
two clovers is absorbed by
$\exp(CV-c/\sqrt{g_0})$. The zero-class second moment
divided by its own boson integral is therefore at most a
constant uniformly in all twists. The spin multiplier
is constant on these toral fibers. This argument uses
no estimate for the inverse moments of the Pfaffian.

For the nonzero torus classes use the **undivided** bound.
For explicit control even without the fixed-period transfer,
the simple numerators on these fibers are at most
$\exp(6V\sum_i\beta_i)$, with the sum over simple copies
and their physical bare coefficients. Indeed the collars
and Pfaffians are bounded by one. The identity-ball argument
of [the explicit mass comparison](regulator.md), applied
only to the untwisted simple block product, bounds the
ratio to its empty integral by
$\exp[C V(1+\log n+\sum_i\beta_i)]$. This follows directly
by keeping the lower numerator integral there. In this
application the blocks are simply connected and the kernel
factor and component factor of that estimate are absent.
The reference toral denominator costs only the determinant
ratio and the covolume already included in
[the toral bound](toral.md). For any simple inputs $\beta_i\le C(1+\log n)$ at fixed side,

$$
 C g_0^{-2} n^C
 \exp\{C n^4(1+\log n)-c/g_0^2\}\longrightarrow0 .
$$

The finite counting coefficients and physical lower bound
are those of [the actual sum](count.md). A vanishing
spin factor gives zero on this vacuum term, even on the
positive-residual comparison by continuity at zero.
The identity and all estimates apply to a diagonal
quotient with correlated correction classes, since the
sum over classes is **after** the products within each
class. With a bounded gauge spectator use its supremum
before the product bound. Consequently the converted
vacuum contact has bounded norm and the $s=6$ aliasing
remainder above is bounded by $C_\Phi a^2$ in each
central block, at fixed physical side and all sufficiently
small cutoffs. For simple blocks use $C_\Phi a^2(1+\log n)$.
This estimate concerns the diagonal subtraction of the
vacuum, leaving the unsummed operator contact unchanged.

