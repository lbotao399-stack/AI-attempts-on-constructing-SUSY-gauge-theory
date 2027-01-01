# A four-mode patch with periodic spin and no center flux

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This construction is for an **auxiliary**
test. The physical trajectory retains the four antiperiodic signs.
The ordinary periodic gauge and spin geometry is denoted by T.
We give an alternative to the magnetic cylinder of
[Band §1](../mass_gap_20261227/gap_twisted_band_dec27.md).
There is no lower-bound assumption on an interacting integral
in the construction of the patch.

## 1. First remove the constant spinors

Use the flat unit four-torus with periodic spin. On the trivial
$SU(2)$ bundle take the connection
\[
       A^0=t\sum_{j=1}^3 T_j\,dx_j,\qquad
        T_j=-i\sigma_j/2,\qquad 0<t\le 1/4 .
\]
The adjoint Dirac operator has singular values at least $t$ on
each chirality. For nonconstant Fourier modes the free bound is
$2\pi$ and the perturbation has norm at most $3t$. On constants
each Weyl block, up to a scalar of modulus one, is
$t\sum_j\sigma_j\otimes L_j$ for the Hermitian spin-one matrices
$L_j=i\,\operatorname{ad}T_j$ in the vector basis. Indeed in a
Euclidean Weyl frame the first three matrices are $\pm i\sigma_j$.
For $K=\sum\sigma_j\otimes L_j$ the Pauli product and the
commutator of $L_j$ give
\[
              K^2=2\,1-K,\quad \operatorname{Tr} K=0 .
\]
Its eigenvalues are $1,-2$, of complex multiplicities four and
two. The constant connection is smooth and globally periodic.
Its curvature is nonzero, with no fourth component and no second
Chern number. The use of three colors is important. A commuting
constant connection would leave the neutral constant spinors.

## 2. Insert one unit and retain coercivity on the other spin

Fix $t$ as above. Inside an embedded ball use Euclidean distance
$r$ to its center. Let $R$ decrease to zero and $\rho=R^3$.
Use the two potentials, transition and radial cutoff of
[Thermal charge one](../overlap_adjoint_20261205/thermal_charge_one.md)
with the outer potential cut to zero by $2R$. In the exterior
gauge add $\eta(r/R) A^0$, where $\eta=0$ through 2 and $\eta=1$
from 3 onward, smooth and constant near both ends. Thus these
potentials have disjoint active regions. The resulting smooth
connection $A_R$ equals $A^0$ beyond $3R$. Its bundle is clutched
by a fundamental $SU(2)$ map of degree one up to sign. All center
twists vanish.

Denote by $D_R$ the Weyl operator on the spin seeing only the
curvature component opposite to the inner instanton. Write $F_b$
for that component. There are constants independent of $R$ with
\[
        |F_b|\le C_t+C_t R^{-1}1_{\{2R<r<3R\}} .                     \tag{1}
\]
Indeed the exact inner curvature has zero such component. On
$R<r<2R$ the outer potential is $O(\rho^2/R^3)$ and its
derivative is $O(\rho^2/R^4)$. Even the derivative of its cutoff
costs at most $C\rho^2/R^4=C R^2$. The only large term on the
other annulus is $d\eta\wedge A^0$. Its $L^2$ norm is $O_t(R)$.

For an arbitrary smooth spinor $v$ of this chirality,
Weitzenböck, Hölder, the scalar torus Sobolev inequality and Kato
give
\[
 \begin{split}
 \|\nabla_{A_R}v\|_2^2
   &\le \|D_R v\|_2^2+C_t\|v\|_2^2+C_tR\|v\|_4^2,\\
 \|v\|_4 &\le C(\|\nabla_{A_R}v\|_2+\|v\|_2).
 \end{split}
\]
Absorb the term with $R$ for small $R$. In particular for
$\|v\|_2=1$, $\|D_Rv\|_2\le t/2$, one would have
$\|v\|_4\le C_t$ **uniformly**.

To test this possibility, put $r_i=4R$, $r_o=\sqrt R$ and
$L=\log(r_o/r_i)$. Choose $\chi_R$ increasing from zero to one
on this annulus with $|d\chi_R|\le C/(rL)$, by rescaling a fixed
smooth function of $\log(r/r_i)/L$. Then
\[
       \|d\chi_R\|_4\le C L^{-3/4},\qquad
       \|(1-\chi_R)v\|_2\le C\sqrt R\,\|v\|_4 .
\]
The first exponent follows by integrating $dr/r$ in dimension
four. The section $\chi_R v$ extends by zero to the original
trivial bundle and the two connections agree wherever the cutoff
is nonzero. Therefore §1 implies
\[
 t(1-C_t\sqrt R)
      \le\|D_{A^0}(\chi_R v)\|_2
      \le t/2+C_t L^{-3/4},
\]
which is impossible for sufficiently small $R$. We have proved
$\|D_R v\|\ge(t/2)\|v\|$. A cutoff with transition on only a
fixed multiple of $R$ would not give the small $L^4$ derivative
used in this proof.

Fix such an $R$ once and for all. The four-dimensional Dirac
index formula as used in Thermal charge one gives absolute index
four, since the adjoint Chern roots are $0,\pm2z$ for fundamental
roots $\pm z$, and the torus has trivial tangent bundle. All four
complex zero modes thus lie in one spin and there are no others.
Orient the clutching so they are plus. One can reflect the fourth
axis through the center to change the orientation without changing
$A^0$. Nonzero singular values agree on the two chiralities by
the adjoint relation, so the fifth singular value is at least $t/2$.

## 3. Actual link patch

On the $n^4$ torus take parallel transport along edges in this
bundle, choosing one of the two vertex frames on the overlap.
For sufficiently fine mesh each plaquette lies in a trivializing
chart. The four vertex changes cancel exactly in a common frame,
and the plaquette chord is at most $C_R/n^2$ by smooth curvature.
Choose the frames on the finite set of vertices once on the
torus and use their periodic copies. This gives true periodic
$SU(2)$ links. No global smooth frame is required. Perturb any
link in chord by at most $n^{-4}$. The plaquette bound persists
and the independent Haar volume is at least
$(c n^{-12})^{4n^4}$ by the dimension-three local chart.

Here is the spectral conclusion, including its precise kernel
inputs. Use $F$ for the actual occupied projection, or the
projection onto its stationary graph at the terminal level.
Require the following comparison, uniformly in the fine history.

* In the local frames, the free matrix of
  $D_F=P_+F+P_-(1-F)$ has minimum singular value at momentum $p$
  at least $c|p|$ on the centered cube, value zero at the origin
  and derivative $i\gamma_\mu/2$ there. Its paths have uniformly
  bounded exponential moments.
* The parallel-transport version differs from $D_F$ by
  $O(n^{-2})$ in absolute row and column sums, with a fixed
  exponential margin. Both projections respect the paired
  structure. For a stationary graph use the displacement estimate
  of [Band (1)](../mass_gap_20261227/gap_twisted_band_dec27.md).

For the ordinary half overlap these estimates follow from the free
Wilson symbol and the transported involution estimate used in
[Band §2](../mass_gap_20261227/gap_twisted_band_dec27.md).
Explicitly the mass-one free Wilson kernel is gapped, its normalized
symbol is analytic in a strip and $D(p)$ has the sole zero $p=0$
with the stated derivative. To compare its transport, write the
normalization of the Wilson kernel by the resolvent integral for
$(H_W^2)^{-1/2}$. Transport each coefficient of the free resolvent
$(H_W(0)^2+u^2)^{-1}$ by shortest coordinate paths on the cover
(the 0 here means free links). Its exponential norm is bounded by
$C/(1+u^2)$ by the gap and a common strip. Multiplication by the
actual $H_W^2+u^2$ gives the identity up to
$C_R n^{-2}/(1+u^2)$ in a slightly smaller exponential norm:
swapping path segments of lengths $a,b$ costs at most $C ab$
plaquette chords, and $H_W$ has finite range. Use lifts including
all winding displacements in the periodization. For large $n$
the Neumann inverse corrects this error uniformly. Integrating
with $2\,du/\pi$ and multiplying by $H_W$ gives the required
comparison. For a variable terminal projection the corresponding
inputs are the filter and stationary estimates of
[Variable pair §2](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md)
on the untwisted periodic cover. These latter estimates retain
their underlying integration hypotheses.

It follows for all sufficiently large $n$ that $D_F$ has
**exactly four plus zeros**, and all other singular values are
at least $c_t/n$. To see this, on smooth samples $J_n v$ with
site normalization $n^{-2}$ the Taylor remainder in
$D_F J_n v-J_nD_{A_R}v/(2n)$ is $O_v(n^{-2})$, also for
the adjoint. The free symbol bound applied after cutting off in
a chart gives
$\|\nabla_{\rm lat}(\chi u)\|_2\le C(\|D_Fu\|_2+n^{-1}\|u\|_2)$:
the commutator uses the first moment and the local links differ
from the identity by $O(1/n)$. Thus any hypothetical extra small
singular vectors with $n\|D_Fu\|_2\to0$ have strongly convergent
interpolants by the compactness argument of Band §3. Their
limits are orthonormal continuum zero modes by the adjoint
sample test. This excludes a fifth vector and any minus vector.
Conversely the four smooth zero modes give four small plus
singular values $O(n^{-2})$. Nonzero singular values below one
are paired between spins by the two-projection identity of Band
§3, so these four are zero. The bounds on the missing columns
and reduced inverse of Band §§4–5 now apply verbatim, since only
the local estimate and the counts just proved enter there.

## 4. A separate empty patch, directly at the bare end

There is also a vacuum patch in this geometry. Before inserting
the unit take the periodic edge transports
$U_j=\exp(t T_j/n)$ for $j=1,2,3$ and $U_4=1$, $n\ge2$.
Set $\theta=t/n$. For the mass-one Wilson overlap
$D=(1+\Gamma\operatorname{sign}H_W)/2$ one has
\[
                      s_{\min}(D)\ge t/(4n) .                        \tag{2}
\]
The convention of inverse transports gives the same bound.

To prove it, put $A_j=\exp(-i\theta L_j)$ in the adjoint.
Because $L_j$ has eigenvalues $0,\pm1$,
\[
       A_j=1-i\sin\theta\,L_j+(\cos\theta-1)L_j^2 .
\]
On the constant mode the Wilson scalar at mass one is
$W=2(1-\cos\theta)-1$ since $\sum L_j^2=2$. The skew part is
$-i\sin\theta\sum_j\gamma_j L_j$. The Hermitian sum has squared
singular values $1,4$ by the two Weyl blocks of §1. Thus on a
space with absolute eigenvalue $k=1,2$ put
$u=\sqrt{W^2+k^2\sin^2\theta}$. The half-overlap singular value
is
\[
    \sqrt{(1+W/u)/2}=
          \frac{k\sin\theta}{\sqrt{2u(u-W)}} .
\]
Here $|W|\le1$, $u\le\sqrt{1+4\theta^2}$ and
$\sin\theta\ge\theta(1-\theta^2/6)$, with $\theta\le1/8$.
This proves (2) on constants.

For nonzero periodic momentum write $c=\sum_\mu(1-\cos p_\mu)$.
The free squared Wilson singular value is
$1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge1$.
For $c\ge1$ the free half-overlap singular value is at least
$1/\sqrt2$, and for $c<1$ it is at least
$\sqrt{c/2}\ge\sin(\pi/n)\ge 2/n$. Both bounds are at least
$1/n$. The link perturbation from identity changes $H_W$ by
norm at most $3\theta$. In one direction the two hops act on
orthogonal Wilson spin projections and the adjoint rotation
differs from identity by at most $\theta$. For two gapped
Hermitian kernels with common gap $g$ the change of the half sign
is at most $\|\Delta H\|/(2g)$. Indeed subtract the symmetric
resolvent integrals along the imaginary axis and integrate
$(g^2+y^2)^{-1}/(2\pi)$. Apply this with $g=1-3\theta$.
The cost is at most $3/(5n)$ for $0<t\le1/4$, $n\ge2$.
The constant links preserve each momentum, proving (2) on the
remaining modes.

The open ball of fundamental link chords at most $t/(128n)$
around these links retains a lower bound $t/(8n)$. In fact an
adjoint link changes by at most twice the fundamental norm change,
hence the Wilson kernel changes by at most $t/(16n)$ by the
same two-hop argument, also without translation invariance.
The new common gap exceeds $1/2$. Further restrict this ball if
required by the plaquette collar. At sufficiently large $n$
the central plaquettes have chord $O(t^2/n^2)$ and the open ball
can be chosen strictly within any fixed positive collar. With the
positive mass orientation the vacuum is strictly positive on it.
This last statement is at finite lattice size.

## 5. Vacuum at the terminal scale

An optional lower bound on the compensated integral can also
use the patch of radius $n^{-4}$ around the constant connection.
Under the variable projection hypotheses of §3 apply its compactness
argument with **no** missing directions, using §1 now for both
spins. All singular values are at least $c_t/n$, the determinant
of the occupied graph is at least $(c_t/n)^{6n^4}$, and the
coordinate bound on the reduced inverse in Band (8) holds here
with no missing columns. Indeed (4) and the Fourier integral of
Band §4 give the site bound after substituting the inverse estimate
on the entire space. The argument of Band (10) then costs
$(2+2C_*)^k$ for $k$ slots, without any $n^{-8}$. With an unmarked
error at most $1/2$ in the corresponding weighted norm, a positive
scalar at least $e^{-C(1+x)n^4}$ and a nonnegative unmarked
marginal, the compensated vacuum is at least
\[
       \tfrac12 e^{-C(1+x)n^4}
                  (c n^{-12})^{4n^4}(c_t/n)^{6n^4}.
\]
In particular the curvature of the constant connection can be
kept in the stationary graph. No estimate asserting that the
sum of its $O(n^{-2})$ displacements over all $n^4$ sites is
small has been made. The [undivided test](undivided-pair.md)
does not require this optional lower estimate.

## 6. Checks

Run `python3 -I -B -W error test_np_periodic.py`. The
[script](test_np_periodic.py) checks the spin polynomial and
Clifford products on integer and imaginary integer entries. It
then forms the two oriented Wilson hops for the actual constant
links and computes the polar factor by floating iteration for 30
momentum blocks at five sizes. On constant modes it checks the
quadratic polynomial for the squared singular values and their
trace, and verifies the zero of the flat-link control. The
finite numerical checks do not sample the clutched patch or
bound any integral.
