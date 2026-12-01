# A local quartic completion with the fixed quadratic and cubic action

**Theorem (a convergent momentum germ, with a quartic correction).** Use the
filtered gauge action of [gauge_block.md](gauge_block.md), the fixed blocked
Majorana action, and the original free charge of
[mixed_ward.md](mixed_ward.md). There is a neighborhood of the common origin
of the external momenta on which a gauge-invariant formal classical action
can be constructed with exactly these $S_2,S_3$. Here the field expansion
is formal, with convergent momentum kernels at every fixed field order;
no common radius of convergence in all field degrees is asserted.
Its fourth-order coefficient,
which is allowed to differ from the original $S_4$, obeys the complete
quartic supersymmetry Ward equation, for general noncommuting colors and
off-shell fields. A single quadratic transformation solves both cubic
channels. The construction also supplies its compatible cubic
transformation.

The result concerns analytic momentum kernels at each fixed field order.
It does not by itself construct periodic kernels on the whole Brillouin
torus. It does not prove the quartic Ward identity for the **uncorrected**
filtered action. The gauge transformations are the standard compact-link
ones, not a replacement gauge law. The separate
[soft-momentum factorization](quartic_soft_factorization.md) explains how
the local result can be used with an already chosen global cubic charge.

All pairings below use the repository's Euclidean Majorana and adjoint
pairings. In particular there is no change of the color metric. A graded
transpose includes the exchange of momenta and the Grassmann signs of the
paired slots. An equation-trivial coefficient means precisely a graded
matrix whose contraction with two identical Euler derivatives vanishes.

## 1. Exact free coordinates

Write $z=p^2$, $d=\mathrm i\gamma\cdot p$, and

$$
T=z\mathbf1-pp^T.
$$

These are the symbols already used in the gauge and mixed-vertex proofs.
Their local factorizations are

$$
J(-p)^{-T}H_g(p)J(p)^{-1}=(\mathbf1+zE)T,
\qquad Ep=0,\quad p^TE=0,
$$

$$
D=(\Pi^2+dR_f)^{-1}d
  =d(\Pi^2+R_fd)^{-1}.
$$

Choose the analytic square roots equal to the identity at the origin and
put

$$
T_g=(\mathbf1+zE)^{1/2}J,
\qquad
T_f=\Pi^{-1}(\mathbf1+\Pi^{-2}R_fd)^{-1/2}.
$$

The opposite-momentum transpose identities for $E,R_f$, and

$$
(\mathbf1+\Pi^{-2}dR_f)^{-1/2}d
=d(\mathbf1+\Pi^{-2}R_fd)^{-1/2}
$$

give the exact congruences

$$
T_g(-p)^TT(p)T_g(p)=H_g(p),
\qquad
T_f(-p)^TCd(p)T_f(p)=CD(p).
$$

Thus the linear coordinates $a=T_gA,\ \psi=T_f\chi$ have the continuum
free action. Both changes are analytic and invertible near zero.

The gauge chain is $Jq=\mathrm ipG_0$, with $G_0(0)=1$. Since

$$
G_0(p)-1
=\sum_\mu p_\mu\int_0^1
  (\partial_\mu G_0)(tp)\,\mathrm dt,
$$

one can choose an analytic row $\ell$ satisfying

$$
\ell q=G_0-1,
$$

using the analytic scalar $p_\mu/q_\mu$ in each component. Replacing

$$
T_g\longmapsto T_g-\mathrm ip\ell
$$

leaves its kinetic congruence unchanged and gives $T_gq=\mathrm ip$.
Below $T_g$ denotes this repaired map. No gauge fixing or inverse of
$p^2$ occurs in this step.

## 2. Covariant extensions of the free coordinates

The link convention is

$$
U_{xy}^g=g_x^{-1}U_{xy}g_y,
\quad A_{xy}=\log U_{xy},\quad
s_0A_\mu=q_\mu c,
\quad
s_1A_{xy}=\tfrac12[A_{xy},c_x+c_y].
$$

A continuum connection transforms as $sa=\mathrm dc+[a,c]$. Straight
transport is defined by $W'=Wa$, $W(0)=1$. The linear symbol of
$a\mapsto\log W(1)$ is

$$
u_\mu(p)=\frac{q_\mu(p)}{\mathrm ip_\mu},\qquad u_\mu(0)=1.
$$

Its inverse has an analytic expansion at each fixed field order. For
example its quadratic term is minus $u^{-1}$ times

$$
\frac12\int_0^1\mathrm ds\int_0^s\mathrm dt\,
[a_\mu(x+t\widehat\mu),a_\mu(x+s\widehat\mu)] .
$$

This fixes the Magnus sign and the nonlinear gauge convention. Uniqueness
of the inverse coefficients transports the endpoint gauge law to
$sa=\mathrm dc+[a,c]$.

In these connection coordinates the desired linear gauge map satisfies
$Lp=p$. Its correction $L-\mathbf1$ factors analytically through the
linear curvature. The explicit division for any analytic transverse row
$V_\nu(p)$, with $p_\nu V_\nu(p)=0$, is

$$
V_\nu(p)=\sum_\rho p_\rho
\int_0^1 t\{
 (\partial_\rho V_\nu)(tp)
 -(\partial_\nu V_\rho)(tp)
\}\,\mathrm dt.                                      \tag{2.1}
$$

Indeed the contracted integrand is

$$
t\frac{\mathrm d}{\mathrm dt}V_\nu(tp)+V_\nu(tp)
=\frac{\mathrm d}{\mathrm dt}\{tV_\nu(tp)\}.
$$

Replace the linear curvature by the full curvature, and the derivatives
in the analytic coefficient by covariant derivatives in one fixed order.
This gives a gauge-covariant extension of $T_g$. Extend $T_f$ on the
adjoint spinor by the same ordered covariant-derivative prescription.
They define an invertible covariant change of fields with the free parts
of §1.

There is a convergence assertion here, not just a formal replacement. If
a coefficient is analytic on a momentum polydisc of radius $R$, its
Taylor coefficients have geometric Cauchy bounds. At a fixed field order
$m$, placing at most $m$ connection insertions among $n$ derivatives
costs a polynomial in $n$. Differentiating a product replaces its
momentum by a sum of at most $m$ external momenta. On a smaller polydisc
with $mr<R$, the resulting bounds are a polynomial in $n$ times
$(mr/R)^n$. The curvature replacement and the finite endpoint transport
integrals have the same bound. The series therefore converge normally at
every fixed order needed here, including order four. The inverse maps
are obtained recursively by multiplying by their invertible free
symbols, and have the same property.

Pull back the continuum action by these covariant maps. Denote this
comparison action temporarily by $\overline S$. It is gauge invariant,
has exactly the fixed $S_2$, and has analytic cubic and quartic kernels.

## 3. The difference of the cubic actions is an analytic equation term

The cubic action reduction in
[mixed_ward.md, §2](mixed_ward.md#2-reduction-of-the-mixed-vertex-near-zero)
is stronger than a statement about its supersymmetry variation. It gives
the following action-level statements with analytic coefficients.

* In the polarized fermion Schur derivative, the two derivatives of the
  block contain a coarse fermion equation. Every nonzero lifted fermion
  image contains the same equation. The physical image differs from
  $\chi/\Pi$ by $R_fD\chi/\Pi$.
* The physical shifted gauge connection differs from $JA$ by a Maxwell
  equation. The transverse nonzero images have the displayed analytic
  factor $w(p_l)/z$ multiplying the coarse Maxwell equation. A
  longitudinal image in the continuum cubic vertex is a sum of Maxwell
  equations by its gauge Noether identity.
* The quadratic part of the connection reconstruction pairs with a
  linear Maxwell equation. The stabilizer's linear factor is
  $(L_s/z)(q\wedge J^{-1})T a$.

All image sums in these reductions converge normally. The square-root
changes of §1 also differ from their physical-image maps by equations.
For the fermion this follows, without commuting $R_f$ and $d$, from

$$
1-U=U^2(1+U)^{-1}X,
\qquad U=(1+X)^{-1/2},\quad X=\Pi^{-2}R_fd.
$$

In particular its external-equation factor is

$$
T_f-\Pi^{-1}\mathbf1
=-\Pi^{-3}U^2(1+U)^{-1}R_f(\Pi^2+dR_f)D.
$$

For the boson, $(1+zE)^{1/2}-1$ is an analytic matrix times $zE$, and
$zE=ET$ because $Ep=0$. The repaired part is a gradient. Differences
between the nonlinear covariant extensions and their linear parts pair
with a free equation in the cubic action.

Use here the **full covariant continuum coordinates** of §2, including
their nonlinear terms. The two actions have identical quadratic terms.
Their difference therefore changes at cubic order only by the linear
coordinate map; their common nonlinear coordinate corrections cancel.
The comparison action in these coordinates is the continuum action
itself. Consequently,

$$
S_3-\overline S_3=\langle S_2',\phi_2\rangle             \tag{3.1}
$$

for some analytic quadratic change of fields $\phi_2$. Its field types
are $aa,\psi\psi$ in the gauge coordinate and $a\psi$ in the spinor
coordinate. Equation (3.1) concerns the entire cubic action, so its
primitive is shared by the two supersymmetry channels.

Both actions have the same $S_2$ and the same standard first nonlinear
gauge law. Thus their cubic difference is invariant under the linear
gauge differential

$$
\gamma a_\mu=\partial_\mu c,\qquad
\gamma\psi=0,\qquad\gamma c=0.                         \tag{3.2}
$$

A generic primitive in (3.1) need not have this property. The next section
proves that an invariant primitive can be chosen. This is the step
needed before covariantization.

## 4. An invariant analytic primitive for an equation-exact cubic action

**Lemma.** If an analytic cubic action of field types $aaa,a\psi\psi$
is invariant under (3.2) and is a free-equation term, its quadratic
primitive can be chosen invariant under (3.2). This statement uses
independent incoming momenta for the quadratic primitive; it makes no
assumption that vanishing on a mass shell implies analytic division.

### 4.1 Linear symmetries with an arbitrary gauge ghost

Over the ring of convergent power series in one four-momentum, the free
resolutions are

$$
0\longrightarrow\mathcal O
 \mathop{\longrightarrow}^{p}\mathcal O^4
 \mathop{\longrightarrow}^{T(p)}\mathcal O^4
 \longrightarrow\operatorname{coker}T(p)\longrightarrow0,
                                                               \tag{4.1}
$$

$$
0\longrightarrow\mathcal O^4
 \mathop{\longrightarrow}^{d(p)}\mathcal O^4
 \longrightarrow\operatorname{coker}d(p)\longrightarrow0.
                                                               \tag{4.2}
$$

For (4.1), $T(p)v=0$ implies $p\wedge v=0$, since
$p\wedge T(p)v=p^2(p\wedge v)$ and the coefficient ring is a domain.
The Koszul complex of the four momentum coordinates gives $v=p\lambda$.
For (4.2), $d^2=-p^2\mathbf1$ proves injectivity.

Take the external product of two such resolutions with **independent**
momenta. It remains exact in positive degrees: the analytic extension in
the other momentum variables is flat, and the regular-coordinate and
Dirac injectivity arguments just used also hold with those independent
coefficients. Its degree-one boundaries are the two-equation
antisymmetric insertions and, in the Maxwell case, the gauge insertions.
Therefore a linear free variational symmetry with an arbitrary ghost
coefficient has the form

$$
\gamma\phi_2=\mathrm d\Lambda+\Theta S_2',                \tag{4.3}
$$

where the gradient is present only in the gauge output and $\Theta$
is equation-trivial in the graded pairing. At this step $\Theta$ is
linear in the ghost and independent of the physical fields. The gauge
$aa$ and spinor $a\psi$ parts are treated separately. The gauge
output of type $\psi\psi$ was already invariant.

Equation (4.3) follows by applying $\gamma$ to (3.1): the free Euler
derivatives are invariant under (3.2), and the cubic difference is
invariant. Finite exchange averaging of the preimages gives the stated
graded antisymmetry. This is an analytic tensor-resolution statement,
not inversion of a kinetic matrix on its characteristic set.

### 4.2 Removing the zero-ghost-momentum coefficient

The left side of (4.3) vanishes when the ghost momentum is zero. In the
fermion sector $d(p)$ is generically invertible, so this immediately
forces $\Theta|_{c\text{ constant}}=0$.

For the Maxwell sector it instead gives

$$
T(p)\,\Theta|_{c\text{ constant}}\,T(p)=0.                \tag{4.4}
$$

The following module argument supplies the necessary analytic gauge
division in (4.4). Let $Q=\mathcal O^4/\mathcal O p$, over the local
four-dimensional ring at $p=0$. The map $[v]\mapsto p\wedge v$
embeds $Q$ in a free module, so $Q$ is torsion free. Tensoring
$0\to\mathcal O\xrightarrow{p}\mathcal O^4\to Q\to0$ by $Q$
is still exact on the left: a nonzero coordinate $p_\mu$ cannot
annihilate $Q$. Thus $Q\otimes Q$ has projective dimension at most
two and depth at least two at the origin. It is locally free off the
origin. Any torsion would consequently have finite length, contradicted
by its positive depth. Hence $Q\otimes Q$ is torsion free.

The map induced by $T\otimes T$ on this tensor square is injective
where $p^2\ne0$, and is therefore injective everywhere. Equation
(4.4) implies, with analytic coefficients,

$$
\Theta|_{c\text{ constant}}=p\alpha+\beta p^T.             \tag{4.5}
$$

For explicitness let $p,k$ be the two incoming gauge-equation momenta,
with ghost momentum $h=-p-k$. If the right side of (4.5) is
$p\alpha(p)+\beta(p)p^T$, extend it by

$$
G(p,k)=p\alpha(p)-\beta(p)k^T,\qquad
G_{\rm sk}(p,k)=\tfrac12\{G(p,k)-G(k,p)^T\}.
$$

The zero-ghost-momentum coefficient has
$\Theta_0(p)=-\Theta_0(-p)^T$, so $G_{\rm sk}(p,-p)=\Theta_0(p)$.
Off the diagonal $G_{\rm sk}$ is still a sum of a left-$p$ gauge
term and a right-$k$ gauge term. Its product with $T(k)$ consequently
changes only $\Lambda$ in (4.3). Subtract it from $\Theta$. We have
therefore arranged $\Theta|_{c\text{ constant}}=0$ in both sectors.

### 4.3 Two explicit contractions

Let $h$ be the ghost momentum, keeping one physical momentum fixed.
Hadamard division gives

$$
\Theta(h,k)=\sum_\mu h_\mu
 \int_0^1(\partial_{h_\mu}\Theta)(th,k)\,\mathrm dt .      \tag{4.6}
$$

Replace $h_\mu c(h)$ in (4.6) by $a_\mu(h)/\mathrm i$.
This constructs an analytic $X(a)$ with $\gamma X=\Theta$.
Projecting to its equation-trivial graded part preserves this equality.
Subtract $X(a)S_2'$ from $\phi_2$. Its contraction with $S_2'$
vanishes, so (3.1) is unchanged. The spinor primitive is now invariant;
the remaining gauge primitive satisfies

$$
\gamma\phi_2'=\mathrm d\Lambda.
$$

Applying $\gamma$ gives $\mathrm d\gamma\Lambda=0$. Multiplication
by the output momentum has no torsion on analytic scalar kernels, so
$\gamma\Lambda=0$. At zero ghost momentum the same argument gives
$\Lambda|_{c\text{ constant}}=0$.

Here the final primitive can be written by the elementary jet
contraction. For $n$ commuting derivative indices, split a connection
jet into its completely symmetric part and its curvature part:

$$
\begin{aligned}
S_{\mu;\alpha_1\ldots\alpha_n}
 &=\frac{1}{n+1}\left(
 \partial_{\alpha_1}\cdots\partial_{\alpha_n}a_\mu
 +\sum_{j=1}^n
 \partial_\mu\!!\prod_{i\ne j}\partial_{\alpha_i}a_{\alpha_j}
 \right),\\
\partial_{\alpha_1}\cdots\partial_{\alpha_n}a_\mu-S_{\mu;\alpha_1\ldots\alpha_n}
 &=\frac{1}{n+1}\sum_{j=1}^n
 \left(\prod_{i\ne j}\partial_{\alpha_i}\right)
 (\partial_{\alpha_j}a_\mu-\partial_\mu a_{\alpha_j}),\\
\gamma S_{\mu;\alpha_1\ldots\alpha_n}
 &=\partial_\mu\partial_{\alpha_1}\cdots\partial_{\alpha_n}c.
\end{aligned}                                                   \tag{4.7}
$$

The curvature part is closed. On polynomials in these variables replace
one differentiated ghost by the corresponding symmetric connection jet
and sum with the graded derivative sign. The anticommutator with
$\gamma$ counts symmetric jets plus differentiated ghosts. Divide by
that count on its positive eigenspaces. The resulting homotopy has

$$
\gamma H+H\gamma=1-\pi,
$$

where $\pi$ sets symmetric jets and differentiated ghosts to zero.
Since $\Lambda$ vanishes for an undifferentiated ghost,
$\pi\Lambda=0$. Thus $\Lambda=\gamma(H\Lambda)$. Subtract
$\mathrm d(H\Lambda)$ from the gauge primitive. Its contraction with
the Maxwell equation is zero by the free gauge identity. The resulting
primitive obeys (3.1) and $\gamma\phi_2=0$.

These operations preserve convergent, rather than just formal, momentum
series. Equation (4.7) has $n+1$ summands with a factor $1/(n+1)$.
At quadratic field degree the counting denominator in $H$ is either
one or two. Hadamard division and differentiation cost at most
polynomial factors in the derivative degree on a smaller polydisc. The
analytic module splittings in §§4.1–4.2 are over the convergent local
ring and already yield convergent germs. This proves the lemma.

## 5. A single covariant field map and its complete quartic coefficient

Apply the lemma to (3.1). Each gauge input of its invariant quadratic
primitive is transverse independently. Apply (2.1) to that input; in the
$aa$ term apply it to both inputs. The coefficients now multiply
linear curvatures, or a linear curvature and a spinor. The
$\psi\psi$ term has no gauge input. Replace these curvatures and their
derivatives by their covariant versions, as in §2. Constant color
averaging supplies adjoint covariance without changing (3.1).

This gives a covariant change of fields whose quadratic part is the
chosen primitive. Compose it with the covariant maps of §2. Write the
first three homogeneous terms of the resulting continuum fields as

$$
\phi(A,\chi)=\phi_1(A,\chi)+\phi_2(A,\chi)+\phi_3(A,\chi)+\cdots .
$$

The notation in this formula refers to the **composed** map; in
particular its linear term is $(T_gA,T_f\chi)$, and its higher terms
include the endpoint, curvature and covariant-derivative corrections.
They are fixed by the preceding construction. Define the corrected
action by evaluating the continuum action on these fields. Its first
three relevant coefficients are exactly

$$
\begin{aligned}
S_{\rm new,2}&=S_{\rm cont,2}(\phi_1)=S_2,\\
S_{\rm new,3}&=S_{\rm cont,3}(\phi_1)
 +\langle S'_{\rm cont,2}(\phi_1),\phi_2\rangle=S_3,\\
S_{\rm new,4}&=S_{\rm cont,4}(\phi_1)
 +\langle S'_{\rm cont,3}(\phi_1),\phi_2\rangle
 +\tfrac12\langle\phi_2,S''_{\rm cont,2}\phi_2\rangle
 +\langle S'_{\rm cont,2}(\phi_1),\phi_3\rangle .
\end{aligned}                                                   \tag{5.1}
$$

All Grassmann signs are those of evaluation and graded differentiation
of the same continuum functional. In particular the third term in the
last line is not restricted to bosons. The gauge component of
$\phi_2$ can contain a gluino bilinear; its substitution produces a
four-gluino term in (5.1).

Covariance of the full field map implies the **standard** gauge Noether
equations through quartic order,

$$
s_0S_{\rm new,3}+s_1S_2=0,
\qquad
s_0S_{\rm new,4}+s_1S_3+s_2S_2=0.
$$

In particular, since the original action satisfies the same equations,

$$
s_0(S_{\rm new,4}-S_4)=0.                                \tag{5.2}
$$

No independent-curl factorization of an integrated cubic or quartic
action has been assumed. Curl division was applied only to the inputs
of an invariant field map, whose momenta are independent.

## 6. Preserving the specified free supersymmetry

First pull the ordinary continuum symmetry back by the same covariant
field map. This gives one symmetry, and hence one quadratic variation
for both cubic channels. The fixed free charge is then obtained by an
exact equation-trivial and gauge symmetry, not by an on-shell
identification alone.

Before the gradient repair in §1, the physical link multiplier satisfies

$$
JF=\mathbf1-z(JJ^-{}^T+z\mathbf1)^{-1},
$$

where $J^-{}^T=J(-p)^T$. Consequently

$$
(\mathbf1+zE)^{1/2}JF-\mathbf1
=[(\mathbf1+zE)^{1/2}-\mathbf1]
-z(\mathbf1+zE)^{1/2}(JJ^-{}^T+z\mathbf1)^{-1}             \tag{6.1}
$$

is divisible by $z$ in the analytic matrix ring. Acting on the
spinor-vector bilinear, $z\psi=-d^2\psi$ is a fermion equation.
The repaired part of $T_g$ is a gradient. The regular physical-image
correction and every nonzero spinor image also contain a fermion
equation. The exact square-root identity in §3 gives the same assertion
for replacing $\chi/\Pi$ by $T_f\chi$.

Thus the difference between the two free gauge variations is an
analytic fermion-equation term plus a gauge transformation. Subtract
their free Ward equations. Injectivity of $d$, and analytic
continuation from its invertible locus, then forces the matching
spinor difference to be the paired gauge-equation term. This is an
off-diagonal equation-trivial symmetry, with the exact Majorana
transpose signs. Its cancellation is the algebraic identity

$$
\langle E_a,-K(\xi)^TE_\psi\rangle
+\langle K(\xi)E_a,E_\psi\rangle=0,                       \tag{6.2}
$$

with the graded pairing used consistently. Replace the free Euler
derivatives in (6.2) by those of $S_{\rm new}$, and the free gradient
by the full standard gauge transformation with the same field-dependent
parameter. Both additions are exact symmetries. Their free part is
exactly the required difference. The resulting symmetry therefore has
the **original** $\delta_0$.

For clarity the inverse chain rule also specifies the nonlinear
transformations constructively. Let $r_0,r_1$ denote the linear and
quadratic ordinary continuum transformations and let the continuum
fields be the composed series of §5. Before adding (6.2), write its
induced variations as $\overline\delta_j$. They satisfy

$$
\begin{aligned}
\phi_1\overline\delta_0&=r_0\phi_1,\\
\phi_1\overline\delta_1&=r_0\phi_2+r_1(\phi_1)
 -(\mathrm d\phi_2)\overline\delta_0,\\
\phi_1\overline\delta_2&=r_0\phi_3
 +(\mathrm d r_1)_{\phi_1}\phi_2
 -(\mathrm d\phi_2)\overline\delta_1
 -(\mathrm d\phi_3)\overline\delta_0.
\end{aligned}                                                   \tag{6.3}
$$

In (6.3), $\phi_1$ on the left means its invertible linear map, and
$\mathrm d\phi_j$ is its field derivative. Expanding the exact
symmetries added in (6.2) supplies their contributions at each order.
Equation (5.1) and this single transformation give simultaneously

$$
\delta_0S_3+\delta_1S_2=0,
\qquad
\delta_0S_{\rm new,4}+\delta_1S_3+\delta_2S_2=0.           \tag{6.4}
$$

The first equation includes $AA\chi$ and $\chi^3$; the second
includes $AAA\chi$ and $A\chi^3$. No separate choice of the shared
quadratic transformation is made in these channels.

## 7. Its four-gluino contact and the exact nonzero Taylor coefficient

There is a useful check on what action has been constructed. Work first
at generic nonzero internal virtualities and on free external fields,
on the gauge quotient. In coordinates with identity free map the cubic
derivative of a pullback satisfies

$$
S'_{\rm new,3}=S'_{\rm cont,3}+S''_{\rm cont,2}\phi_2
\quad\text{on free external fields}.
$$

Substituting this and (5.1) into the amputated tree functional gives

$$
\begin{aligned}
S_{\rm new,4}-\tfrac12\langle S'_{\rm new,3},
 (S''_{\rm cont,2})^{-1}S'_{\rm new,3}\rangle
={}&S_{\rm cont,4}
 +\langle S'_{\rm cont,3},\phi_2\rangle
 +\tfrac12\langle\phi_2,S''_{\rm cont,2}\phi_2\rangle\\
&-\tfrac12\langle S'_{\rm cont,3},
 (S''_{\rm cont,2})^{-1}S'_{\rm cont,3}\rangle
 -\langle S'_{\rm cont,3},\phi_2\rangle
 -\tfrac12\langle\phi_2,S''_{\rm cont,2}\phi_2\rangle\\
={}&S_{\rm cont,4}-\tfrac12\langle S'_{\rm cont,3},
 (S''_{\rm cont,2})^{-1}S'_{\rm cont,3}\rangle .
\end{aligned}                                                   \tag{7.1}
$$

The term containing $\phi_3$ has vanished by the external equations.
The same calculation with the invertible linear maps gives (7.1) on the
corresponding external polarizations. Fermionic internal contractions
use the graded stationary pairing specified in
[quartic_gluino_matching.md](quartic_gluino_matching.md).

The original action is bilinear in the gluino, so its bare four-gluino
coefficient is zero. Its cubic action has been held fixed. On free
external gluinos, its conserved physical-image current is exactly the
current $j$ used in the matching calculation. Equation (7.1) therefore
forces the following bare quartic correction on these external legs:

$$
\left.(S_{\rm new,4}-S_4)\right|_{\chi^4,\ \text{free legs}}
=-\frac12\left\langle j,
 E(\mathbf1+zE)^{-1}j\right\rangle .                     \tag{7.2}
$$

This is an on-external-equations identity; off-shell terms proportional
to those equations depend on the chosen primitive. The right side is
analytic through $z=0$, so it continues from the generic-virtuality
calculation. No undefined exchange propagator is evaluated in a channel
whose current vanishes.

For the exact four-null polarization and existing color factor in
[quartic_gluino_matching.md](quartic_gluino_matching.md), (7.2) gives

$$
\left.\frac{\mathrm d^2}{\mathrm d\tau^2}
 [\eta_1\eta_2\eta_3\eta_4](S_{\rm new,4}-S_4)
 \right|_{\tau=0}
=\frac{40}{3}
 \big\langle[T_0,T_1],[T_0,T_1]\big\rangle .               \tag{7.3}
$$

This is the exact second derivative for the actual filtered kernel,
using its exact $E$ quadratic jet $\tfrac56T$. It is not a formula
for the entire momentum-dependent coefficient. It also is not a proof
that continuum tree matching is the only possible supersymmetric
quartic completion. Here matching follows from the particular covariant
continuum pullback that constructed (5.1).

## 8. Scope and exact replay

The new result is the existence and construction of a complete local
quartic correction for the fixed quadratic and cubic data. It retains
the original free supercharge and the standard gauge Noether equations.
It supplies a convergent germ, rather than a finite Taylor-jet ansatz or
an assertion based solely on on-shell zeroes. The proof does not identify
the original quartic coefficient with the corrected one, and it does not
claim a nonlinear, globally periodic extension from this local germ.

[local_quartic_completion.py](local_quartic_completion.py) checks the
Hadamard/curl division and the independent symmetric-jet/ghost
contracting identities exactly. Its finite-dimensional checks support
those displayed algebraic operations; the analytic-ring and convergence
arguments are in §§2–4. The separate
[graded pullback replay](quartic_pullback.py) and
[four-gluino calculation](quartic_gluino_matching.py) check the quartic
chain rule and (7.3).
