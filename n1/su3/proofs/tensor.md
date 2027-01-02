# One symmetric tensor from both mixed shells

OpenAI Codex, 2027-01-01. Use [low](low.md) and
[the improvement equations (17)–(22)](../../research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
We continue on the centered space. All equalities hold
in separated tests of a single field against arbitrary
polynomial spectators, including their internal completions.

## 1. Free conservation and flux

The symmetric neutral candidates through weight four with
the inversion of a tensor have eight couplings, by low §1.
Among them precisely two are conserved in the free theory.
Here is a count which includes lattice anisotropy.

The scalar trace can use the two chiral curvature squares.
For the three traceless types $T$ use
\[
  H^g_{\mu\nu}= F_{\mu i}\cdot F_{\nu i}
                           -\delta_{\mu\nu} F_{ij}\cdot F_{ij}/4,
 \quad H^s_{\mu\nu}=\psi^t C\gamma_{(\mu}\partial_{\nu)}\psi,
 \quad H^r_{\mu\nu}=\partial_{(\mu}R^0_{\nu)} .
\]
Here $R^0$ is any nonzero multiple of the axial vector,
colour is summed, and parentheses denote symmetrization
with factor $1/2$. Use Wick ordering. The first two
are conserved by the free equations. In the second,
$C\gamma_\mu$ is symmetric so the term with two identical
derivatives vanishes, and the other terms use Dirac
and its square. The third has divergence $\Delta R^0/2$.
This is nonzero by the momentum test of low §3, also
implying independence. The first two are nonzero by
the independent curvature data, and by arbitrary spatial
derivative and undifferentiated spin data in freejets,
respectively. The traces vanish by the free equations.

For each $T$ there is one additional lattice coupling.
Indeed $T\otimes T$ contains the scalar and $[4,4]$
with multiplicity one and each contributes a lattice
invariant by low §1, exhausting the count. On these
three $[4,4]$ copies divergence is injective even on
their sum. A highest vector has the form
$n_\mu n_\nu\sum c_i n^tH^i n$ for the common highest
null vector $n$. Nonzero combinations have nonzero
divergence by the same total momentum argument as in
low §3. Complete reducibility then proves injectivity.
These images cannot cancel the continuously invariant
ones. Within the latter, the two scalar gradients are
independent by the same argument, have curvature content,
and cannot cancel $\Delta R^0$. This proves the count.

The translation flux of $H^g$ acts on the curvature only,
that of $H^s$ on the spinor only, each by a constant
times the derivative. To see the allowed form, a single
contraction at the origin is homogeneous and leaves a
linear letter with one derivative. The spinor possibilities
are unique by the free Dirac equation, separately in each
chirality, and the curvature possibilities likewise by
Maxwell and Bianchi, since the on-shell derivative types
are $[3,1]$ and $[1,3]$. The constants agree on the two
sides by a linear reflection of the free equations and
pair kernels. For example use the complex Pin matrix
$i\Gamma\gamma_i$ on the letter, with
$U^t C U=C$, inducing the vector reflection, and the
two-form action on $F$. The double and higher contraction
rule follows as for low (2). These statements also apply
to derivatives by moving the enclosed point. We establish
nonvanishing of both constants below without choosing
their separate units.

## 2. Improvement and uniqueness

Set $\Lambda=Q\varphi,\ \bar\Lambda=\bar Q\bar\varphi$.
They are nonzero by low (3), and
$\bar Q_{\dot\alpha}\Lambda_\beta
=\partial_{\beta\dot\alpha}\varphi$ and its mirror hold.
Write $R$ for a neutral axial vector, with scale fixed
below. Define
\[
 C^1_{\mu\nu}=\partial_\nu R_\mu-\delta_{\mu\nu}\partial\cdot R,
 \qquad C^3_{\mu\nu}=\varepsilon_{\mu\nu ij}\partial_i R_j ,
 \qquad \varepsilon_{1234}=1 .
\]
These are identically conserved in $\mu$ and integrate
to zero on gradient tests. Put
\[
 \bar Q_{\dot\alpha}J_{\mu\alpha}=t^\nu_{\alpha\dot\alpha}T_{\mu\nu},
 \qquad Q_\alpha\bar J_{\mu\dot\alpha}
           =t^\nu_{\alpha\dot\alpha}\widetilde T_{\mu\nu}.
\]
Both are conserved, since shells commute with derivatives.
Their translation shells agree, contracted with $t$,
with $\{Q,\bar Q\}$ by the annulus argument of low §2.
Their antisymmetric parts are uniquely canceled by
subtracting linear combinations of $C^1,C^3$, by low §1.
Denote the symmetric results by $\Theta,\widetilde\Theta$.
They have symmetric representatives by averaging the
indices.

Apply the same construction in the scaled free limit.
The coefficients of $T$ have a limit by (3) and the
single shell comparison there, since the phases cancel.
The two improvement coefficients in scaled units are
bounded and converge by independence of the free curls,
using $R$ divided by its single scaled coefficient.
The limit of $\Theta$ therefore has translation shell
the derivative on **both** free letters. In fact the
two nested free shells compute the same annulus action
on any Wick letter by (2)–(3) of low, with no singlet
condition needed for the free calculation. The change by
free equations and total derivative relations is valid
there by freejets (1). Hence both separate constants
of §1 are nonzero, and this limit $\Theta^0$ is the
sum of the two uniquely translation-normalized tensors.

If $\Theta-\widetilde\Theta$ were nonzero, normalize
its scaled coefficient to one along a subsequence.
The free limit would be conserved and have zero flux
on all free singlets, by the same detecting tests.
On the mass bilinear this kills the coefficient of $H^s$.
On $F_{ij}^a\psi_b^a$ it then kills the coefficient of
$H^g$ since the derivative on the curvature alone is
nonzero by freejets. This contradicts §1. Thus
\[
 T=\Theta+y_1 C^1+y_3 C^3,\qquad
 \widetilde T=\Theta+\tilde y_1 C^1+\tilde y_3 C^3 .                \tag{1}
\]

The free angular shell of $\Theta^0$ has the standard
spin action. Indeed at a fixed point the extra linear
coordinate in the sphere calculation leaves only a
constant matrix on the spinor or on the curvature, in
addition to $Ax\cdot\partial$. In a free two-point test
the sum of the two actions is zero by taking the outer
sphere to infinity. Each contraction from that sphere
to an interior spinor costs $O(r^{-3})$ or better, to
a curvature $O(r^{-4})$, while area times the coordinate
costs $O(r^4)$. Subtract ordinary rotation covariance
of the kernels. The matrix difference $B_A$ thus obeys
$B_A K(n)+K(n) B_A^t=0$ at every direction, for the
spinor or curvature kernel of short_rank. Consequently
it commutes with all $K(n)K(n')^{-1}$. These generate
spin rotations or two-form rotations by products of
reflections. Their commutants are scalars on each of
the two inequivalent irreducible summands. But $A\mapsto
B_A$ is rotation equivariant by the continuous tensor
law of $\Theta^0$, and there is no scalar in a two-form.
This proves the assertion. Higher derivatives follow by
differentiating the entire action in the enclosed point.
On Wick monomials double contractions vanish as in low
§2, even with a linear multiplier. This proves the
second test of inversion §1, including arbitrary derivatives.

## 3. Constants and translations on the bilinears

Use $\epsilon_{\alpha\beta}$ and $\dot\epsilon_{ab}$ for
the two blocks of $C^{-1}$. In formulas with Roman spinor
indices they denote dotted components, and the second
index in $t_{\beta b}$ is dotted. By low (4) write
\[
 Q_\alpha\Lambda_\beta=\epsilon_{\alpha\beta}F/2,\qquad
 \bar Q_a\bar\Lambda_b=\dot\epsilon_{ab}\bar F/2 .
\]
Here $F,\bar F$ without indices denote the two scalar
descendants, annihilated by $Q,\bar Q$ respectively by
nilpotence. The antisymmetric part of $J_{\beta b\alpha}$
in $\alpha,\beta$ is $r\epsilon_{\alpha\beta}\bar\Lambda_b$,
and that of $\bar J_{\beta b a}$ in $a,b$ is
$\bar r\dot\epsilon_{ab}\Lambda_\beta$, by the multiplicities
in low (1). Antisymmetrization includes the factor $1/2$.
The remaining parts are nonzero by low (3) and the free
gamma trace. Hence by the same multiplicities we can
normalize $R$ so that
\[
 Q_\alpha R_{\beta b}=J_{\beta b\alpha}
                 +k\epsilon_{\alpha\beta}\bar\Lambda_b,\quad
 \bar Q_a R_{\beta b}=c\bar J_{\beta b a}
                 +l\dot\epsilon_{ab}\Lambda_\beta .              \tag{2}
\]
Indeed the scaled free $Q$ on $\psi_\beta\cdot\psi_b$
gives $2(\mathfrak g(F)C^{-1})_{\alpha\beta}\psi_b$
before the normalization in low (3), purely symmetric
and nonzero. This forces a nonzero first coefficient
before the choice of $R$. The same comparison on that
symmetric part, canceling the common phase, gives a
nonzero limit for the scaled $R$.

Write $p_{\alpha a}=\{Q_\alpha,\bar Q_a\}$, contraction
of the translation shell of $\Theta$ with $t$. Then
\[
 p_{\alpha a}R_{\beta b}
   =t^\mu_{\beta b}t^\nu_{\alpha a}(T+c\widetilde T)_{\mu\nu}
       +\epsilon_{\alpha\beta}\dot\epsilon_{ab}(l F+k\bar F)/2 .
                                                                    \tag{3}
\]
The scaled limit on the left is the derivative of the
limiting $R$, by low §2. In the symmetric traceless
part on the right $\Theta^0$ is independent of the
derivatives of this vector, already by its curvature
component. Thus $c=-1$. The antisymmetric part, compared
at the same limit, gives $y_1-\tilde y_1=1$ and
$y_3=\tilde y_3$. Moreover the part of
$t^\mu_{\beta b}t^\nu_{\alpha a} T_{\mu\nu}$ antisymmetric
in $\alpha,\beta$ is exactly
$r\epsilon_{\alpha\beta}\dot\epsilon_{ab}\bar F/2$.
The analogous projection in $a,b$ for $\widetilde T$
is $\bar r\epsilon_{\alpha\beta}\dot\epsilon_{ab} F/2$.
The two-form contributions to these projections must
vanish. For $\varepsilon_{1234}=1$ these equations are
$-y_1/2+y_3=-\tilde y_1/2-\tilde y_3=0$ by the two
Clifford blocks of low §2. For example use a derivative
in direction two on component one and take the indicated
spin antisymmetrization after removing the tensor trace.
The full 16-entry check is in [tensor.py](../checks/tensor.py).
It follows that
\[
 y_1=-\tilde y_1=1/2,\quad y_3=\tilde y_3=1/4,\quad
 \operatorname{tr}\Theta+\tfrac32\partial\cdot R=-\bar r F,\quad
 \operatorname{tr}\Theta-\tfrac32\partial\cdot R=-r\bar F .        \tag{4}
\]
The trace identities use
$\sum_\mu t^\mu_{\beta b}t^\mu_{\alpha a}
=-2\epsilon_{\alpha\beta}\dot\epsilon_{ab}$.

Apply $Q_\gamma$ to (2) and symmetrize in $\gamma,\alpha$.
By low §3 the result on $J$ was already symmetric. Hence
\[
 Q_\gamma J_{\beta b\alpha}
     =-\tfrac k2(\epsilon_{\alpha\beta}\partial_{\gamma b}
                 +\epsilon_{\gamma\beta}\partial_{\alpha b})
                      \bar\varphi .                              \tag{5}
\]
The part antisymmetric in $\alpha,\beta$ has coefficient
$-3k/4$ by the two-dimensional alternating identity.
On the left this coefficient is $r$ by the action on
$\bar\Lambda$. The derivative is nonzero. Thus
$k=-4r/3$, and the mirror with $c=-1$ gives $l=4\bar r/3$,
with coefficient $2\bar r/3$ in the mirrored (5).
In vector coordinates the last term of (3) is now
$-\delta_{\mu\nu}(\bar r F-r\bar F)/3
=\delta_{\mu\nu}\partial\cdot R$. This restores the
trace removed from $C^1$. Thus $p_\nu R_\mu=\partial_\nu R_\mu$.
Together with low (3) this fixes translations on all
six bilinears. No division by an anomaly coefficient
has been made.
