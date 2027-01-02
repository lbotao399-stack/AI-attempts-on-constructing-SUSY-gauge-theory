# Current and angular shells at infinity

## Large heat times for a single field

On the reducing space of [the two planes](two_planes.md)
write $O(t)=[O(ta)]_a$ and use $\partial$ for the
translation generators with the signs of
[the cone proof](one_cone.md). On each simple orbit
we prove for $t\ge1$
$$
 \begin{aligned}
 \|J(t)\|+\|\bar J(t)\|&\le C t^{-5/2},\\
 \Theta_{\mu\nu}(t)&=\Theta^>_{\mu\nu}(t)
                              +\partial_\mu\partial_\nu\pi(t),\\
 \|\Theta^>(t)\|&=o(t^{-3}),\qquad
 \|\partial^\alpha\pi(t)\|\le C_\alpha t^{-1-|\alpha|}.
 \end{aligned}                                                     \tag{1}
$$
All terms are orthogonal to the invariant space.
The free central currents and tensor satisfy the
stronger powers $t^{-7/2},t^{-4}$ with $\pi=0$
by their exact separated kernels. For the simple
summands the scalar field $\pi$ here is a vector
in the spectral space on the nonzero null cone.
It need not be a local field.

Use the [mass-shell calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/tails.md)
for the positive matrix of [the rotation proof](one_rotation.md).
At zero energy the charges and adjoints vanish
by (5) of [the cone proof](one_cone.md).
Using $\Lambda=Q\varphi$, its mirror and the
two variations on $R$ in (1) of
[the multiplet](multiplet.md) gives zero
invariant component of $J,\bar J$. The mixed
actions give the same for $\Theta$ since both
improvements are derivatives. It matters here
that the mixed numerical means vanish.

For the rest take $a=e_4$ by signed rotation.
Disintegrate the trace measure with heat weight
$e^{-E}$ at $m^2=E^2-|p|^2$ and then remove the
weight. The conditional matrix is covariant for
almost every mass. Test first on countably many
compact functions and a countable dense subgroup,
then extend by local finiteness. Lift one orbit
to the spin Lorentz group by integrating over
right stabilizer cosets with Haar measure on the
stabilizer. Local sections give the lift and its
local finiteness. On evaluating the two slots at
$D(g)A,D(g)B$ at $g$, covariance makes this lifted
measure left invariant. Hence it is a constant
positive form times Haar. The stabilizers are
the covers of the rotation group and the planar
Euclidean group, respectively, both unimodular.
Dividing out their Haar measure gives the fixed
invariant form transported against $d^3p/E$,
the invariant orbit measure by the mass-shell
Jacobian. The remaining mass measure is denoted
$d\sigma$. Each conserved slot satisfies the
constraint with $k=(-E,-ip)$, by testing its
divergence against its reflected divergence,
then using transport on the orbit.

For $m>0$ go to rest. The fourth current or tensor
index vanishes there. The form on symmetric
spatial tensors is $b_2P_2+b_0P_0$ on traceless
and trace parts, and on each chiral vector-spinor
$c_{3/2}P_{3/2}+c_{1/2}P_{1/2}$ with
$(P_{1/2})_{ij}=\sigma_i\sigma_j/3$ in orthonormal
spin frames. The four coefficients are nonnegative.
Under a boost to $p$ the third spatial entry
reads a real rest vector $v$ of squared length
$1+p_3^2/m^2$. The tensor reading at $33$ and
the spin trace at 3 are
$$
     (2b_2+b_0)|v|^4/3,\qquad
      (4c_{3/2}+2c_{1/2})E |v|^2/(3m).
$$
Use $\|P_0(v\otimes v)\|^2=|v|^4/3$ and
$(v\cdot\sigma)^2=|v|^2$, with boost spin
Gram trace $2E/m$. Any diagonal reading costs
$C B(E/m)^l$ where $B$ is the corresponding
sum and $l=4,3$, respectively. Restrict the
displayed positive heat integral to
$1<p_3<2,\ |p_1|,|p_2|<1$. This gives
$\int B m^{-l}e^{-tm}d\sigma<\infty$ at every
$t>0$, using half the damping for $m>1$.
With $d^3p/E$ integrated radially against
$E^l e^{-2tE}$ the squared norm thus costs
$$
          C t^{-2-l}\int B m^{-l}e^{-tm}d\sigma
                       =o(t^{-2-l})
$$
by dominated convergence on the positive masses.

On a nonzero null orbit the unipotent null
rotations are unitary on the finite quotient
and therefore act trivially. In a null basis
$k,l,e_1,e_2$ with $k\cdot l=1$ their generators
send $l$ to $e_i$, $e_j$ to $-\delta_{ij}k$,
and $k$ to zero. In the vector representation
only $k$ remains fixed, in the symmetric square
only $k k$ and the metric. Conservation eliminates
the latter. Thus $\Theta=kk\pi$ and $R=k\pi_R$,
with constant scalar Gram on the orbit. These
vectors are in the matrix space after heat damping,
since integration of $E^{2j}e^{-2tE}$ against
$d^3p/E$ gives $C_j t^{-2-2j}$. They may be
obtained first on compact energy slices by
dividing the time components by their nonzero
powers of $E$.

On such slices the bounded odd operators commute
with all joint projections. In a measurable
orthonormal frame each entry acts by multiplication,
by testing the constant function on finite pieces.
The anticommutator $E+p\cdot\sigma$ has rank one
with the column line of the spin matrix
$k_{\beta\dot\gamma}=t^\mu_{\beta\dot\gamma}k_\mu$
by (5) of [the cone proof](one_cone.md).
A combination in the null direction and its
adjoint have zero squared norms. Consequently
$Q_{[\alpha}R_{\beta]\dot\gamma}=0$ on this
orbit, since $R_{\beta\dot\gamma}
=k_{\beta\dot\gamma}\pi_R$. The alternating
projection of (1) of [the two improvements](multiplet.md)
has coefficient $-r/3$ on
$\epsilon_{\alpha\beta}\bar\Lambda_{\dot\gamma}$.
Thus the correction term vanishes on this orbit
and likewise in the mirror equation. Now $J=QR$,
$\bar J=-\bar Q R$ there. The bound $2E$ on
squared variations gives spectral density at most
$C E^3$ against $d^3p/E$. Integration gives
$C t^{-5}$. This proves (1) without a lower
mass threshold.

## The completed word on the other side

Let $W$ be any fixed polynomial word on compact
joint tests in a ball, with its actual completions
on all diagonals. Approximate a point $x$ at
large distance by smooth insertions across a
coordinate plane. In the cone $s=x\cdot a>|x|/4$
place the plane at $s/2$. The single field is
in $\mathcal K_a$, so the other side may be
projected there. By (1) and (3) of
[the projected estimate](two_planes.md), at
$R\le |x|\le2R$,
$$
 \begin{aligned}
 |\omega(J_\mu(x)W)|+|\omega(\bar J_\mu(x)W)|
      &\le C_W R^{-4}\sqrt{\log R},\\
 \omega(\Theta_{\mu\nu}(x)W)
    &=F^{>,a}_{\mu\nu}(x)+\partial_\mu\partial_\nu P^a(x),\\
 |F^{>,a}|&\le\epsilon(R) R^{-4},\qquad
      |\partial^j P^a|\le C_j R^{-2-j},\qquad \epsilon(R)\to0 .
 \end{aligned}                                                     \tag{2}
$$
Use parity on the other side, removing the
invariant component for even $W$. In differentiating
$P^a$ keep the plane fixed locally and use the
translated spectral vector of $\pi$. Moving that
plane gives the same answer by the semigroup.
The estimates are continuous on a fixed higher
compact test norm by the projected estimates.
For complex time with $|\Im x_4|\le|\mathbf x|/8$
the first bound holds in $|\mathbf x|$ uniformly
in real time. Choose a spatial normal with
$s\ge|\mathbf x|/\sqrt3$ and retain heat $s/4$
on the single-field side. The cone on that
side absorbs the imaginary translation. The
same argument permits derivatives by the strip
bound. These extensions use the positive
margin from the entire support of $W$.

## Radial angular shells

Use $f_R(x)=\eta(|x|/R)$ smooth equal to one
inside $R$ and zero beyond $2R$. Each enclosing
action is independent of the large radius by
the [divergence equations](reduction.md) away
from the word, and symmetry for the angular
shell. The first line of (2) integrates against
$\nabla f_R$ at cost $C_W R^{-1}\sqrt{\log R}$.
The stress costs $C_W/R$ on a translation.
For a rotation the first term of the tensor
estimate costs $C\epsilon(R)$.
It is necessary to handle the light Hessian,
which gives no vanishing from absolute powers
alone.

On two overlapping cones the Hessian of
$P^a-P^b$ costs $2\epsilon(R)R^{-4}$ by the
common left side of (2). Integrating on the
common ray to infinity, first for gradients
then values, gives the difference bound
$C R^{-2-j}\sup_{s\ge R}\epsilon(s)$ for
$j=0,1$. For a radial $f_R$ use the identity
of [the exterior calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/exterior.md)
$$
 \begin{aligned}
 \partial_\mu f_R\,
    (x_\rho\partial_\mu\partial_\sigma P
             -x_\sigma\partial_\mu\partial_\rho P)
     &=\partial_\mu V_\mu[P],\\
 V_\mu[P]&=\delta_{\mu\sigma}
 (x_\rho\nabla f_R\cdot\nabla P-P\partial_\rho f_R)
                         -(\rho\leftrightarrow\sigma).
 \end{aligned}
$$
Repeated Euclidean axes here use the orthonormal
metric. In the expansion the Hessian of $f_R$
is the sum of a multiple of the identity and
a multiple of $xx^T$. The latter cancels by
alternation and the former cancels the two
first derivatives of $P$ from the second term.
Use a smooth degree-zero partition on the eight
cones and integrate by parts. In the sum against
its gradients subtract the same $V[P^b]$ at
each point, choosing a cone with largest $x_b$.
The gradients cost $C/R$ and the differences
of $V$ at most $C R^{-3}\sup_{s\ge R}\epsilon(s)$.
Thus the entire integral tends to zero.

By conservation the limiting zero is the
expectation at **any** enclosing plateau.
Summing over the orbits and the center gives
$$
     \omega(QW)=\omega(\bar Q W)=\omega(p_\nu W)
                                =\omega(m_{\rho\sigma}W)=0 .       \tag{3}
$$
The odd charges may also be taken separately
on the orbits. For one centered representative
the connected action with a separated completed
spectator is determined by [the contact formula](reduction.md).
The number in that action vanishes by (3) since
the outputs are centered. On a noncentered field
remove its mean first and act trivially on the
number. Disjoint plateaux compute the graded
sum on separated groups. This proves the global
identity on separated local fields and the
enclosing identity on completed polynomial
words. The rotation within a coincident group
is treated separately.
