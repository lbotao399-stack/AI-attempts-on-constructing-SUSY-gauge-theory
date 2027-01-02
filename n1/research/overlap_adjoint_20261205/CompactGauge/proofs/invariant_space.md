# Translations and the vacuum space

## Projection before choosing a component

Start on the [open frame space](full_cone.md) with the
whole multiplets of fields invariant under the connected
group. Write $E=\mathbf1_{\{0\}}(H)$ and
$\mathcal K=E\mathcal H$. The cone gives zero spatial
momentum on this space. For compact Euclidean polynomial
lists $W,A$, with all internal completions, there is a
form $L$ invariant under displacement of either list, with
$$
 \begin{aligned}
 L(\vartheta W,A)&=\langle [W],E[A]\rangle
                          &&(W,A\text{ in the positive half}),\\
 |\omega(W T_x A)-L(W,A)|&\le C_{W,A}
 \begin{cases}
 |x|^{-2}&\text{both even},\\
 |x|^{-3}\log |x|&\text{both odd}
 \end{cases}
                          &&(|x|\text{ large}).
 \end{aligned}                                                     \tag{1}
$$
Mixed parities vanish. In [the two-plane calculation](two_planes.md)
use the full cone in every direction and identity
projection. At a real common displacement each pairing
is already the same expectation, including the same
contraction of all open components. Tube continuation
therefore uses no projected quarter-turn hypothesis.
In its final section the nonnegative odd half-difference
$m$ has $m''+3m'/r-3m/r^2\ge-C r^{-5}$ and tends to zero.
The even sum satisfies $(r^3 S')'\ge-C r^{-3}$ for the
trivial character. Opposite character signs give the
individual $C r^{-2}$ bounds directly. The comparison and
integration there give (3) of that calculation with
identity projection. In particular $E$ kills every odd
vector by heat invariance and density.

Choose an oriented axis with component of $x$ at least
$|x|/2$, split the heat gap in half and multiply those
two norm bounds by Schwarz on the complement of the
invariant space. The remaining pairing is independent
of both heat lengths and transverse displacement. Two
perpendicular axes give the same constant by taking
displacement large along their sum. A third axis
identifies opposite orientations. Any fixed shift of
one input can be absorbed in the displacement. This
proves (1).

For any normal $a$ let $\vartheta_a$ be reflection with
the antilinear spin action and reversal. By (1) and
simultaneous covariance $L(\vartheta_a B,B)\ge0$ for
every list after translating it to the positive side.
If it is zero then $L(W,B)=0$ for every $W$, by Schwarz
after independent translations. With $a,b$ perpendicular
and $A$ even put $B=A-\vartheta_a\vartheta_b A$.
The two reflections on even inputs are commuting
involutions, so $\vartheta_a B=-\vartheta_b B$.
Positivity forces both values to vanish. Thus $L$ is
invariant in its second argument under these half turns.
Two planes containing one common perpendicular and two
lines at half the desired angle give any plane rotation.
Odd inputs are already zero there. Hence $E[R_t A]=E[A]$
whenever the rotated lists stay positive, using the
coordinates of [the rotation law](covariance.md).
Continue the small real angle on the
[boost domain](boosts.md) to imaginary angles. Density
and taking adjoints give
$$
                   U(g)E=E U(g)=E                                 \tag{2}
$$
for the connected Poincaré group. The enclosing rows
and their adjoints kill $\mathcal K$ by (2) of
[the full cone proof](full_cone.md).

## The compressed local algebra

Use compact real-time polynomial fields on the smooth
domain $\mathcal D_\infty$, including the identity, and
write $c_A=E A|_{\mathcal K}$. All are bounded with
$c_A^*=c_{A^*}$ since $R=1+H$ acts on $\mathcal K$
as one and [the field estimate](operators.md) holds.
Odd compressions vanish. For homogeneous $A,B$ consider
the translation mean $T_L$ over
$$
        0\le x^0,x_2,x_3\le L,\qquad 3L\le x_1\le4L
$$
with volume divisor $L^4$. It tends strongly to $E$.
On joint spectral coordinates the multiplier is a phase
times the product of four interval means, bounded by
one and tending to the indicator of zero. For large
$L$ the translated $B$ is spacelike to $A$. Take
matrix elements between $v,w$ in $\mathcal K$. The
two orders, before their graded sign, average to
$$
        \langle A^* v,T_L B w\rangle,\qquad
        \langle T_L B^* v,A w\rangle .
$$
Pass to the limit by [locality](locality.md). This
proves ordinary commutation of all the compressions
since odd ones vanish. The generated von Neumann
algebra on $\mathcal K$ is maximal abelian. Indeed
$c_A\Omega$ have dense span by projection of the
local core. In the cyclic spectral model every operator
in the commutant agrees on indicators with multiplication
by its value on one. The bound on indicators gives the
essential bound, and simple functions are dense.

For $z$ in this algebra define $\widehat z A\Omega=A z\Omega$.
Positivity and commutation give
$$
  \|A z\Omega\|^2=\|c_{A^*A}^{1/2} z\Omega\|^2
                      \le\|z\|^2\|A\Omega\|^2 .
$$
Thus the extension is bounded. It commutes with the group
by (2) and covariance on local vectors, hence with every
energy power and $E$. Restriction to $\mathcal K$ recovers
$z$ by testing on $c_A\Omega$. Testing on two local vectors
with $c_{B^*A}$ gives adjoint preservation. Commutation with
each local field on the dense polynomial span extends to
smooth vectors by the graph cores and bounds, so the lift
is multiplicative. Parity commutes since $\mathcal K$
is even. On local vectors and for either enclosing row
$$
       Q\widehat z A\Omega=[Q,A\}\,z\Omega=\widehat z Q A\Omega .
$$
Here the single-field action and the graded product rule
are those of [the real-time fields](locality.md). The
form bound extends the identity to $D(H^{1/2})$ and heat
regularization gives it on the closed graph. These
arguments implement the [compression method](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/center.md)
on the whole open frame, including mixed fields.
