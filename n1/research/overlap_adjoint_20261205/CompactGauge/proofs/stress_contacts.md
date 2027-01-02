# The stress tensor in the original coordinates

## Symmetry and normalization

Use the two intermediate mixed variations of
[the current multiplet](multiplet.md), with their
physical columns at the same fixed references as
[the two currents](current.md). Keep the axial
vector $R_\mu^{\rm ax}$ in the units where its
first variation has coefficient one on $J$. Let
$T_{\mu\nu},\widetilde T_{\mu\nu}$ be the vector
coefficients of $\bar Q_{\dot\alpha}J_{\mu\alpha}$
and $Q_\alpha\bar J_{\mu\dot\alpha}$, respectively.
Use the inverse spinor projection
$\overline{t^\nu_{\alpha\dot\alpha}}/2$ summed over
the two orthonormal spin frames. With the Euclidean
metric and the oriented volume form
$\varepsilon_{1234}=1$ take
$$
 \begin{aligned}
 C^1_{\mu\nu}&=\partial_\nu R_\mu^{\rm ax}
                 -\delta_{\mu\nu}\partial^\rho R_\rho^{\rm ax},\\
 C^3_{\mu\nu}&=\varepsilon_{\mu\nu\rho\sigma}
                     \partial^\rho (R^{\rm ax})^\sigma,\\
 \Theta&=T-C^1/2-C^3/4
              =\widetilde T+C^1/2-C^3/4 .                         \tag{1}
 \end{aligned}
$$
The equalities are in the separated quotient. Use an
exactly symmetric representative on the original
lists by averaging its two tensor positions. For a
derivative of an insertion use the distributional
derivative, or reduce the null difference with an
independent derivative column by [the incidence rule](reduction.md)
also at collisions. Both improvements have identically
zero first divergence by commuting derivatives.
The two antisymmetric projections of these improvements
are $-F/2,*F$ for $F=dR^{\rm ax}$ and Euclidean Hodge
dual $*$. On self-dual and anti-self-dual components
the two rows $(-1/2,1),(-1/2,-1)$ have determinant one.
The two components are detected by the independent
spin jets. This fixes the subtractions on each simple
copy. In the central sector take the quadratic Wick
multiplet of [the free action](inversion.md) and sum
over an orthonormal kinetic frame. In (1) use their
sum together with all simple copies.

For clarity about possible changes, a curl here means
a divergence on an antisymmetric pair with the first
stress index in that pair. It has no integrated action
on the gradient. The flux of the symmetric tensor on
each generator is fixed by [the translation proof](inversion.md).
On each simple ideal the two weight-three charged
scalars cannot supply an additional conserved trace:
their gradients are independent by the mass-plane
test also at charge order four. After the two curls
are removed a symmetric conserved difference with
zero flux would have a nonzero normalized free
limit with zero flux on the mass fields and on the
curvature-spin fields. These force respectively
the spin kinetic and Maxwell coefficients to vanish
by [the symmetric calculation](multiplet.md).
Normalize the hypothetical difference in the comparison
coordinates before taking this limit. Its divergence
and separated shell equations are homogeneous.

The central sum uses the actual mixed current actions,
which contract only identical colours. There is no
assumed two-dimensional space of improvements for
an arbitrary centre. For any flavour vector bilinear
of weight three its two vector curls work by the
same derivative identities. Their antisymmetric parts
are removed in the chosen symmetric representative.
To see the scope of the symmetric choice directly,
through weight four no simple singlet times a nonunit
central field is possible, since their minimum weights
are $3$ and $3/2$. A single central two-form or its
dual is antisymmetric. Its two-derivative symmetric
rank-two contractions use a divergence or a trace
and vanish on the free Maxwell jets, including the
dual equations. No scalar of weight two is available
for a scalar second derivative improvement. The
two-letter possibilities are the polarized Maxwell
and spin kinetic tensors, traces and derivatives
of the vector spin bilinears. Indeed in the spin
frame the traceless symmetric type is $[2,2]$.
Two curvatures give this type by one of each duality.
Two spinors with a derivative give it only in opposite
chiralities, with the derivative on either spinor.
Their sum is the vector derivative, their difference
the kinetic term. The divergence of the traceless
vector derivative on the free jets is half the
Laplacian of the vector and is nonzero for independent
momenta. A curvature trace has independent nonzero
gradient. For the conserved bilinears, polarization
of the free flux on a single curvature or spin
letter in the open frame determines every entry
of the flavour matrix, including the two dualities
with conjugate coefficients. The mixed supersymmetry
bracket selects the diagonal translation on each
letter. These tests are on the separated quotient.
Null differences upon changing any representative
still have their full incidence terms. This also
explains why an identically conserved antisymmetric
central field cannot be added to (1).

At cutoff evaluate the fixed linear combination of
top-four labels by the same linear lifts and the
full subset prescription of the current proof.
The scalar is determined by [the pressure and
energy selection](selection.md), including the
physical divisor with all returns. The two mixed
actions have zero four-space vacuum value separately
on that choice. In the selected point both still
have zero mean by the form adjoints and zero action
on the invariant line in [the fibre proof](vacuum_fibres.md).
Every improvement has zero expectation by translation
invariance. This fixes the additive identity before
identifying the Hamiltonian by integration.

## The translation contacts

For a compact smooth $f$, a list $F_I$ with joint
profile $\Phi$ and completed product denoted here
by $T(\cdot)$, form
$$
 \begin{aligned}
 L_\nu(f)={}& T(\Theta_{\mu\nu},F_I)
                      ((\partial^\mu f)(x_0)\Phi)\\
    &+\sum_{\substack{i\in I\\\mathrm{positions}}}
            T(F_I)\big(\partial_{i,\nu}(f(x_i)\Phi)\big) .
 \end{aligned}                                                     \tag{2}
$$
The second derivative acts on both factors. For
each nonempty incident set $A\subseteq I$ take the
normal operators $d_j^A$, common point $y$ and
multiplicities $m_j,m_A$ of [the reduction](reduction.md).
The first line is the null divergence at top five.
Apply (4) there using the additional normal $\partial_0$
on $f$ alone. Call its block coefficient $C^0_\nu(p)$
with formal variables $p_\lambda$ for these derivatives.
For a derivative at position $i$ in the second line
reduce the independent test derivative label through
its original top plus one. Retain its representative
and number on a singleton, and reduce the null part
on each larger incident set. Denote the resulting
one-block operator by $R_{\nu,i}$ with the sign for
moving $i$ first inside that set. The entire operator
on this set is
$$
 C^0_\nu(p)+
 \sum_{\substack{i\in A\\\mathrm{positions}}}
 R_{\nu,i}\left(d_{j,\lambda}^A+
             (\mathbf1_{j=i}-m_j/m_A)p_\lambda\right).             \tag{3}
$$
Indeed $d_j^A=\partial_j-(m_j/m_A)D_A$ and the common
derivative of $f(x_i)$ equals its derivative at that
slot. Expanding gives all multiplicities. The
constant coefficient vanishes by (2) of
[the enclosing identity](plateaux.md) and uniqueness
on each incident set, with numerical total derivatives
removed. Each remaining coefficient of $p^\alpha$
has output weight plus remaining normal order at
most $w_A+1-|\alpha|$. Apply these remaining normals
to $\Phi$ first, multiply the resulting common jet
by $\partial^\alpha f(y)$, then evaluate the output
including its assigned profile derivatives as a
completed insertion beside $F_{I\setminus A}$.
Bring $A$ first with its graded permutation sign.
Sum over $A$ and $1\le|\alpha|\le w_A+1$ in the
normal Taylor expansion. This is (2) for every test,
including all other coincidences. The plateau thus
gives the negative common test derivative exactly.
Linear profiles $x_\rho$ and $x_\nu$ near the list
in the alternating combination give the angular
action minus its orbital term, since
$\Theta_{\rho\nu}-\Theta_{\nu\rho}=0$. The extra
contact of [the original rotation](covariance.md)
is retained in the original coordinates. The
conjugating partitions there commute with common
derivatives and give the ordinary spin action in
covariant coordinates. This implements the
[normal-jet rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/translations.md)
with arbitrary kinetic factors.

## Measured and selected readings

Include the stress position in [the measured
evaluation](motion.md). On product tests perform
its partial evaluation $\mathcal M$ with the
other arguments held fixed, leaving **ordinary
central ends and their equation insertions** in
the polynomial product. These have translation
terms of their own in (2). An integrated numerical
contact translates by a change of variable with
unit Jacobian. Its actual derivatives on incident
slots are obtained by the same product rule in
(3). In particular a shared-root number is kept
with its true matrix of displaced clovers. Formal
slots read as zero after that evaluation have
no additional action. For an independent measured
system translate all its supports, vertices, tie
offsets, stencils and noises, identifying the
same Borel arguments. The conditional coefficient
measure is unchanged. Differentiation thus acts
only on the remaining smooth variables. It does
not act on a Borel link function.

For $q$ continuous measured positions and required
order $k$ on the outputs, (3) of the measured
evaluation gives a sufficient order $k+(m+4)q+2$
on the joint tests. Use just $k$ for $q=0$. This
proves the identity on overlapping smooth supports
by absolute Fourier approximation, and excludes
any further distribution invisible on products.
The two-norm extensions keep the stated path
domain and use positive gaps from differentiated
collisions. For the selected component first put
the two distant words of [the preparation](vacuum_choice.md)
outside the supports, then let them tend to
infinity. They have no incident derivatives on
a plateau enclosing the chosen list alone. The
same coefficients therefore hold in the selected
reading.
