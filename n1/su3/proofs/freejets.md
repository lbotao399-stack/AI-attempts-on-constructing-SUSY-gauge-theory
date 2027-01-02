# The free null space with full octet multiplicities

OpenAI Codex, 2027-01-01. Use the definitions in
[short_rank](short_rank.md) and [the equation list,
§1](../../research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
We use a Cauchy data argument for the free rank.

## 1. Spanning solutions by the reflected kernel

At fixed parity and upper weight $\bar w$, in the enlarged
space of short §1, the free null space is spanned by
\[
 \begin{array}{ll}
 (\partial^0_\mu v,\gamma)+(v,\gamma+e_\mu),\\
 (P^a\partial^\alpha(\gamma_\mu\partial_\mu\psi^a)_\beta,\gamma),\\
 (P^a\partial^\alpha\partial_\mu F^a_{\mu\nu},\gamma).
 \end{array}                                                       \tag{1}
\]
Here $\partial^0$ is total differentiation on the **linear**
jets, $P^a$ any covariant polynomial multiplier with an open
octet index. Use homogeneous pieces in number of constituents,
spinor count and weight, with profile index $\gamma$ included
in total weight. They are null by integration by parts and
the separated free equations for Wick contractions.

Conversely move all profile derivatives onto the polynomial
by the first line. Test its reflection against the field
strictly in one half. In the free Wick form only pairings
between the two copies occur. We give the relevant mode
decomposition. At spatial frequency $k\ne0$ put $r=|k|$.
The scalar propagator between reflected points has factor
$e^{-r(t+s)}/(2r)$ by the one-dimensional inverse of
$-\partial_t^2+r^2$. For the curl, Fourier differentiation
at the endpoints gives the polarizations of $p\wedge e$
for $p=(k,ir)$ and spatial $e\perp k$. In fact the time
component of the potential carries a negative reflection
sign and the longitudinal spatial component cancels it
in the curl since $p\wedge(\hat k,0)=-i p\wedge e_4$.
The remaining two spatial components have positive weight
six. For the spinor, applying the numerator of wick (2)
with the physical minus and the reflection gives a positive
multiple of a rank-two orthogonal projector. Explicitly
write the reflected point first and its spatial displacement
minus the second point in the Fourier exponent $ik\cdot x$.
The matrix is
\[
 e^{-r(t+s)} C(1+i\gamma_4\slashed{\hat k})C^{-1}.
\]
This follows from $K=2\slashed\partial(4\pi^2|x|^2)^{-1} C^{-1}$
at the negative time argument. The spatial vector in a slash
has zero time component. Thus the ket polarizations, obtained
by conjugating that range, are the two solutions of the
Dirac equation for the ket momentum $(-k,ir)$.
Indeed $\bar\gamma_\mu=-C\gamma_\mu C^{-1}$ and
$(1-i\gamma_4\slashed{\hat k})$ has range the kernel of
$-\slashed{\hat k}+i\gamma_4$. Reverse $k$ on the ket for
a common choice of momentum. Colour contributes identity.

Hence the reflected norm for a smeared homogeneous Wick
polynomial is the integral of the squared polarized amplitude
on these modes, with ordinary symmetric and alternating
tensor powers. Reversal cancels the ordering sign on the
paired spinors. Different constituent contents are orthogonal.
If the norm vanishes for every compact smearing, use a
countable dense set and continuity on patches of nonzero
momenta to conclude that the polarized differential
polynomial vanishes on every such mode tuple. Indeed the
remaining profile transform is the integral against the
product of plane waves, which is nonzero on some bump in
the half. Independent positive dilations of the momenta
separate the homogeneous jet degrees on the tuple, using
one extra power for the curvature polarization.

For a homogeneous spinor jet of degree $l$, arbitrary
homogeneous spatial data determine the solution uniquely
by $\partial_4\psi=-\gamma_4\sum_{i<4}\gamma_i\partial_i\psi$.
The two momentum signs give complementary spinor ranges.
Since $(k\cdot x)^l$ span the spatial homogeneous polynomials,
the modes span all such solutions. For $F$ prescribe electric
and magnetic vectors on the initial plane. The two divergence
conditions hold there. The equations determine both normal
derivatives by spatial curls, preserving the divergences.
The signs $k,-k$, after allowing the parity of the power
$(k\cdot x)^l$, let one isolate either vector with arbitrary
polarization transverse to $k$. These data span the
divergence-free spatial jets. Indeed a degree-$l$ dual vector
polynomial annihilating them is parallel to $k$ for every real
$k$, hence equals $k$ times a scalar polynomial by comparing
the identities $k_i u_j=k_j u_i$ in the polynomial ring.
This is precisely the dual of divergence.

The kernel of restriction to these linear solution spaces
in the symmetric and exterior polynomial algebra is the
ideal of the defining linear equations, by taking adapted
bases. This argument uses alternating polarization in
the odd variables. Average the multiplier of each equation
over SU(3) with its free octet index to obtain the covariant
multipliers in (1). This proves spanning without imposing
a classical equation on the interacting fields.

## 2. The colour count

At homogeneous order $l$ the free spinor space per colour
has dimension $4\binom{l+2}2$ and the two transverse sets
have dimension $2(3\binom{l+2}2-\binom{l+1}2)$.
The divergence is onto by integrating in one direction.
Thus in jets §1 replace the single-colour multiplicities
by $2(l+1)(l+2)$ and $2(l+1)(l+3)$ respectively. The same
constant term over the six roots and two Cartan weights
gives the following dimensions. The last row is for
equations after moving profile derivatives, at exact weight.

| Weight | 3 | 7/2 | 4 | 9/2 | 5 | 11/2 | 6 | 13/2 | 7 | 15/2 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Radial invariants | 6 | 24 | 85 | 200 | 496 | 1140 | 2690 | 6040 | 13952 | 32224 | 75120 |
| On solutions | 6 | 24 | 69 | 160 | 354 | 792 | 1758 | 3840 | 8508 | 19128 | 42966 |
| Equations | 0 | 0 | 16 | 40 | 142 | 348 | 932 | 2200 | 5444 | 13096 | 32154 |

For the enlarged quotient through $\bar w$ sum the middle
row over weights of the indicated parity. For example the
even dimension through four is $75$, and the odd one
through $9/2$ is $184$. This includes the derivatives
which remain genuine fields.
