# Large-time bounds for the tensor and both currents

OpenAI Codex, 2027-01-01. Apply
[the stress decomposition, Lemma 3](../../research/overlap_adjoint_20261205/overlap_rotations_dec26.md)
and [the spinor estimate, Lemma 2](../../research/overlap_adjoint_20261205/overlap_charge_limits_dec26.md)
on the reducing subspace of singlecone (6). We need
their hypotheses only on the matrix of singleangles.

For a coordinate normal $a$ denote $[O(ta)]_a$ by $O(t)$.
In $\mathcal K_a$, with $\partial$ acting by the joint
generators, we have for $t\ge1$
\[
 \begin{split}
 \|J(t)\|+\|\bar J(t)\|&\le C t^{-5/2},\\
 \Theta_{\mu\nu}(t)&=\Theta^>_{\mu\nu}(t)
                      +\partial_\mu\partial_\nu\pi(t),\\
 \|\Theta^>(t)\|&=o(t^{-3}),\qquad
 \|\partial^\alpha\pi(t)\|\le C_\alpha t^{-1-|\alpha|}.
 \end{split}                                                       \tag{1}
\]
All four families evolve by the heat semigroup and
have zero projection onto its invariant space.

## 1. Spectral coordinates

Take $a=e_4$ by proper signed transport. Zero energy
is zero joint momentum by singlecone (6).
Both charges and their adjoints vanish there by (5)
there. Thus $J,\bar J$ vanish there by tensor (2)
and the equations for $\Lambda,\bar\Lambda$. The
stress vanishes by tensor (1), since improvements are
derivatives. These tests use selection (5) for the
uncentered odd variations.

For the other orbits we spell out the interpretation
of the positive matrix in singleangles (2). Vectors
of the labels are symbols $A$ multiplied by the heat
and phase exponential, with Gram matrix measure $\rho$.
Test against the span of all these symbols. It is
dense in the matrix measure space by Fourier uniqueness
in $p$ and Laplace uniqueness in $E$ with each positive
heat damping. Include the vacuum as a scalar label.
On $m^2=E^2-|p|^2>0$ the measure is
$d\sigma(m^2)d^3p\,M_m(p)/E$, with $M_m$ the transported
positive form at rest. On the nonzero null orbit it
has the same expression with a single orbit factor.

Here is one justification avoiding point evaluation of
a measurable form at a chosen reference point. Disintegrate
the matrix after weighting the trace by $e^{-E}$ to
finite mass and then remove this weight on the fibers.
Covariance at fixed $m$ holds simultaneously for a
countable dense set of boosts and rotations by testing
on a countable dense set of compact continuous functions.
Local finiteness and uniform convergence of translated
tests extend it to the group. Lift the measure from the
orbit to the Lorentz group by integrating over each
right stabilizer coset with left Haar measure on the
stabilizer. Use smooth local sections and a partition
on the orbit. This lift is locally finite and independent
of the sections. Evaluating the lifted matrix on
$D(g)A,D(g)B$ at $g$ makes it left invariant by
singleangles (2), hence a constant positive matrix
times Haar measure. The stabilizers are the double
covers of the rotation group or the Euclidean motion
group in two dimensions, both unimodular. Right
stabilizer invariance gives invariance of that constant
form. Dividing out the same fiber measures gives the
assertion, since $d^3p/E$ is invariant by the change
of variables in the mass shell measure. A scalar
normalization per orbit is absorbed in the form.

Conservation is the contraction constraint with
$k=(-E,-ip)$ in each quotient. Indeed a divergence
has zero norm by testing against the reflected
divergence with positive distance. Transport from
each reference point then gives this condition on
the entire orbit for almost every mass.

## 2. Massive shells

At rest the index four vanishes. The symmetric spatial
tensor form splits as $b_2 P_2+b_0 P_0$ on traceless
and trace tensors. The spatial spinor-vector form is
$c_{3/2}P_{3/2}+c_{1/2}P_{1/2}$ on the two spins,
with $(P_{1/2})_{ij}=\sigma_i\sigma_j/3$ in spin
coordinates and all coefficients nonnegative. There
is one such form for each chirality. Under a boost to
$p$ a spatial index 3 reads a real rest vector $v$
of squared length $1+p_3^2/m^2$. A time index reads
a purely imaginary vector with squared norm $|p|^2/m^2$.
The diagonal tensor entry at $33$ and the spin sum
at 3 are respectively
\[
      \frac{2b_2+b_0}3 |v|^4,\qquad
      \frac{4c_{3/2}+2c_{1/2}}3\frac E m |v|^2 .
\]
Use $\|\operatorname{tr}(v\otimes v)I/3\|^2=|v|^4/3$,
$(v\cdot\sigma)^2=|v|^2$ and spin boost Gram trace
$2E/m$. Every entry costs at most $C B(E/m)^l$,
where $B$ is the corresponding coefficient sum and
$l=4,3$ respectively. Restricting the positive heat
integral of each displayed reading to $1<p_3<2$,
$|p_1|,|p_2|<1$ proves
$\int B m^{-l}e^{-tm} d\sigma<\infty$ for each $t>0$.
For $m>1$ use half the damping to absorb the factor
from $1/E$. The full norm squared at time $t$ is
bounded by
\[
    C t^{-2-l}\int B m^{-l} e^{-tm}d\sigma
\]
by radial integration, $d^3p/E$ costing $4\pi E\,dE$.
The integral tends to zero by dominated convergence.

## 3. Light shell

The unipotent null rotations act unitarily on the
quotient at a fixed null momentum and hence trivially.
Invariant vectors on a vector index are multiples of
$k$, on a symmetric two-tensor combinations of $k k$
and the metric. For instance in a null basis with
$k\cdot l=1$ and transverse orthonormal $e_i$, the
two infinitesimal actions send $l\to e_i$,
$e_j\to-\delta_{ij}k$, $k\to0$. Setting their
coefficients to zero gives the stated spans.
Conservation excludes the metric. Thus $\Theta=kk\pi$
on this orbit with constant squared norm for the
scalar $\pi$ by covariance, and $R=k\pi_R$ likewise.
Both scalar vectors multiplied by positive heat are
legitimate vectors of the matrix measure space, by
$\int E^{2j}e^{-2tE}d^3p/E=C_j t^{-2-2j}$.
This gives the claimed Hessian and all its bounds.

For the currents use the bounded-energy relations of
singlecone §3 on compact shells $0<d<E<D$ of this orbit.
The commuting odd actions are matrix operators on the
fibers. Indeed after an orthonormal measurable change
of frame the space has finitely many scalar components
on measurable subsets. Each matrix entry commutes with
indicator multiplication, hence acts by multiplication
as seen by testing the constant on each finite piece.
The anticommutator matrix $E+p\cdot\sigma$ has rank
one with range the column line of
$k_{\beta b}=t^\mu_{\beta b}k_\mu$, by (5) there.
In each null spin direction the sum of squared norms
of the action and its adjoint vanishes. Thus
$Q_{[\alpha}R_{\beta] b}=k_{[\beta|b}Q_{|\alpha]}\pi_R=0$.
By tensor (2),(5) this is
$-(r/3)\epsilon_{\alpha\beta}\bar\Lambda_b$ and the
mirror has the corresponding nonzero coefficient by
scale §3. In fact only vanishing of the correction
terms in tensor (2) is needed. Hence $J=QR$ and
$\bar J=-\bar Q R$ on the cone. The form bound
$2E$ in singlecone §3 bounds the squared norm density
of either by $C E^3$ against $d^3p/E$. Integration
gives $C t^{-5}$. This proves (1) without a threshold
or a claim of clustering of every invariant vector.
