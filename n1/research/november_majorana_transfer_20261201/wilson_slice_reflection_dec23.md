# Local frame contacts, separated Wilson signals and reflection

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana D01, D04, D06, D07, D10 and D12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original cube limit (1)–(7)](wilson_slice_limits_dec23.md)
through **731cf394a20c93b56c0a39ae81a074ba0115f5ca**.

## 1. Contacts determined at a single site

Use the first negative face in the two-face frame of
[local §1](wilson_slice_local_dec23.md). For its scaled vector
$x_f$ take both the unit covector along $x_f$ and the covector
$x_f$ itself, using the supplied metric and zero at zero.
The latter case uses the degree-one volume range of limits §1.
The color matrix of mixed contacts in this order is
$$
               \boxed{\begin{pmatrix}
                   1&2/\sqrt\pi\\
                   2/\sqrt\pi&3/2
               \end{pmatrix}.}                                     \tag{1}
$$
Indeed in a single color the Gaussian covariance of a spatial
face is the on-site restriction of the four-dimensional
orthogonal projection onto linear curls, by [all periods (2)](../joint65_20261211/wilson_all_periods_dec12.md)
and the ordered slice limit. In momentum space the rank of
this projection is three off zero since the kernel of the
derivative on one-forms is the line of the momentum difference.
All six diagonal entries averaged over momentum are equal by
permutations and translations. At zero the rank is zero.
Thus the finite torus diagonal of that projection is
$(1-N^{-4})/2$ and the limiting variance per color is $1/2$.
The radial density on $r>0$ of $|x_f|$ is
$4r^2 e^{-r^2}/\sqrt\pi$. Its moments of orders one and two
are $2/\sqrt\pi$ and $3/2$. This proves (1). Its determinant
is positive by strict Cauchy–Schwarz for this radius. Two
equations and two ordinary slots can read this determinant
with its field-order minus sign by equal real position profiles
of unit squared integral and fixed spin rows evaluating
$C^{-1}$ to one. Replacing the two factors by independent
mean vectors gives zero even on the diagonal.

## 2. A separated measurement

For the unit local frame use a spatial counting profile of
norm at most one at each of two specified times. Include the
spin and color components of the frame as in local §1.
For two ordinary rows $R,Y$ at cyclic distance $l$ with
$1\le l\le N/2$, the total variation of the normalized transfer
sum is bounded by
$$
 \left[\mu_R(|\log r|\le u)
           \mu_{Y^\dagger}(|\log r|\le u)\right]^{1/2}
            + C e^{-lu},\qquad 0<u\le1 .                            \tag{2}
$$
In fact the two-weight factor in [sheet (7)](../joint65_20261211/wilson_sheet_limit_dec12.md)
is at most $e^{-l|\log r|}$, and Cauchy–Schwarz applies to
the absolute summands separately in the two regions.
The measure of the adjoint is the push-forward by inversion
of the ratio. The total masses are bounded by local (2).
The same bound with a larger constant holds for the fixed
polynomial-growth functions of that note, using their bounded
spatial second moments. For any $l\to\infty$, including fixed
positive physical time separation, (2) tends to zero by
local (1), first at fixed $u$ and then as $u\downarrow0$.
The same argument applies to an arbitrary bounded spectral
test of norm at most one before the time sum.
Unrestricted time coincidences were treated by the joint
insertion in limits §4.

This conclusion is nonvacuous for the frame. With one
normalized site profile on a lower spin component, the
total two-weight mass is at least $1/(7+m)$. By
[joint odd blocks (1)](wilson_joint_odd_blocks_dec14.md)
the fiber anticommutator is the row quadratic form of the
inverse spatial scalar matrix, bounded below by this number
on a unit covector. The unit vector has length one almost
everywhere and the operator preserves Gauss invariants.
The physical $T'$ on this space has zero kernel by the
strictly positive Fock and magnetic multipliers and positive
kinetic eigenvalues. Thus the complete two-weight sum
equals the expectation of the anticommutator. Vanishing of
its shrinking low band coexists with nonvanishing total mass.

## 3. The order of limits and the spinor test

For bounded patch coefficients one may also take volume
first with $\beta=4\log(1/a)$ and mass fixed at each
spacing. At fixed spacing choose a common increasing-volume
subsequence for every coefficient of any countable family
of these fields and tests on compact supports, including
their reflected words, sublists and conjugates. This is
possible by the joint coherent bound in limits §2 with
$P=1$ and diagonal extraction. The Fourier seminorm
bound of limits §5 extends to the smooth test completions.
The error of comparison with the discrete scalar means
tends to zero as $a\downarrow0$ uniformly in all sufficiently
large sides: otherwise a contrary sequence of sides violates
limits §§2–5. Thus every such subsequential volume-first
reading has the same subsequent limit (2) of limits as the
fixed-volume-first and joint readings. No uniqueness at
fixed lattice spacing is needed.

On four-space take the three local unit-frame components
as internal labels of spinors. Also allow other fixed
real covectors of limits §1 as additional internal labels
on their volume domains, and include conjugates of complex
coefficients. The choice of spatial faces is shared by
the entire experiment. No spacetime tensor transformation
of individual magnetic planes is asserted here. On these
labels (2) of limits is invariant under simultaneous
translations and continuous spin rotations of the positions
and spinors. Indeed the diagonal identification and four-volume
are invariant, and the spin matrices $S$ obey
$S C^{-1} S^T=C^{-1}$ by the charge identity on the
Clifford generators. The fixed color Gram entries are
scalars. This proves covariance on the stated spinor
hierarchy after the volume limit.

Use the antilinear order reversal with $-C\gamma_0$ and
link reflection $t\mapsto1-t$ from
[radial reflection (1)](wilson_radial_reflection_dec23.md),
blob **a77e951fd50afc66d2617edd823f9807267e73b3**.
The two plaquettes are spatial, so their reflected frame
is exactly the frame computed at the reflected site,
also on the exceptional set. The reflected charge pairing
acquires a minus sign cancelled by order reversal.
For words supported in a fixed positive half-space with
a positive margin the equation self-contact has range one,
hence none crosses between the two halves eventually.
In the limit every mixed contact is internal to one
half as well. Thus for finite linear combinations of
such words, writing $s(F)$ for the limiting reading,
$$
             \boxed{\displaystyle
       \lim \langle(\Theta F_i)F_j\rangle
                       =\overline{s(F_i)}s(F_j).}                  \tag{3}
$$
This uses the same distribution on both halves, including
joint tests and all contractions within each. An odd half
has zero reading. The Pfaffian of the two ordered diagonal
blocks factors without a block permutation. The matrix in
(3) is positive semidefinite. Including the empty word its
quotient has dimension one. Its time translations act as the
identity. In particular (1) and the lower bound on total mass
in §2 supply neither a strictly positive-energy state nor
a mass gap for an interacting theory.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
