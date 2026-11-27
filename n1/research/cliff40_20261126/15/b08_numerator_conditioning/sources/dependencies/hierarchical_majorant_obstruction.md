# A uniform time-local Gram majorant fails for the actual hierarchical row

**24 November 2026. Exact obstruction to one C14 proof mechanism.**

The positive source-probe theorem in `full_block_source_probe.md` reduces a
source estimate to a compatible positive majorant that is block diagonal in
time, depends on spatial gauge links of that time slice only, and has a
cutoff-independent trace budget. This note proves that the actual repeatedly
composed scale-three forest row does **not** admit such a pointwise majorant
over the entire compact gauge domain.

This does not disprove C14. It identifies the part that must instead use
gauge integration, weighted estimates for temporal holonomies, or a different
probe representation. No physical field, color, spinor or source coefficient
is removed.

## 1. Exact statement and normalization

Fix a physical cube of side `R` and a blocking depth `j>=2`. Set
`b=3^j` and `a=R/b`. The actual composed averaging map in stage-30
`exact_blocking.md`, section 5, is the product of its scale-three maps.
Let `F_b` be its physically normalized mean row on this cube:

\[
 F_b\lambda=R^{-3/2}b^{-1/2}Q_b\lambda.
 \tag{1}
\]

It has all twelve spinor-color outputs. At every fine site its coefficient
is the adjoint transport along the actual hierarchical path multiplied by

\[
 c=a^{5/2}R^{-4}=a^{-3/2}b^{-4}.
 \tag{2}
\]

Suppose a proposed positive majorant has time blocks
`R_{{loc},n}(U_n)`, where `U_n` denotes only the spatial links on slice `n`,
and satisfies the full-matrix inequality

\[
 F_b(U)^\dagger F_b(U)
        \le\operatorname{diag}_n R_{{\rm loc},n}(U_n)
 \tag{3}
\]

for **every** compact original gauge field. Its trace budget must obey

\[
 \boxed{\displaystyle
 \sum_n\sup_{U_n}\operatorname{Tr}R_{{\rm loc},n}(U_n)
       \ge\frac{16}{81a^2R}
       =\frac{16b^2}{81R^3}.}
 \tag{4}
\]

In particular it cannot remain bounded at fixed `R` as the blocking depth
increases. The theorem does not even require gauge covariance or Majorana
compatibility of the proposed majorant; imposing those additional physical
requirements cannot evade (4).

## 2. Temporal branch freedom of the actual path

Number the fine time slices of the cube by `0,...,b-1`. Choose a slice
`n=3k+r`, where `r` is 1 or 2. Its spatial sites are partitioned into
`M=(b/3)^3` fine child cubes, each containing 27 sites. Enumerate their
child cubes by `i=0,...,M-1` in a fixed order, and write `x_i` for
the spatial root of child cube `i`.

Set every spatial link on every slice to the identity. All temporal links
are also the identity except those from time `3k` to `3k+1` at the spatial
roots of these child cubes. At root `i`, choose an arbitrary fundamental
`SU(2)` link whose real adjoint rotation is `G_i`.

The hierarchical path to a site in child cube `i` reaches the fine child
root `(3k,x_i)` before traversing its last scale-three forest. Its coarser
temporal segments end no later than `3k` and do not traverse a marked link
starting at `3k`. Its spatial segments are identity links. The last forest
then uses the marked temporal link once, followed, for `r=2`, by an identity
temporal link. The remaining spatial fine path lies in slice `n` and is
also the identity. Therefore the entire row from slice `n` is exactly

\[
 F_{b,n}\lambda_n
   =c\sum_{i=0}^{M-1}\sum_{s\in\{0,1,2\}^3}
                         G_i\lambda(n,x_i+s).
 \tag{5}
\]

The transports act on all adjoint colors and trivially on all four spinors.
For the time-first convention of the scale-three forest, one marked link
per child root suffices. The construction remains inside the fundamental
cube and does not cross a thermal seam. It is an allowed compact Wilson
configuration regardless of the action cost of its plaquettes.

Because (3) holds on the full field space, applying it to a vector supported
on time slice `n` gives

\[
 F_{b,n}^\dagger F_{b,n}\le R_{{\rm loc},n}(\mathbf1).
 \tag{6}
\]

The matrix on the right is the **same matrix for every choice of the temporal
rotations `G_i`**, since all spatial links of slice `n` remain the identity.
This is the crucial locality hypothesis being tested.

## 3. Actual SU(2) phases and an orthonormal trace test

Let `z=exp(2 pi i/M)`. For each integer `ell=0,...,M-1`, take the marked
fundamental link in child cube `i` to be

\[
 U_i^{(\ell)}
    =\exp\!\left[-\frac{i}{2}
                \frac{2\pi\ell i}{M}\sigma_3\right].
 \tag{7}
\]

These are actual fundamental `SU(2)` matrices. In the existing real adjoint
color basis, define the two unit complex vectors
`e_+=(e_1-i e_2)/sqrt(2)` and `e_-=(e_1+i e_2)/sqrt(2)`. Their adjoint
transports in (7) satisfy

\[
 G_i^{(\ell)}e_+=z^{\ell i}e_+,
 \qquad G_i^{(\ell)}e_-=z^{-\ell i}e_-.
 \tag{8}
\]

Retain an orthonormal basis of **all four** original spinors. For each such
spinor `u_alpha` and each `ell`, construct the two full-field test vectors
supported at slice `n` by

\[
 \begin{aligned}
 v_{\ell,+,\alpha}(n,x_i+s)
    &=(27M)^{-1/2}z^{-\ell i}\,e_+\otimes u_\alpha,\\
 v_{\ell,-,\alpha}(n,x_i+s)
    &=(27M)^{-1/2}z^{\ell i}\,e_-\otimes u_\alpha.
 \end{aligned}
 \tag{9}
\]

There are `8M` such vectors. They are orthonormal, since the spinors and
the two color vectors are orthonormal and

\[
 \frac1M\sum_{i=0}^{M-1}z^{(\ell-\ell')i}
       =\begin{cases}1,&\ell=\ell',\\0,&\ell\ne\ell'.\end{cases}
 \tag{10}
\]

Each vector is tested against its own allowed gauge configuration (7),
while the right side of (6) stays fixed. Combining (5), (8), and (9) gives

\[
 \|F_{b,n}(U^{(\ell)})v_{\ell,\pm,\alpha}\|^2
       =c^2(27M)=c^2b^3.
 \tag{11}
\]

Thus every vector in this **one fixed orthonormal family** has quadratic
form at least `c^2 b^3` against `R_{{loc},n}(1)`. Positivity of that full
matrix, followed by completion of the family to an orthonormal basis, gives

\[
 \begin{aligned}
 \operatorname{Tr}R_{{\rm loc},n}(\mathbf1)
   &\ge 8M c^2b^3
    =\frac8{27}c^2b^6\\
   &=\frac8{27aR^2}.
 \end{aligned}
 \tag{12}
\]

No fermion is discarded by this trace test. The source matrix in (1) still
has all twelve output coordinates and every original fine column; the third
color and the remaining vectors contribute additional nonnegative diagonal
terms to the trace. The displayed test family includes both conjugate color
phases and all four spinors, so its pairing under the charge antiunitary is
also retained.

## 4. Summing the original time slices

There are exactly `2b/3` values of `n` in the cube with nonzero last ternary
digit. For each such `n`, the preceding argument can vary its own temporal
links while leaving its spatial slice unchanged. A universal majorant (3)
must satisfy (12) for each one of these slices. Therefore

\[
 \begin{aligned}
 \sum_n\sup_{U_n}\operatorname{Tr}R_{{\rm loc},n}(U_n)
  &\ge\frac{2b}{3}\frac8{27aR^2}\\
  &=\frac{16}{81a^2R}
   =\frac{16b^2}{81R^3},
 \end{aligned}
 \tag{13}
\]

which proves (4). Different temporal configurations can be used to establish
the separate inequalities: each proposed slice function evaluated at spatial
identity is fixed, so all the resulting lower bounds apply to those same
fixed matrices. The trace-budget condition is a sum of their suprema.

For fixed `R=1`, the lower bounds at depths `j=2,3,4,5` are respectively

\[
 16,\qquad144,\qquad1296,\qquad11664.
 \tag{14}
\]

The direct time-first forest has budget `12/R^3`; its common temporal output
transport prevents the independent branch phases in (5). That is precisely
why its proof does not transfer to the hierarchical average.

## 5. Exact Wilson action cost of the phase configurations

The obstruction concerns a pointwise supremum. The corresponding phase
configurations are not free under the actual gauge weight. This can be
quantified without making a probability claim.

For a fixed nonzero phase pattern `ell`, choose the fundamental center lift
of each marked link that minimizes its Wilson action. If `d_i` is the
principal integer representative of `ell i` modulo `M`, the fundamental
eigenvalues of that lift are `exp(+/- i pi d_i/M)`. Multiplying a fundamental
link by its center element does not change its adjoint action, so equations
(5)--(13) remain unchanged.

Every marked temporal link belongs to six temporal-spatial plaquettes. The
spatial roots are separated by three fine spacings, so no plaquette contains
two marked links. Every other plaquette is the identity. With the actual
convention in stage-30 `wilson/ward/current_and_ward.md`, equation (1), the
Wilson action is therefore exactly

\[
 \begin{aligned}
 S_W&=2\sum_p\bigl(2-\operatorname{tr}_{\mathbf2}U_p\bigr)\\
    &=24\sum_{i=0}^{M-1}
             \left[1-\cos\!\left(\frac{\pi d_i}{M}\right)\right].
 \end{aligned}
 \tag{15}
\]

The order of the nonzero Fourier phase is
`q=M/gcd(ell,M)`. Because `M` is a power of three, `q>=3` is odd. The
principal residues of order `q` each occur exactly `M/q` times. Summing the
finite geometric series gives

\[
 \frac1M\sum_i\cos\!\left(\frac{\pi d_i}{M}\right)
  =\frac1q\sum_{d=-(q-1)/2}^{(q-1)/2}
                   \cos\!\left(\frac{\pi d}{q}\right)
  =\frac{1}{q\sin(\pi/(2q))}.
 \tag{16}
\]

The function `sin(x)/x` decreases on `0<x<=pi/6`: its derivative has the
sign of `x cos(x)-sin(x)`, whose derivative is `-x sin(x)<0` and whose
value tends to zero at the origin. Thus, for every `q>=3`,

\[
 q\sin\!\left(\frac{\pi}{2q}\right)\ge\frac32,
 \qquad
 S_W=24M\left[1-\frac{1}{q\sin(\pi/(2q))}\right]\ge8M.
 \tag{17}
\]

Consequently the bare bosonic factor at every nonzero phase configuration
used above, even after its action-minimizing center lifts, satisfies

\[
 e^{-S_W/g^2}\le e^{-8M/g^2},
 \qquad M=(b/3)^3.
 \tag{18}
\]

The zero phase has identity gauge links and zero action. Equations (15)--(18)
do not estimate the measure of neighborhoods of the nonzero configurations,
the normalized partition function, the Pfaffian, or source-weighted
coefficients. They exhibit the exact distinction between the pointwise
majorant obstruction and the integrated C14 problem.

## 6. Consequence for the next C14 argument

The obstruction rules out the following proposed shortcut: dominate the
actual hierarchical Gram matrix pointwise by a time-local physical quadratic
probe and use a uniformly bounded trace budget in the existing transfer
inequality. Unitarity, coisometry and the normalization of the block do not
supply that budget.

The theorem places no lower bound on the probability of the phase backgrounds
under the full Wilson--Majorana law. They can have substantial action cost.
A bound using the actual gauge probability, a source-weighted suppression
of these temporal branches, a nonlocal probe representation with its own
normalization theorem, or a proved row comparison could still establish C14.
The negative-bare-mass absolute-probe problem is separate and remains exactly
as stated in `full_block_source_probe.md`, section 7.

`verify_hierarchical_majorant_obstruction.py` checks the actual nested paths
at the first nontrivial depth, the exact finite root-of-unity orthogonality,
the adjoint SU(2) phase action, and the scaling constants. The proof above,
not that finite replay, establishes the arbitrary-depth obstruction.
