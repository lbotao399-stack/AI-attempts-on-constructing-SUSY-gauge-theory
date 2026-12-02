# A November heavy-Wilson supplier and the remaining signed-measure bridge

Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root/criterion_frontier`.
Research state: 2 December 2026. Main input:
`496b64b7c802cf87e13431a8b22630ea45a352a2`; November transfer input:
`02c37e9791afc48ba65406e0b9d1f851ed57da3e` (PR #268).

## Result and assessment

For the original complete Wilson--Majorana operator at `m=-1/2`,
fundamental plaquette chords at most `1/240` imply a singular gap greater
than `1/4`, uniformly in the cutoff, volume, spin seam, and gauge topology.
Its inverse obeys the explicit bound

\[
 \|D_W(-1/2;U)^{-1}(x,y)\|\le
 8\left(\frac{32}{33}\right)^{\operatorname{dist}(x,y)}.
\]

This transfers an actual November chiral Wilson-kernel theorem to the
unchanged adjoint operator and its heavy negative mass. It neither
restricts the physical integration domain nor supplies the probability,
orientation, or current-relative estimates needed to use this good event
in the full signed measure. No canonical acceptance is closed and no
score change is justified by this supplier alone.

## Immutable November input

Repository `yang-mills-group/OpenAI-chiral-20261115`, commit
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`:

| File | Declaration and lines | Git blob |
|---|---|---|
| `YM/CF/Operator/Gap.lean` | `WilsonFrame.gap`, 199--220; full expansion 35--220 | `db71bd3e8cf38dc64154e75552717e434acbc64d` |
| `YM/CF/Lattice/Frame.lean` | `shiftNear`, 92--118; `band`, 120--125 | `e422816d1e2a14c432510e05d4921517252b0fbc` |

The donor's kernel has mass `-1`, unit Wilson parameter, four full
Clifford matrices, and arbitrary unitary color representation. Its
`T` operators include the spin seam. The proof requires only their
unitarity, commutation with the spin matrices, and the stated plaquette
commutator bound. The donor does not identify this negative Wilson
kernel with its massless chiral propagator.

[Gap source](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean)
and [lattice source](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Frame.lean).

## 1. Match the original full operator

Use the existing covariant shifts `T_mu`, including the original temporal
antiperiodic sign. In the donor's notation,

\[
 \begin{split}
 W_\mu&=I-\frac12(T_\mu+T_\mu^\dagger),\\
 K_\mu&=\frac12(T_\mu-T_\mu^\dagger),\\
 D_W(m)&=mI+\sum_{\mu=0}^3(W_\mu+\gamma_\mu K_\mu),\\
 H(-1)&=\gamma_5D_W(-1).
 \end{split}
\]

Here `W_mu` and `K_mu` are respectively the donor's `lap` and `diff`;
this is an expanded expression for the existing Wilson operator, with
no change of its mass or physical-field normalization.

The exact unitarity identities give

\[
 W_\mu=\frac12(I-T_\mu)^\dagger(I-T_\mu)\ge0,
 \qquad
 W_\mu^2-K_\mu^2=2W_\mu.
\]

For distinct directions the plaquette commutator hypothesis is
`||[T_mu,T_nu]|| <= epsilon`. Commuting the two elementary shifts
produces exactly the represented plaquette, with no seam error: the
spin signs form a flat scalar connection. The same bound holds after
replacing either shift by its adjoint and after taking its `lap` or
`diff` combination.

For the pair of directions `mu,nu`, the donor expands

\[
\begin{split}
 &(W_\mu+\gamma_\mu K_\mu)^\dagger
             (W_\nu+\gamma_\nu K_\nu)
 +(W_\nu+\gamma_\nu K_\nu)^\dagger
             (W_\mu+\gamma_\mu K_\mu)\\
 &=W_\mu W_\nu+W_\nu W_\mu
   +\gamma_\nu[W_\mu,K_\nu]
   +\gamma_\mu[W_\nu,K_\mu]
   -\gamma_\mu\gamma_\nu[K_\mu,K_\nu].
\end{split}
\]

The difference of the first two terms from
`(I-T_mu)^dagger W_nu (I-T_mu)` has norm at most `2 epsilon`.
The three displayed commutators each have norm at most `epsilon`.
The comparison term is positive. Consequently each unordered pair is
bounded below by `-5 epsilon I`. Expanding the full square, the four
diagonal terms cancel the linear terms exactly:

\[
\begin{split}
 D_W(-1)^\dagger D_W(-1)
 &= I+\sum_{\mu<\nu}\big[
   (W_\mu+\gamma_\mu K_\mu)^\dagger(W_\nu+\gamma_\nu K_\nu)
   +(W_\nu+\gamma_\nu K_\nu)^\dagger(W_\mu+\gamma_\mu K_\mu)
   \big]\\
 &\ge (1-30\epsilon)I.
\end{split}
\]

There are six unordered direction pairs. Every one of the original
twelve spin/color coordinates at each site occurs in this estimate.

## 2. Fundamental SU(2) threshold and the heavy mass

For a fundamental plaquette with eigenvalues `exp(i theta)` and
`exp(-i theta)`, the adjoint eigenvalues are `1, exp(2i theta),
exp(-2i theta)`. Therefore

\[
 \|I-\operatorname{Ad}U_p\|
 =2|\sin\theta|
 =4|\sin(\theta/2)\cos(\theta/2)|
 \le2\|I-U_p\|.
\]

Assume every original fundamental plaquette satisfies
`||I-U_p|| <= 1/240`. The preceding gap theorem applies with
`epsilon=1/120`:

\[
 D_W(-1)^\dagger D_W(-1)\ge\frac34I.
\]

For every full lattice vector `v`,

\[
\begin{split}
 \|D_W(-1/2)v\|
 &=\|(D_W(-1)+\tfrac12I)v\|\\
 &\ge\|D_W(-1)v\|-\tfrac12\|v\|\\
 &\ge\left(\frac{\sqrt3}{2}-\frac12\right)\|v\|
 >\frac14\|v\|.
\end{split}
\]

The final strict inequality follows from `3/4 > 9/16`.
Thus `||D_W(-1/2)^(-1)|| < 4`. This is a bound for the actual
full inverse on this event, not for a projected or truncated matrix.

One uniform interval version is also immediate. If the fundamental
threshold is `1/480`, then `epsilon=1/240` and

\[
 \|D_W(m)v\|
 \ge\left(\sqrt{\frac78}-\frac34\right)\|v\|
 >\frac18\|v\|,
 \qquad -\frac34\le m\le-\frac14.
\]

Here `7/8 > (7/8)^2=49/64`. This interval includes the mass range of
PR #292's complete-current energy bounds; it is a stricter good event,
not a new restriction on the defining integration.

## 3. Explicit locality at the heavy mass

Let `dist` be the original periodic nearest-neighbor graph distance.
Conjugate the operator by multiplication by
`exp(alpha dist(x,y))`. For each direction, the forward and backward
Wilson projectors are orthogonal and commute with the color shifts.
The weighted error of their sum has norm at most `exp(alpha)-1`.
Consequently the four-direction error obeys

\[
 \|e^{\alpha\operatorname{dist}(\cdot,y)}D_W
        e^{-\alpha\operatorname{dist}(\cdot,y)}-D_W\|
 \le4(e^\alpha-1).
\]

Choose `alpha=log(33/32)`. The right-hand side is `1/8`.
The Neumann inverse bound, using the gap `1/4`, is

\[
 \left\|
  e^{\alpha\operatorname{dist}(\cdot,y)}D_W^{-1}
  e^{-\alpha\operatorname{dist}(\cdot,y)}
 \right\|
 \le \frac{4}{1-4/8}=8.
\]

Taking the block from `y` to `x` proves the stated kernel bound.
The interval version gives
`||D_W(m)^(-1)(x,y)|| <= 16 (64/65)^dist(x,y)` with its threshold
`1/480`. Periodic seams cause no change, since the distance has
nearest-neighbor Lipschitz constant one and every seam sign has modulus
one.

## 4. The precise normalization interface

On the good event, a complete `2k`-row coefficient satisfies the full
Pfaffian-minor estimate

\[
 |P_{m,F}(U)|
 \le 4^k |p_m(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2.
\]

Here `F` is the matrix of the existing complete source rows `F_j`.
If these rows are linearly dependent, their alternating source product
and its coefficient vanish. Otherwise perform row QR: the
row-orthonormal factor has operator norm one, as does its transpose;
the triangular factor has determinant modulus
`det(F F^dagger)^(1/2)`. Pfaffian congruence extracts that triangular
determinant. In the original charge-conjugation convention `C` is
unitary, so `||D_W^(-1) C^(-1)||=||D_W^(-1)||<4`.
The row-orthonormal compression of this skew covariance therefore has
norm at most four. Its `2k`-dimensional determinant has modulus at most
`4^(2k)` by Hadamard's determinant inequality, and its Pfaffian has
modulus at most `4^k`. Applying Gram--Hadamard to the source rows gives
the complete calculation

\[
\begin{split}
 |P_{m,F}(U)|
 &=|p_m(U)|\left|\operatorname{Pf}\!\left(
 F D_W^{-1}C^{-1}F^T\right)\right|\\
 &\le |p_m(U)|\det(FF^\dagger)^{1/2}
             \|D_W^{-1}C^{-1}\|^k\\
 &\le4^k|p_m(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2.
\end{split}
\]

Any overall Gaussian source-ordering sign has modulus one. There is
no Wick-pairing factorial in this bound, and no spin, color, or
coincident-source term has been discarded. Odd fermion coefficients
vanish by Grassmann parity; degree zero is the original vacuum
coefficient. Thus every source grade is covered.

This use of an inverse is only on the proved nonsingular good event.
The original undivided coefficient, including saturation, remains on
its complement.

For clarity, the following additional hypotheses would turn this into
an all-field theorem. They have **not** been proved here:

1. The original Pfaffian orientation is positive on every component of
   the fundamental-admissible event.
2. The absolute-Pfaffian probability of its complement is at most
   `q_0 < 1/2`.
3. For each required undivided source coefficient, its absolute
   source-weighted probability of the same complement is at most
   `q_(2k) < 1`, with the required cutoff/degree uniformities.

The useful algebra is then exact. If
`A_(2k)=integral e^(-beta E)|P_(m,F)|`, the third hypothesis and the
good-event estimate give

\[
 (1-q_{2k})A_{2k}
 \le4^k Z_{\rm abs}\sup_U\prod_j\|F_j(U)\|_2,
\]

while the first two give

\[
 Z_m\ge (1-2q_0)Z_{\rm abs}.
\]

Thus an arbitrary bounded spacetime gauge spectator would obey

\[
 \left|\left\langle O\prod_j(F_j\lambda)\right\rangle_m\right|
 \le\frac{4^k\|O\|_\infty}
 {(1-q_{2k})(1-2q_0)}
 \sup_U\prod_j\|F_j(U)\|_2.
\]

This absorption avoids dividing a bad-event saturated coefficient by
its possibly zero vacuum Pfaffian. It also shows why a vacuum-only tail
cannot replace the source-weighted tail.

## 5. An actual conditional-staple obstruction

The existing finite-degree heatbath tails concentrate a link around its
total staple optimum. They do not give an individual-plaquette tail
uniformly in the other original links.

Fix one original link in direction `0` and set every other original
link initially to `I`. For each of directions `1,2,3`, change the
parallel link at the positive neighboring site to `-I`; leave the
parallel link at the negative neighboring site and all transverse
links equal to `I`. The six staples of the selected link are then
three copies of `I` and three copies of `-I`.

For each transverse direction `i=1,2,3`, the incident original
plaquettes are based at the selected link's tail and at its translate
by `-e_i`. Their canonical oriented paths are both
`(+0,+i,-0,-i)`. Reversing and cyclically rotating the second path
puts the selected link first and gives `(+0,-i,-0,+i)`; the Wilson
trace is unchanged by this reversal. All six paths contain the
selected link exactly once. Every link tail used here has coordinates
in `{-1,0,1}` relative to the selected link's tail. Distinct such tails
differ by at most two in each coordinate and therefore cannot acquire
an accidental periodic identification for any `N>=3`. In particular,
the six parallel neighbors are distinct from one another and from the
selected link.

Writing `q=tr(U)/2` for the selected link, its six Wilson terms are
exactly

\[
 3(1-q)+3(1+q)=6.
\]

They do not depend on `U`. All other action terms are fixed under this
one-link conditioning. The full absolute-Pfaffian conditional density
is consequently proportional to `|p_m(U)| dU`, independently of
`beta`. At both `U=I` and `U=-I`, all adjoint links are the identity,
and the full thermal free Pfaffian at `m=-1/2` is nonzero. Indeed, a
zero of its Fourier singular square would require every sine to
vanish; its Wilson scalar would then lie in
`{-1/2,3/2,7/2,11/2,15/2}`, none of which is zero. The original
antiperiodic seam changes the allowed momenta but not this argument.
The Pfaffian stays nonzero in open neighborhoods of both central
values. Each specified incident plaquette equals `-I` at one of
these two values. For any chord threshold less than two, its bad
event consequently has strictly positive conditional probability
independent of `beta` at every fixed finite volume.

More strongly, in the selected-forward orientation the six
plaquettes include both `U` and `-U`.
Their squared fundamental chords are `2(1-q)` and `2(1+q)`, so their
maximum is at least `2`. For every threshold less than `sqrt(2)`,
the event that at least one incident plaquette violates the threshold
has conditional probability one. This is an allowed original compact
boundary configuration. It invalidates only the proposed **uniform
conditional** tail inference, not a possible unconditional weak-coupling
tail proved by a different argument.

## 6. Orientation and source-sign boundaries

The gap proves that the real original Pfaffian cannot change sign
within a connected component of the good event. It does not compare
the orientation of different components. No orientation theorem for
all fundamental-admissible components is proved here. The inverse
gap and locality proof use no such assertion.

Even a polynomially small bad-event probability would not alone fix
the original long-arc Ward sign. Its signed Wronskian may be
exponentially small in the separation; the required error comparison
must retain that same current scale. The gap/locality theorem above
provides an absolute bound, not this relative inequality.

## 7. Other November lemmas checked

The same pinned chiral repository has
`YM/CF/Buffered/Admission.lean`, blob
`558727286e47f7380c2d85fb83c3aa2f8548627a`:
`floor_loss` at lines 33--41 bounds an **unnormalized** difference of
two truncated gauge integrals under `PathData.Bounds` and its actual
action budgets. It is not a bound on the original adjoint
absolute-Pfaffian probability.

`YM/CF/Buffered/Edition.lean`, blob
`dee9de337b2118e3a388b57719925745510ef509`, obtains `Passbook`
normalization for its `Volume.History`, `Pic.Span`, `Roe.Port`,
`Tower`, `Crop`, and associated budget hypotheses. None of those
physical histories is identified there with our original signed
one-Majorana Wilson history.

The massive-QCD repository at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` has
`proof/YM/Massive/Pressure/Minor.lean`, blob
`0c5691b743cb87baa3faa1312b5d186f8028d19b`:
`Pressure.wilson`, lines 41--48, gives a bare volume-dependent
partition lower bound for that Dirac regulator. It supplies neither
the signed/absolute Majorana comparison nor a current-relative
negative endpoint estimate. Its `Target/Calibration.lean`, blob
`8302b0a7d1e41c3c48877bc86c54815501490b69`, defines matching of the
actual transported insertion at lines 167--172; it does not identify
a scalar mass shift with the original supersymmetry Ward mass.

## Verification scope

I read the complete donor gap proof and the lattice commutator proof,
matched every hypothesis to the original full adjoint operator, and
checked the exact mass/threshold/conjugation constants above. The
companion exact verifier checks the rational constants, all six
original oriented staple paths, and the period-independent
no-collision bound. It also verifies the complete donor files against
their immutable Git blob and SHA-256 pins. The accompanying receipt
records its actual scope. No Lean build, numerical gauge integral,
or completed scientific milestone is claimed.
