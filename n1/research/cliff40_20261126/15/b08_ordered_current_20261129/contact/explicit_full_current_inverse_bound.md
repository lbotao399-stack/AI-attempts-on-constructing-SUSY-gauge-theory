# An explicit full-current inverse bound from the original conditional Haar law

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`. Task `cliff40-15`,
Issue 149, PR 166. Scientific input:
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

The complete original clover contact has the explicit lower bound

\[
\boxed{
\left\langle\sum_{j,\mu<\nu}
 (F^j_{\mu\nu}(0))^2\right\rangle_m
\ge \frac{3}{\exp(1)\pi\,2^{31}49^4\beta}>0,
\quad 0\le m\le\frac1{2592},\quad\beta\ge4.}
\tag{1}
\]

Consequently the full spacetime current theorem in [1] gives

\[
\boxed{
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C
 \right]_{x,y}^{-1}\right\|
\le \frac{(m+8)\exp(1)\pi\,2^{31}49^4\beta}{3}.}
\tag{2}
\]

The matrix in (2) acts on every original spacetime spinor. It retains
all four output spinors, all colors, all clover leaves, every Haar
link and the original antiperiodic temporal sign. Its inverse is the
inverse of the integrated complete current kernel. It is not an
inverse background Dirac matrix or the original two-readout Ward
determinant. The norm is the full matrix operator norm for the
unrescaled original lattice source. The proof holds at each original
`3|N`, `N>=36` without any restriction on a gauge configuration.

## 1. The original conditional law and its finite polynomial degree

For nonnegative bare mass, the original oriented Pfaffian is
nonnegative at every link field and its integrated normalization is
strictly positive. For positive mass this follows from the original
real Pfaffian congruence and `Re D_W(m)>=mI`; at zero, the original
antiperiodic free field and continuity give a positive Haar-open
neighborhood. These are the complete, independently checked facts in
[1, section 2] and [3, section 1]. Thus the bosonic marginal used
below is the actual positive original probability, including zero
mass. It is not obtained by changing the sign of a negative density.

Fix all links except one. Its entries in the adjoint Wilson matrix
are quadratic in the four fundamental quaternion coordinates. A
Pfaffian monomial uses at most twelve entries that depend on that
link: each such entry joins the two endpoints and consumes one
distinct Grassmann coordinate at each endpoint, and each original
endpoint has twelve site-color-spinor coordinates. It follows that
the degree in this link is at most

\[
12\cdot2=24.
\tag{3}
\]

All original coordinates have been counted. A temporal seam changes
only a coefficient sign and not this count. At each exterior field,
the conditional Pfaffian is a nonnegative polynomial of degree at
most 24. If it vanishes identically in the remaining link, that
exterior field has zero marginal weight; the following unnormalized
conditional inequalities still integrate correctly there.

The full conditional angular-density theorem [2, section 1] applies
to any absolute polynomial of the specified degree and the original
Wilson weight. Its bound for the adjoint image of any fixed unit
Pauli direction, relative to uniform probability on the unit
two-sphere, is exactly

\[
\exp(1)\pi\,2^{23}49^4(4+12/g)^2
=\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2,
\qquad \beta=\frac4{g^2}.
\tag{4}
\]

The theorem is uniform in every coefficient of the conditional
polynomial, all the fixed exterior links and the choice of direction.
Fixed left and right multiplication of the varied link preserves
the conclusion. It also holds for its inverse, either by Haar
invariance and the transformed polynomial or by the same conditional
argument. No lower value of the polynomial at a gauge-weight maximum
is required.

For clarity, the ingredients of the inherited bound are all retained:
six original staples give the unscaled Wilson linear coefficient
norm at most 24; the favorable stereographic half rectangle has side
parameter `(4+12/g)^(-1)`; its action increase is at most `g^2`;
the tensor Legendre reproducing kernel costs `49^4` at degree 48;
clearing the degree-24 stereographic denominator costs `2^24`;
and the exact normalized two-sphere Jacobian and fiber integral
give the coefficient `exp(1) pi 2^23`. This is an exact reproduction
of a finite polynomial, not a truncation of the physical link space.
The original proof's entire Haar fiber is integrated. The bound is
used here only on the nonnegative-mass vacuum marginal, where the
absolute polynomial is exactly the physical Pfaffian.

Since `beta>=4`, the elementary constant comparison is

\[
4+6\sqrt\beta\le8\sqrt\beta,
\qquad
\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2
\le\exp(1)\pi\,2^{29}49^4\beta.
\tag{5}
\]

## 2. A conditional sublevel bound for each complete clover plane

Fix any one of the six original planes `mu<nu` at site zero. The
opposite bond `U_nu(hat mu)` appears precisely once in the
`(+mu,+nu,-mu,-nu)` clover leaf and in none of that plane's other
three leaves. This statement uses the original period `N>=36`, so
none of those bonds is identified with a different leaf by wrapping.
The other three leaves are fixed when that bond is varied.

Use the original quaternion vector of a leaf from [3, equation (12)].
The full three-color clover vector is one half the sum of the four
leaf vectors. The varied leaf is a fixed left and right product of
the varied bond. Choose the Pauli direction parallel to the sum of
the other three leaf vectors; if that sum vanishes, choose any fixed
unit direction. This direction depends only on the fixed exterior
links, so it is an allowed direction in (4).

The exact SU(2) adjoint identity says that the squared displacement
of this direction equals four times the squared perpendicular part
of the leaf quaternion vector. The fixed sum has zero perpendicular
part. Therefore a clover squared norm at most `s` forces an adjoint
displacement of at most `4 sqrt(s)`. Here `s` is only the nonnegative
integration variable in the sublevel formula below. No color or
spinor source is replaced by this direction.

Uniform sphere probability of a cap with chord radius `4 sqrt(s)`
is `4s` for `0<=s<=1/4`. Equation (4) consequently gives, for the
actual conditional law,

\[
\begin{aligned}
&\Pr_m\!\left(
 \sum_j(F^j_{\mu\nu}(0))^2\le s
 \ \middle|\ \text{every other original link}\right)\\
&\qquad\le
4\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2\,s,
\qquad 0\le s\le\frac14.
\end{aligned}
\tag{6}
\]

The axis choice introduces no dependence on the varied link.
Every color appears in the norm in (6). The full clover includes
all four leaves, including any cancellation among them; it is this
very cancellation event that is bounded by the angular cap.

The density bound in (4) exceeds one. Integrating the complement
probability in (6), up to the point where its lower bound reaches
zero, therefore stays inside `0<=s<=1/4`. This gives the complete
conditional calculation

\[
\begin{aligned}
&\mathbb E_m\!\left[
 \sum_j(F^j_{\mu\nu}(0))^2
 \ \middle|\ \text{every other original link}\right]\\
&\quad\ge
\int_0^{[4\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2]^{-1}}
\left[1-4\exp(1)\pi\,2^{23}49^4
 (4+6\sqrt\beta)^2s\right]\,\mathrm ds\\
&\quad=
\frac1{8\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2}
\ge \frac1{\exp(1)\pi\,2^{32}49^4\beta}.
\end{aligned}
\tag{7}
\]

This lower bound is uniform in the entire exterior configuration.
Integrating the conditional law proves the same lower bound for
the expectation of that whole plane in the actual gauge integral.

Apply this argument separately to each of the six planes, using its
own opposite bond. Sum their actual expectations. Neither independence
of different bonds nor symmetry between temporal and spatial planes
is needed. The exact sum is

\[
\begin{aligned}
\left\langle\sum_{j,\mu<\nu}
 (F^j_{\mu\nu}(0))^2\right\rangle_m
&=\sum_{\mu<\nu}
 \left\langle\sum_j(F^j_{\mu\nu}(0))^2\right\rangle_m\\
&\ge\frac6{\exp(1)\pi\,2^{32}49^4\beta}
=\frac3{\exp(1)\pi\,2^{31}49^4\beta}.
\end{aligned}
\tag{8}
\]

This proves (1) for the full original contact. No plaquette or
source plane has been omitted from the conclusion.

## 3. Complete current conditioning and the prescribed coupling

The frozen, independently reviewed full-kernel theorem [1, equations
(16), (18)] proves that the Hermitian part of the complete matrix
`[<chi(x)chi(y)^T>_m C]_(x,y)` is at least the full contact divided
by `m+8`, including the exact zero-mass polynomial-minor limit.
Substituting (8), for every original full spacetime spinor `xi`, gives

\[
\begin{aligned}
\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)
\ge
\frac3{(m+8)\exp(1)\pi\,2^{31}49^4\beta}
 \sum_x\|\xi(x)\|^2.
\end{aligned}
\tag{9}
\]

For a unit vector, the absolute value of its quadratic form is
bounded above by the norm of the matrix applied to that vector.
Thus (9) bounds the smallest singular value by its displayed
positive coefficient. The matrix is finite dimensional and square,
so it is invertible and (2) follows. This uses all original source
degrees in defining the two-source coefficient and its normalization;
the positivity proof divides by no singular background Pfaffian.

On the full original nonnegative half-cap, an explicit uniform version
of (2) and the zero-mass specialization are

\[
\begin{aligned}
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C
 \right]_{x,y}^{-1}\right\|
&\le\frac{20737\exp(1)\pi\,2^{31}49^4\beta}{7776},\\
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_0 C
 \right]_{x,y}^{-1}\right\|
&\le\frac{\exp(1)\pi\,2^{34}49^4\beta}{3}.
\end{aligned}
\tag{10}
\]

Here `8+1/2592=20737/2592` and `3 times 2592=7776`.
For the prescribed `g_N^2=1/log N`, the exact substitution
`beta=4 log N` gives

\[
\boxed{
\left\langle\sum_{j,\mu<\nu}
 (F^j_{\mu\nu}(0))^2\right\rangle_m
\ge\frac3{\exp(1)\pi\,2^{33}49^4\log N},}
\tag{11}
\]

\[
\boxed{
\left\|
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_0 C
 \right]_{x,y}^{-1}\right\|
\le\frac{\exp(1)\pi\,2^{36}49^4\log N}{3}.}
\tag{12}
\]

The thermal Fourier transform is unitary on the complete spinor test
space. It preserves (9)--(12) for the whole transformed matrix and
each original Fourier block, with every temporal antiperiodic mode
retained. This is a statement about the complete lattice kernel,
including its contact part, in the original source normalization.

## 4. Physical boundary of the new result

The lower bound (9) is an identity-matrix lower bound on the full
spacetime quadratic form. Its kernel is supported on the diagonal.
It does not give a positive lower bound for an individual entry at
the separated physical time `t=N/3`. The original separated current
normalization contains the marked transfer on both sides of an
intervening thermal power; it is not the inverse or the diagonal
contact of this full spacetime matrix.

Accordingly (12) does not cancel the ratio

\[
\frac{\|T\|_{\mathrm{kin}}^2
 \operatorname{Tr}_{\mathrm{phys}}T^{N-2}}
 {Z_Nc_2(N/3)}
\tag{13}
\]

in the complete ordered electric-remainder bound. It also does not
prove either physical numerator endpoint sign, regularity of the
original mixed determinant at a critical point, an admissible bare
mass, or the original N-scaled residual condition. Negative bare
masses, a general theta angle and a continuum inverse kernel are
outside this theorem's claim. The complete physical tuning criteria
remain unchanged.

The new content is the coefficient-independent conditional clover
sublevel calculation (6)--(8) and its quantitative full-current
inverse consequences (9)--(12). The conditional angular-density
theorem, Pfaffian orientation and full-current inverse theorem keep
their original authorship and proof scope.

## Sources and verification

1. `../physical/full_spacetime_current_coercivity.md`, frozen SHA-256
   `b2ab690a652a3dad3be7d500bfbfa93a4f0a8cf581323e857d42f82456d19516`:
   complete source sign, original Clifford contact, two-sided inverse
   bounds, whole-kernel conditioning and zero-mass polynomial minors.
2. `n1/research/wilson_bare_coupling_window/README.md`, at immutable
   commit `7a44ebc9390f7c99a4be9e8adf090a20d219eef2`, Git blob
   `0b2c221f2abd5a6dc5f7b3740922d7f1220f0f41`: section 1 only,
   full conditional angular-density theorem. The later low-energy
   conclusions of that file are not premises of this proof. A byte
   copy and source receipt are included alongside this note because
   the historical path is not in the current input tree.
3. `n1/research/stage35_20261124/currents/positive_mass_contact.md`,
   Git blob `80ff6b6517f5e697022eba4751a2b6769a8e8566` at the current
   input: original positive Pfaffian orientation, all four clover
   leaves, source normalization and full Clifford contact.

The independent checks test every one of the six leaf incidences,
the complete quaternion adjoint identity and the exact integrated
constants. They supplement the analytic conditional measure proof;
they do not execute the interacting `N=36` integral. No new physical
mass or completion credit is asserted by this note.
