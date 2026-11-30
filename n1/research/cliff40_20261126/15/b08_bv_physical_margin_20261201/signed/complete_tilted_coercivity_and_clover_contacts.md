# Full Wilson tilted energy and the complete clover contact

Human operator: Li Botao. Calculation: ChatGPT, GPT-6 Astra Pro,
`/root/history_exchange`; coordinating calculation and proposed massive
endpoint direction: `/root`; independent orientation check:
`/root/acceptance_audit`. These are internal AI contributions.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, Wilson–Majorana B08.3, PR239 continuation.
Exact input: `baf072ab38acceeb214ef348394e2009379d7f3e`.
Output scope: this `signed/` directory. The first missing estimate is
the complete marked spin residual in the actual current norm; no
physical signed margin or completion credit is asserted.

## 1. Both temporal orientations, with the temporal energy retained

Use exactly the original full adjoint Wilson operator and clover
normalization in [the source identity][source], equations (2), (4),
(8)–(10). Thus the Euclidean gamma matrices are Hermitian,
`T_mu` transports from `x+mu` to `x`, and

\[
D_W=m+4-\frac12\sum_{\mu=0}^3
 \bigl[(I-\gamma_\mu)T_\mu+(I+\gamma_\mu)T_\mu^\dagger\bigr].
\tag{1}
\]

First work on an open temporal slab, with its original diagonal
`m+4` unchanged. Only hops leaving that slab are absent from its
Dirichlet operator. All spatial shifts are unitary, the full temporal
shift is a contraction, and every shift commutes with every gamma
matrix. This is the Dirichlet operator used in the exact
[two-endpoint slab decomposition][slabs], not a change to the physical
periodic gauge law or antiperiodic fermionic law. That decomposition
retains its two exterior arcs and face couplings.

For the real exponential-weight parameter `k>0`, direct conjugation
multiplies every retained forward temporal hop by `e^{-k}` and every
retained backward hop by `e^k`. Taking the Hermitian part gives the
following two full-spinor operator identities:

\[
\boxed{\begin{aligned}
\operatorname{Re}\bigl(e^{kx_0}D_We^{-kx_0}\bigr)
={}&(1+m-e^k)I
 +\sum_{i=1}^3\left[I-\frac{T_i+T_i^\dagger}{2}\right]
 +\sinh k\,(I-\gamma_0)
 +e^{k\gamma_0}\left[I-\frac{T_0+T_0^\dagger}{2}\right],\\
\operatorname{Re}\bigl(e^{-kx_0}D_We^{kx_0}\bigr)
={}&(1+m-e^k)I
 +\sum_{i=1}^3\left[I-\frac{T_i+T_i^\dagger}{2}\right]
 +\sinh k\,(I+\gamma_0)
 +e^{-k\gamma_0}\left[I-\frac{T_0+T_0^\dagger}{2}\right].
\end{aligned}}
\tag{2}
\]

Here `Re` means `(D+D^dagger)/2`. For example the temporal term in the
first line before rearrangement is

\[
-\frac12(\cosh k\,I+\sinh k\,\gamma_0)
 (T_0+T_0^\dagger).
\tag{3}
\]

Its diagonal completion is exact because
`1+m-e^k+sinh k+cosh k=1+m`. The second line follows by changing
the sign of `k` in the conjugation while keeping its displayed
positive magnitude. No temporal Dirac or Wilson term has been
discarded.

For the energy inequalities only, `lambda` can be any numerical
adjoint spinor on this slab, with all four spin positions and all
three colors present. The same symbol retains its original
Grassmann meaning in the polynomial identities in section 3.
Spatial unitarity and the exact temporal face identity give

\[
\begin{aligned}
\left\langle\lambda,
 \left[I-\frac{T_i+T_i^\dagger}{2}\right]\lambda\right\rangle
 &=\frac12\|(T_i-I)\lambda\|^2,\\
I-\frac{T_0+T_0^\dagger}{2}
 &=\frac12(T_0-I)^\dagger(T_0-I)
   +\frac12(I-T_0^\dagger T_0).
\end{aligned}
\tag{4}
\]

The last term is the nonzero boundary-face energy. Since
`e^{±k gamma_0}` commutes with `T_0` and is strictly positive, both
terms in its weighted version remain nonnegative. In particular
the full quadratic-form identity is

\[
\begin{aligned}
\operatorname{Re}\langle\lambda,
 e^{\pm kx_0}D_We^{\mp kx_0}\lambda\rangle
={}&(1+m-e^k)\|\lambda\|^2
 +\frac12\sum_{i=1}^3\|(T_i-I)\lambda\|^2
 +\frac{\sinh k}{2}\|(I\mp\gamma_0)\lambda\|^2\\
&+\frac12\|(T_0-I)e^{\pm k\gamma_0/2}\lambda\|^2\\
&+\frac12\langle e^{\pm k\gamma_0/2}\lambda,
 (I-T_0^\dagger T_0)e^{\pm k\gamma_0/2}\lambda\rangle.
\end{aligned}
\tag{5}
\]

The signs in each line are linked. At `m>0` and
`k=log(1+m)`, the first term vanishes and all the other displayed
terms remain. At the admitted positive endpoint `m=1/2592`, the
coefficient of the full spin norm in (5) is exactly

\[
\frac{\sinh\log(2593/2592)}2
 =\frac{5185}{26884224}.
\tag{6}
\]

Thus a small full tilted Dirac energy does control the spin residual
and all spatial gradients. A small transfer-frequency excess has
not yet been identified with this Dirac energy in the actual marked
current state.

For `0<k<log(1+m)`, (5), Cauchy–Schwarz and completing the square
give, without any source restriction,

\[
\begin{aligned}
\frac{\sinh k}{2}\|(I\mp\gamma_0)\lambda\|^2
&\le\|\lambda\|\,
   \|e^{\pm kx_0}D_We^{\mp kx_0}\lambda\|
 -(1+m-e^k)\|\lambda\|^2\\
&\le\frac{\|e^{\pm kx_0}D_We^{\mp kx_0}\lambda\|^2}
              {4(1+m-e^k)},
\end{aligned}
\tag{7}
\]

\[
\boxed{
\left\|(I\mp\gamma_0)e^{\pm kx_0}D_W^{-1}e^{\mp kx_0}\right\|
 \le\frac1{\sqrt{2(1+m-e^k)\sinh k}}.}
\tag{8}
\]

Invertibility on this finite slab follows from the strictly positive
scalar term in (5). The same calculation also gives

\[
\sum_{i=1}^3
 \|(T_i-I)e^{\pm kx_0}D_W^{-1}e^{\mp kx_0}\lambda\|^2
 \le\frac{\|\lambda\|^2}{2(1+m-e^k)}.
\tag{9}
\]

These are absolute operator bounds. They carry no division by a
long physical current correlation and do not by themselves imply
an error small relative to that correlation.

## 2. The original temporal seam is not a Dirichlet face

On the original time circle, multiplication by `e^{±kx_0}` with
`x_0=0,...,N-1` is still well defined. The seam forward hop has
coefficient `e^{±k(N-1)}` rather than `e^{∓k}`; its adjoint has
coefficient `e^{∓k(N-1)}` rather than `e^{±k}`. Relative to the
uniform-hop tilted operator used in (2), the two exact additional
Wilson coefficients on those original seam hops are

\[
\begin{aligned}
&-\frac12 e^{\mp k}(e^{\pm kN}-1)(I-\gamma_0)
 &&\text{on every original forward seam hop},\\
&-\frac12 e^{\pm k}(e^{\mp kN}-1)(I+\gamma_0)
 &&\text{on every original backward seam hop}.
\end{aligned}
\tag{10}
\]

The original antiperiodic sign is part of each hop in (10).
The Hermitian part of the actual conjugated circular operator
equals (2) plus the Hermitian part of these two terms. No global
circular coercivity is claimed after dropping them. In an
application of [the slab formula][slabs], both exterior arcs,
all original face couplings and the original seam must therefore
remain in the exact reconstruction.

## 3. Exact full curvature-row commutator

The current row is the original

\[
\chi(x)=\sum_j\gamma(F^j(x))\lambda^j(x),
\qquad
\gamma(F^j)=\frac12\sum_{\rho,\sigma}
 \gamma^{\rho\sigma}F_{\rho\sigma}^j.
\tag{11}
\]

The color index `j` is summed; all four spinor outputs stay open.
Every `F` here is the complete four-leaf clover. Curvature transport
has periodic gauge continuation; spinor transport has its original
antiperiodic continuation. Adjoint orthogonality gives

\[
\chi(x+\mu)=\sum_j\gamma((T_\mu F)^j(x))
                         (T_\mu\lambda)^j(x),
\tag{12}
\]

with the fermionic sign on an actual seam crossing. The analogous
backward equality uses `T_mu^dagger` in both places.

On the open slab, the complete difference between applying the
ordinary spinor Wilson row to the composite output and applying
the original adjoint Wilson row inside the composite is

\[
\begin{aligned}
&(m+4)\chi(x)
 -\frac12\sum_{\mu=0}^3\bigl[
 e^{\mp k\delta_{\mu0}}(I-\gamma_\mu)\chi(x+\mu)
 +e^{\pm k\delta_{\mu0}}(I+\gamma_\mu)\chi(x-\mu)\bigr]\\
&\hspace{6mm}
 -\sum_j\gamma(F^j(x))
       (e^{\pm kx_0}D_We^{\mp kx_0}\lambda)^j(x)\\
={}&-\frac12\sum_{\mu,j}\bigl[
 e^{\mp k\delta_{\mu0}}(I-\gamma_\mu)
  \gamma((T_\mu F-F)^j)(T_\mu\lambda)^j\\
&\hspace{32mm}
 +e^{\pm k\delta_{\mu0}}(I+\gamma_\mu)
  \gamma((T_\mu^\dagger F-F)^j)(T_\mu^\dagger\lambda)^j\bigr]\\
&+\frac12\sum_{\mu,j}[\gamma_\mu,\gamma(F^j)]
 \bigl[e^{\mp k\delta_{\mu0}}(T_\mu\lambda)^j
       -e^{\pm k\delta_{\mu0}}(T_\mu^\dagger\lambda)^j\bigr].
\end{aligned}
\tag{13}
\]

All fields on the right are based at `x`. Terms with a neighbor
outside the Dirichlet slab are absent on both sides. For the actual
circular operator the same equality holds with the exact conjugated
hop coefficients, including (10), on both sides.

Equation (13) follows by the two exact matrix identities

\[
\begin{aligned}
(I-\gamma_\mu)\gamma((T_\mu F)^j)
 -\gamma(F^j)(I-\gamma_\mu)
&=(I-\gamma_\mu)\gamma((T_\mu F-F)^j)
  -[\gamma_\mu,\gamma(F^j)],\\
(I+\gamma_\mu)\gamma((T_\mu^\dagger F)^j)
 -\gamma(F^j)(I+\gamma_\mu)
&=(I+\gamma_\mu)\gamma((T_\mu^\dagger F-F)^j)
  +[\gamma_\mu,\gamma(F^j)].
\end{aligned}
\tag{14}
\]

In particular the second contact is not a scalar curvature
derivative. The exact Clifford identity is

\[
[\gamma_\mu,\gamma(F^j)]
 =2\sum_\nu\gamma_\nu F_{\mu\nu}^j.
\tag{15}
\]

Both (14) terms are necessary even before any gauge integration.
The operator on the composite output in (13) is an algebraic
product-rule calculation, not a new singlet-fermion action or
a replacement of the physical source functional.

The two full electric–magnetic identities fix the needed temporal
orientation without selecting spinor components:

\[
\begin{aligned}
\chi^E-\chi^B+\gamma_0\chi
={}&\sum_j\left[
 \sum_{i=1}^3\gamma_0\gamma_iF_{0i}^j
 -\sum_{1\le i<\ell\le3}\gamma_i\gamma_\ell F_{i\ell}^j\right]
 (I-\gamma_0)\lambda^j,\\
\chi^E-\chi^B-\gamma_0\chi
={}&\sum_j\left[
 \sum_{i=1}^3\gamma_0\gamma_iF_{0i}^j
 -\sum_{1\le i<\ell\le3}\gamma_i\gamma_\ell F_{i\ell}^j\right]
 (I+\gamma_0)\lambda^j.
\end{aligned}
\tag{16}
\]

Electric blades anticommute with `gamma_0`; magnetic blades commute
with it. In the original folded `r>s` transfer orientation in
[the original response theorem][response], equations (20), (24),
the candidate small residual is the **second** line of (16).
It matches the **second** line of (2), with penalty `I+gamma_0`.
The reversed thermal orientation has the opposite sign. Both
identities and both original arcs remain; no gamma eigenspinor
condition is imposed on a generic common-momentum transition.

## 4. What remains in the physical marked norm

Equations (2)–(16) hold at arbitrary compact links and therefore
can be inserted into the original finite source integral. Such an
insertion preserves its full oriented Pfaffian and its polynomial
continuation at singular charts. It does not compute the signed
integral. The electric source must still be its complete marked
operator, given by [the response theorem][response], equation (6):

\[
T_{\chi^E}=(2\kappa)^{-12N^3}M_gK
\left[\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
 \{D_i^j,vF_\kappa[\lambda^j(x)]\}\right]KM_g.
\tag{17}
\]

This includes both half-clovers, the derivative of the complete
Majorana density, cubic contacts and both coherent orderings.
The full magnetic mark and every Wilson/source contact also remain.
Passing from (13) to that physical transfer row requires those
operations; replacing (17) by a multiplication by a classical
curvature is not justified.

For example, a direct full-current energy comparison would have to
control both norms

\[
\frac{\displaystyle\sum_a
 \left\|T^{(t-2)/2}
 \left(T_{\chi^E_a}-T_{\chi^B_a}
       \mp\sum_b(\gamma_0)_{ab}T_{\chi_b}\right)
 T^{(N-t-2)/2}\right\|_2^2}
 {N^3Z_Nc_2(t)}.
\tag{18}
\]

Here the signs have to be matched to their actual temporal
orientations before contraction; one cannot declare both norms
small or interchange the orientations. The signed numerator has
two independent histories, and its ordinary and `gamma_0`
contractions remain different. Neither (8) nor the frequency
limit supplies any bound on (18). Equation (18) specifies an
unproved comparison, not an additional acceptance requirement.
An alternative direct calculation of the original signed source
integral could avoid it.

The existing [physical current-cut estimate][currentcut] controls
spatial magnetic clover multiplication in the positive full-current
state with exactly this `N^3 Z_N c_2(t)` denominator. It does not
control every temporal electric-clover contact in (13) or (17).
Moreover a single transported-clover difference in (13) has the
same curvature degree as the original current. Its small absolute
curvature moment does not provide an additional small factor
relative to that current. The Clifford term in (15) has the same
issue. These are the concrete remaining contacts in a proposed
transfer from a small frequency excess to (18).

Consequently the massive endpoint has the exact coercive spin
identity (5) and the explicit square-root absolute inverse bound (8),
but a complete source-weighted bound sufficient for either actual
signed numerator remains unproved on
`beta_N=4 log N`, `t=N/3`, `|m|<=1/2592`. The original two-history
criterion and all determinant/admissibility requirements are
unchanged.

The companion [complete Ward-contact calculation](complete_ward_clover_cancellation_test.md)
tests whether those linear contacts cancel against the full `B_0`
before estimation. It gives an exact compact-link obstruction to
a fieldwise quadratic-clover factorization, even on an admitted
family whose original gauge-action cost tends to zero. It retains
the full point-split cubic term and proves no integrated sign.

## 5. Exact finite check

Run from the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/signed/verify_complete_tilted_coercivity.py
```

The check constructs actual noncommuting rational SU(2) links on
an auxiliary `2^4` lattice. Its full Wilson matrix is `192 by 192`;
the composite row has all `64` output positions and all `192`
input positions. Every one of the six complete four-leaf clovers
is nonzero somewhere. Exact rational complex arithmetic checks:

1. Both tilt identities at `e^k=1+m/2` and `e^k=1+m`, including the
   nonzero temporal face term.
2. Both original circular seam corrections at both weights, with
   the original antiperiodic sign.
3. Both identities (16), as entire four-spinor matrices.
4. The complete commutator (13) for both tilts, both on the slab
   and on the original circular operator. Dropping either the
   transported-curvature contact or the Clifford contact fails;
   the full commutator has nonzero entries in every spinor output.

The completing-square coefficient in (7) is also checked exactly.
The program returns four exact groups and explicit false values
for a physical Haar evaluation, an actual-current relative spin
bound and a physical signed margin. This auxiliary finite lattice
verifies algebra, not the admitted large-`N` interacting integral.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_bv_exact_center_20261129/haar/inputs/current_and_ward.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
[slabs]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/two_endpoint_slabs.md
[currentcut]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_current_floor.md
