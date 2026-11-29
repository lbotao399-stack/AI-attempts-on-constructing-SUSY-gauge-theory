# Full original current-kernel coercivity at nonnegative bare mass

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/physical_mass`. Date: 28 November 2026, America/Los_Angeles.
Task `cliff40-15`, Issue149, B08.3. Immutable input commit
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

**Scope:** a new inequality for the complete original spacetime current
kernel. It proves neither original endpoint numerator sign nor an
admissible tuned mass. No score increment is requested.

Every original Haar link, Majorana field, clover plane and leaf, spinor
output, thermal sign, and source normalization is retained. The theorem
uses the original untwisted Wilson law and its spatial reflection; no
general-theta conclusion is asserted. The complete source is
`chi=sum_j gamma(F^j) lambda^j`, exactly as in the input condition.
The letter `W` below is the original Wilson term in
`current_and_ward.md`, equation (9). It is not a transfer operator.
For any matrix, its Hermitian part means one half the sum of the matrix
and its adjoint.

## 1. The full Wilson inverse has a stronger lower bound

The original shifts, including the antiperiodic temporal seam, are
unitary and commute with the constant Clifford matrices. Hence each
complete directional hopping term is unitary:

\[
\begin{aligned}
&\left[\frac{(I-\gamma_\mu)T_\mu
                    +(I+\gamma_\mu)T_\mu^\dagger}{2}\right]^\dagger
 \left[\frac{(I-\gamma_\mu)T_\mu
                    +(I+\gamma_\mu)T_\mu^\dagger}{2}\right]\\
&\qquad=\frac{(I-\gamma_\mu)^2+(I+\gamma_\mu)^2}{4}=I.
\end{aligned}
\tag{1}
\]

Both Clifford factors in (1) are kept on the full spinor space.
Summing all four directions therefore gives

\[
\left\|(m+4)I-D_W(m)\right\|\le4,
\qquad
mI\le\frac{D_W(m)+D_W(m)^\dagger}{2}\le(m+8)I.
\tag{2}
\]

The lower Hermitian-part bound also follows directly from the original
formula

\[
\frac{D_W(m)+D_W(m)^\dagger}{2}
=mI+W
=mI+\frac12\sum_{\mu=0}^{3}(T_\mu-I)^\dagger(T_\mu-I).
\tag{3}
\]

For every `m>0`, the full matrix is invertible. The following exact
positive decomposition uses (2), with no normality assumption:

\[
\begin{aligned}
&(m+8)\frac{D_W+D_W^\dagger}{2}-D_W^\dagger D_W\\
&\quad=m\left[(m+8)I-\frac{D_W+D_W^\dagger}{2}\right]
   +16I-\bigl[(m+4)I-D_W\bigr]^\dagger
               \bigl[(m+4)I-D_W\bigr]\ \ge0.
\end{aligned}
\tag{4}
\]

Congruence by `D_W^{-1}` gives

\[
\frac{D_W^{-1}+D_W^{-\dagger}}2\ge\frac1{m+8}I.
\tag{5}
\]

The upper bound follows from a second exact positive decomposition:

\[
\begin{aligned}
D_W^\dagger D_W-m\frac{D_W+D_W^\dagger}{2}
&=mW+(D_W-mI)^\dagger(D_W-mI)\ge0,\\
\frac{D_W^{-1}+D_W^{-\dagger}}2&\le\frac1m I.
\end{aligned}
\tag{6}
\]

Thus the actual Wilson inverse obeys the two-sided bound

\[
\boxed{\frac1{m+8}I
\ \le\ \frac{D_W(m)^{-1}+D_W(m)^{-\dagger}}2
\ \le\ \frac1m I\qquad(m>0).}
\tag{7}
\]

The lower coefficient remains positive at zero bare mass. It is
stronger than the bound obtained by combining only `Re D_W>=mI`
and `||D_W||<=m+8`.

There is also an exact inverse operator-ball bound. Before any matrix
inverse is canceled, its square identity is

\[
\begin{aligned}
&\frac{16}{m^2(m+8)^2}I
-\left[D_W^{-1}-\frac{m+4}{m(m+8)}I\right]^\dagger
 \left[D_W^{-1}-\frac{m+4}{m(m+8)}I\right]\\
&\quad=\frac1{m(m+8)}D_W^{-\dagger}
 \left[16I-\bigl((m+4)I-D_W\bigr)^\dagger
                  \bigl((m+4)I-D_W\bigr)\right]D_W^{-1}\ge0.
\end{aligned}
\tag{7a}
\]

Consequently

\[
\left\|D_W^{-1}-\frac{m+4}{m(m+8)}I\right\|
\le\frac4{m(m+8)}.
\tag{7b}
\]

These identities hold for the complete nonnormal Wilson matrix.

## 2. The background sign is established independently

The input positive-mass contact theorem proves the original real
congruence

\[
\overline{CD_W(m)}
=(\gamma_5C)^T(CD_W(m))(\gamma_5C),
\qquad \det(\gamma_5C)=1
\tag{8}
\]

on every original site-color copy. The Pfaffian is therefore real.
For fixed original links it has leading term

\[
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
=m^{6N^4}+\text{terms of lower degree in }m.
\tag{9}
\]

Equation (3) excludes a zero at every `m>0`. Reality, continuity and
the positive leading coefficient fix its sign on the whole positive
axis:

\[
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}>0
\quad(m>0),\qquad
\frac{\operatorname{Pf}(CD_W(0))}{\operatorname{Pf}(C)}\ge0.
\tag{10}
\]

This argument uses the full finite Majorana matrix. Integrated transfer
positivity alone is not substituted for (8)--(10). The gauge Boltzmann
factor and product Haar measure are positive. Hence, at `m>0`, all
pointwise matrix inequalities may be averaged with the complete original
normalized bosonic marginal.

At zero mass, identity links have an invertible Dirac matrix because a
kernel vector in (3) would have to be parallel under every shift, in
conflict with the original antiperiodic temporal sign. Positivity on an
open neighborhood and positive Haar measure give `Z_0>0`, independently
of any inverse at the other gauge configurations.

## 3. Complete current source, including its actual Clifford contact

The original clover coefficients are real. Their full Clifford matrix
satisfies

\[
\gamma(F^j)^\dagger=-\gamma(F^j),
\qquad
\gamma(F^j)^T C=-C\gamma(F^j).
\tag{11}
\]

The complete Berezin contraction, current first and probe second, is
therefore

\[
\begin{aligned}
\left\langle\chi(x)\chi(y)^T\right\rangle_m C
&=-\left\langle\sum_{j,k}
  \gamma(F^j(x))(D_W(m)^{-1})^{jk}_{xy}
                  \gamma(F^k(y))\right\rangle_m\\
&=\left\langle\sum_{j,k}
  \gamma(F^j(x))(D_W(m)^{-1})^{jk}_{xy}
                  \gamma(F^k(y))^\dagger\right\rangle_m.
\end{aligned}
\tag{12}
\]

On the right of (12), the expectation is the complete gauge integral
with the full oriented Pfaffian. The color labels only display the
existing contraction; the four output spinor positions remain matrix
indices throughout.

The original parameter `xi` is an arbitrary commuting full spinor field,
periodic in space and antiperiodic in time, as in the source Ward
identity. Applying (7) to the complete site-color-spinor vector whose
original color row at `x` is `gamma(F^j(x))^dagger xi(x)` proves

\[
\begin{aligned}
\frac1{m+8}\sum_x\xi(x)^\dagger
  \left\langle\sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger
                      \right\rangle_m\xi(x)
&\le\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)\\
&\le\frac1m\sum_x\xi(x)^\dagger
  \left\langle\sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger
                      \right\rangle_m\xi(x).
\end{aligned}
\tag{13}
\]

No source insertion has been replaced by a conditional expectation at
a chosen link field. The entire diagonal current contact is still
present in (13).

The exact full Clifford product from the input contact theorem is

\[
\begin{aligned}
\sum_j\gamma(F^j)\gamma(F^j)^\dagger
&=\sum_{j,\mu<\nu}(F^j_{\mu\nu})^2 I_4\\
&\quad-\frac14\epsilon_{\mu\nu\rho\sigma}
          \sum_j F^j_{\mu\nu}F^j_{\rho\sigma}\gamma_5.
\end{aligned}
\tag{14}
\]

Its pseudoscalar term is retained until the full integration. Reflection
of one spatial axis preserves the original Wilson measure and thermal
spin structure and reverses that pseudoscalar. Its actual expectation
is consequently zero. Exact translations make the remaining scalar
independent of the site. Thus

\[
\left\langle\sum_j\gamma(F^j(x))\gamma(F^j(x))^\dagger
                              \right\rangle_m
=\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                              \right\rangle_m I_4.
\tag{15}
\]

Combining (13) and (15) gives the full spacetime theorem:

\[
\boxed{\begin{aligned}
\frac{\left\langle\sum_{j,\mu<\nu}
                     (F^j_{\mu\nu}(0))^2\right\rangle_m}{m+8}
 \sum_x\|\xi(x)\|^2
&\le\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)\\
&\le
\frac{\left\langle\sum_{j,\mu<\nu}
                     (F^j_{\mu\nu}(0))^2\right\rangle_m}{m}
 \sum_x\|\xi(x)\|^2,\qquad m>0.
\end{aligned}}
\tag{16}
\]

The notation with a bracket indexed by `x,y` in the next formula means
the complete matrix acting on every original spacetime spinor test.
The stronger disk estimate (7b) also survives the full current source
and gauge integration:

\[
\begin{aligned}
\Bigg\|
\left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C\right]_{x,y}
-\frac{m+4}{m(m+8)}
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                                  \right\rangle_m I
\Bigg\|
\le\frac4{m(m+8)}
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                                  \right\rangle_m .
\end{aligned}
\tag{16a}
\]

To prove (16a), subtract the center in (7b) inside the full expression
(12). Pair that expression against any two complete external spinors.
The matrix norm in (7b) bounds it by `4/[m(m+8)]` times the product
of their complete curvature-row norms at that link configuration.
The Cauchy--Schwarz inequality for the actual positive gauge measure
bounds the average of this product by the square root of the product
of their two averaged squared row norms. Each averaged squared norm
is exactly (15). Taking the supremum over the two unit external
spinors proves (16a). No commutation of the density with a source row
is assumed.

The input compact clover bound gives

\[
0<\left\langle\sum_{j,\mu<\nu}
                     (F^j_{\mu\nu}(0))^2\right\rangle_m\le24
\qquad(0\le m\le1/2592).
\tag{17}
\]

For strictness, the original pure-electric link field in the pinned
input has nonzero clover and strictly positive full Pfaffian throughout
the original cap, including zero. These properties hold in a Haar-open
neighborhood. Equation (10) prevents cancellation elsewhere on the
nonnegative half-interval. This proves the strict lower inequality in
(17) at every finite original regulator. It does not assign a uniform
lower rate to that scalar as `N` grows.

## 4. Zero bare mass uses full polynomial minors

At each fixed lattice, the unnormalized two-source coefficient in the
left side of (12) is a finite polynomial in `m` and the original link
entries. It is defined before any inverse is introduced. Its coefficients
are continuous and bounded on the compact link space. The same is true
of the vacuum and curvature-weighted vacuum polynomials.

Since `Z_0>0`, their normalized full gauge integrals are continuous at
`m=0`. Taking `m` down to zero in the lower half of (16) is therefore
an ordinary limit of original polynomial integrals, and yields

\[
\boxed{\begin{aligned}
\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
 \left\langle\chi(x)\chi(y)^T\right\rangle_0 C\xi(y)
\ge\frac18
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                       \right\rangle_0
 \sum_x\|\xi(x)\|^2>0
\end{aligned}}
\tag{18}
\]

for every nonzero original full spinor test. No inverse is taken at a
singular background. No singular stratum or Pfaffian minor is removed.
The upper half of (16) has no finite `m=0` limit and is not asserted
there.

The full spacetime current kernel followed by the original charge
matrix is consequently invertible for `0<=m<=1/2592`; its smallest
singular value is at least the scalar on the left of (16), with the
coefficient `1/8` at zero. The complete unitary thermal Fourier
transform preserves these operator inequalities. Every original
Fourier block is therefore strictly accretive, including all original
antiperiodic temporal modes.

Inverting the operator ball (16a) gives an exact conditioning statement
for the whole current kernel:

\[
\boxed{
\left\|
 \left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                                  \right\rangle_m
 \left[\left\langle\chi(x)\chi(y)^T\right\rangle_m C
                                                  \right]_{x,y}^{-1}
 -(m+4)I
\right\|\le4,\qquad 0\le m\le\frac1{2592}.}
\tag{18a}
\]

For positive mass, expand the square of (16a), then multiply on the
left and right by the full inverse kernel's adjoint and inverse.
The scalar identity

\[
\left[\frac{m+4}{m(m+8)}\right]^2
-\left[\frac4{m(m+8)}\right]^2
=\frac1{m(m+8)}
\tag{18b}
\]

gives the square of (18a) exactly. All matrices remain in their
original order. The already established lower bound (18) makes
the full kernel invertible at zero, so its finite-dimensional inverse
is continuous there. The same polynomial-minor limit then extends
(18a) to zero mass. In particular,

\[
\boxed{
\left\|\left[\left\langle\chi(x)\chi(y)^T\right\rangle_0 C
                                        \right]_{x,y}^{-1}\right\|
\le
\frac8{\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2
                                                \right\rangle_0}.}
\tag{18c}
\]

The inverse in (18a)--(18c) is the complete current kernel's inverse;
it is neither the original two-readout determinant nor an inverse
of a singular background Dirac matrix.

## 5. Exact boundary between this theorem and B08

The positive lower term in (16) is supported at `x=y`: it is the
scalar (17) times the identity on the full spacetime test space.
At the separated original time `t=N/3`, that lower term has zero
off-diagonal kernel. A positive Hermitian form for the remainder does
not supply a sign for its individual off-diagonal entries.

The original reflection-positive transfer representation gives
`c_2(t)=sum_j b_j cosh((N/2-t)E_j)` with its existing coefficients
`b_j>=0`, every transition energy retained, and both thermal images.
Its exact monotonicity and logarithmic convexity give

\[
\partial_0^c c_2(t)\le0\quad(4\le t<N/2),
\qquad
c_2(t)^2\le c_2(t-1)c_2(t+1).
\tag{19}
\]

The directions in (19) do not give a lower bound at `N/3` from a
contact bound. Such a bridge still requires control of the actual
source-weighted transition energies or their transfer comparison.
Equation (18) therefore does not remove the factor

\[
\frac{\|T\|^2 Z_{N-2}}{Z_Nc_2(N/3)}
\tag{20}
\]

from a proposed current-relative estimate. The original two coherent
orders, the electric source's density between its score and Haar
derivative, and the full contact and connection terms remain necessary
for that comparison.

Neither original mixed electric readout is the quadratic form in
(16). In particular, the theorem establishes no sign of
`s_2 tau_1-s_1 tau_2`, no sign or nonzero lower bound for
`c_1 tau_2-c_2 tau_1` at its zero, and no controlled-residual mass.
The negative-mass half of the original cap is not covered by (10).
The complete trajectory `beta=4 log N` is included in the theorem's
finite-regulator parameter range, but its requested physical tuning
conclusion remains open.

## Immutable inputs

The registry records exact Git blobs and content hashes. The source
definitions and reflection identities are imported unchanged.

1. `n1/research/stage30_20261124/wilson/ward/current_and_ward.md`,
   blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`: original Wilson
   matrix, field normalization and complete source Ward identity.
2. `n1/research/stage35_20261124/currents/positive_mass_contact.md`,
   blob `80ff6b6517f5e697022eba4751a2b6769a8e8566`: original real
   Pfaffian congruence, positive orientation, complete Clifford contact,
   spatial reflection, and the compact scalar upper bound.
3. `n1/research/cliff40_20261126/15/b08_running_mass_20261128/thermal_mass_sign/admissible_pure_electric_currents.md`,
   blob `e6eb33d435a5c88001c589b893f9b4449527cc37`: original compact
   field with nonzero clover and positive full Pfaffian throughout the
   cap; used only as a strictness witness for (17).
4. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md`,
   blob `fea56c07aefea11f69174a4652f3d9c40f340e37`:
   unchanged original full-current thermal representation, including
   all source weights and thermal images; used only for (19).
5. `n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/sources/original_condition.md`,
   blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`: unchanged physical
   readouts, mass cap, separation and target.
