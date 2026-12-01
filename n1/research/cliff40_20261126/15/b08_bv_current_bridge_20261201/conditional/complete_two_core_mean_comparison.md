# Complete core responses: vanishing conditional mean and positive second moment

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/conditional_witness`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Active PR #239 input: `890995fbbfb84c8b839ad648dcfa45799e28498f`.
The additional two-core source is PR #207 at
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.

**Exact conclusion.** In the established two-core conditional law,
an identity exterior makes each complete, separately averaged
core-to-face electric or magnetic response exactly zero. The
conditional second moment of the actual magnetic face response is
strictly positive. This is true after propagating that response
through the full exterior inverse as well. It excludes a uniform
conditional lower comparison between these squared means and their
positive second moments. It does not exclude an unconditional
current-relative estimate or determine an original signed numerator.

The conditional law and its original physical error are kept
separate. No conditional event replaces the physical integral.

## 1. The complete positive two-core law

Use precisely the cores, face matrices and inverses of
[the two-endpoint slab theorem][slabs]:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad m=1/2592,
\quad g_N^2=1/\log N,\quad \beta_N=4\log N,
\]

with `A=[-l,l]`, `B=[t-l,t+l]`, `l>=3`, and `2l+3<t`.
Every spatial site and all four leaves of each source clover are
inside its own core. The exterior `E` is the union of the two
remaining intervals. Both are retained.

The matrices `D_ij`, their full inverses `G_ij`, and the two complete
face couplings `Delta_A,Delta_B` are exactly those in the cited
theorem. Only the specified face couplings differ; their original
Wilson diagonal and all remaining links, spinor positions, colors
and temporal seam are unchanged. At this positive mass every such
Dirichlet matrix has Hermitian part at least `mI`, and its complete
oriented Pfaffian is strictly positive.

The theorem's positive replacement density is exactly

\[
W_E\,
\frac{(W_A\operatorname{Pf}_{A\cup E})
      (W_B\operatorname{Pf}_{B\cup E})}{\operatorname{Pf}_E}.
\tag{1}
\]

Here the Pfaffians have the original charge normalization. All
gauge plaquettes retain their original action coefficients. This
density has an explicit pointwise comparison with the original
full density in the cited theorem. That comparison and its
two-history error are not changed here.

At a fixed exterior the exact conditional law of the `A` variables
under (1) is therefore

\[
\frac{W_A\operatorname{Pf}_{A\cup E}\,dU_A}
 {\displaystyle\int W_A\operatorname{Pf}_{A\cup E}\,dU_A}.
\tag{2}
\]

All incident links, including both temporal faces, are integrated.
Its density is continuous and strictly positive on their complete
compact domain. The same statement holds for `B`. The factor
`Pf_E` cancels only because the exterior is fixed in (2); it remains
in the exterior marginal of (1).

For the magnetic current, consider its entire coefficient row at
time zero followed by the full inverse and both face couplings:

\[
\frac1{N^{3/2}}
\sum_{\substack{x_0=0\\j,\ 1\le i<k\le3}}
F_{ik}^{\,j}(x)\,
\gamma_i\gamma_k\,(G_{10}\Delta_A)_{xj,E}.
\tag{3}
\]

The right index in (3) contains every site of both exterior faces,
every color and every spinor position. The left index is the full
four-spinor output `a`; no spinor component is selected. The
factor `N^{-3/2}` is the original symmetric source smearing used in
the slab theorem. Entries away from the faces are zero because of
the actual face matrix, not because an additional source is removed.

On the opposite coherent ordering, the original charge transpose
turns `G_10 Delta_A` into `Delta_A G_10`, with the full original
charge and coherent spin matrices retained. They are fixed
invertible unitary matrices. Thus the zero and second-moment
statements below apply also to the actual right source factor in
equation (5) of [the slab theorem][slabs]. At the other core replace
`A,G_10,Delta_A` by `B,G_01,Delta_B`. The electric coefficient row
has its three complete temporal clovers and `gamma_0 gamma_i` in
place of the sum in (3).

## 2. The exact conditional mean at the identity exterior

Fix all original exterior gauge links to the identity. The
antiperiodic fermionic seam remains its original scalar sign.
Simultaneous conjugation of every core link by any `h in SU(2)`
preserves the fixed exterior, the Haar measure, the entire action
factor and the complete Pfaffian in (2).

The original current is gauge invariant. The free exterior color
index of the coefficient row (3) transforms by `Ad(h)^{-1}`.
Its conditional mean must therefore be invariant under this
adjoint action for each of its full spinor and face-site indices.
The adjoint representation has no invariant vector. This can be
checked without choosing a spinor frame: for

\[
h\in\{I_2,i\sigma_1,i\sigma_2,i\sigma_3\},
\qquad
\sum_h\operatorname{Ad}(h)=0_{3\times3}.
\tag{4}
\]

Applying these four exact invariances gives

\[
\boxed{
\frac{\displaystyle\int W_A\operatorname{Pf}_{A\cup E}
 \left[\frac1{N^{3/2}}
 \sum_{\substack{x_0=0\\j,\ i<k}}
 F_{ik}^{\,j}(x)\gamma_i\gamma_k
 (G_{10}\Delta_A)_{xj,E}\right]dU_A}
 {\displaystyle\int W_A\operatorname{Pf}_{A\cup E}\,dU_A}
=0.}
\tag{5}
\]

Equation (5) is an equality of the full four-spinor by face matrices.
The same argument gives zero for the complete electric response,
for each ordering and at either core. It is applied independently
in each history; no two physical histories are identified.

This proof can be made before rewriting the electric source as
canonical derivatives. The complete temporal clover has the same
covariance. Consequently all density derivatives and source contacts
in its exact transfer representation are covered; none is dropped.

## 3. A nonzero full magnetic face response in the same conditional domain

Vanishing of the mean is not vanishing of the response. To establish
this for the actual inverse, choose the following original core
links at the fixed identity exterior. On the three core sheets
`x_0=-1,0,1`, set

\[
U_{x,2}=\begin{cases}
(3I_2-4i\sigma_3)/5,&x_1=0\pmod3,\\
I_2,&x_1=1,2\pmod3.
\end{cases}
\qquad
U_{x,0}=U_{x,1}=U_{x,3}=I_2.
\tag{6}
\]

Set the other core links to the identity. This is a configuration
of the original variables. It does not restrict the domain in (2).
The period-three pattern is compatible with every original `3|N`.
All colors remain in the original Wilson matrix and Pfaffian.

At the marked sheet the entire four-leaf calculation gives

\[
F_{12}^{\,3}(x)=
\begin{cases}
0,&x_1=0\pmod3,\\
-4/5,&x_1=1\pmod3,\\
4/5,&x_1=2\pmod3,
\end{cases}
\tag{7}
\]

while its other color coefficients and its other five full clovers
are zero. The central three-sheet choice is why the complete
temporal clovers vanish at the marked sheet. For the spatial
`12` clover, the two forward leaves are the neighboring link
ratios, and each occurs twice; substituting the three values in
(6) proves (7). The original coefficient row is consequently
`F_12^3 gamma_1 gamma_2` in its nonzero color entries, with all
four spinor outputs present. The Clifford matrix is invertible.

Every link in (6) commutes with the color generator `T_3`. Hence
the entries of the full Wilson inverse acting from color-three
sources into color three are exactly those of the free Wilson
operator. The other two color blocks remain in its full Pfaffian
and in (2); this observation only verifies nonzero entries of the
full response (3).

The complete spatial Fourier representation of the period-three
coefficient (7) has nonzero entries at both
`p=(2pi/3,0,0)` and its opposite. In one period its first value is

\[
-\frac45e^{-2\pi i/3}+\frac45e^{-4\pi i/3}
=\frac{4i\sqrt3}{5}\ne0.
\tag{8}
\]

No momentum is removed from the model. A nonzero entry of the
complete Fourier representation suffices to test whether the full
matrix (3) is zero.

Here is an all-length proof that its two face responses cannot both
vanish. Suppose the full matrix (3) were zero. Take the entire
magnetic coefficient row followed by `G_10`, before its final face
factor. Its restriction to `A`, multiplied by the original outward
face matrix, would then be zero. The exterior part of its exact
row equation is its exterior restriction times `D_E`, plus that
vanishing face term, equal to zero. Since `D_E` is invertible, the
row vanishes on both exterior intervals. Extending this full row
by zero through the removed core `B` gives a finite-support time
row equation on the infinite line. At the momentum in (8), divide
its source by the nonzero scalar Fourier coefficient and the
invertible `gamma_1 gamma_2`. The result is a finite-support
full four-spinor Green row with source `I_4` at time zero.

The original antiperiodic sign causes no exception to this argument:
on the open interval `A union E`, its interior seam is removed by
the usual diagonal sign change on the lifted negative times. This
is an invertible change of representation of that exact Dirichlet
matrix; the original Pfaffian and circular model are unchanged.

Let `z` be the ordinary Laurent-polynomial variable for this
finite-support time identity. The full Wilson symbol would have a
Laurent-polynomial left inverse, but its determinant is

\[
\begin{aligned}
&\det\left[
 \left(m+\frac52\right)I_4+\frac{i\sqrt3}{2}\gamma_1
 -\frac12(I_4-\gamma_0)z
 -\frac12(I_4+\gamma_0)z^{-1}\right]\\
&\qquad=
\left[\left(m+\frac52\right)^2+\frac74
 -\left(m+\frac52\right)(z+z^{-1})\right]^2.
\end{aligned}
\tag{9}
\]

Its coefficients at both extreme powers `z^2` and `z^{-2}` are
nonzero. A unit in the Laurent-polynomial ring is a nonzero scalar
times one monomial; (9) is not a unit. Taking determinants of the
alleged left-inverse identity is therefore a contradiction. The
argument keeps the full four-spinor symbol throughout.

Thus the actual magnetic row (3) is nonzero at (6). It is continuous
in all original core links because `m>0` keeps every inverse regular.
The positive continuous density (2) assigns positive mass to an
open neighborhood where its squared norm is nonzero. Consequently

\[
\boxed{
\frac{\displaystyle\int W_A\operatorname{Pf}_{A\cup E}
 \left\|\frac1{N^{3/2}}
 \sum_{\substack{x_0=0\\j,\ i<k}}
 F_{ik}^{\,j}(x)\gamma_i\gamma_k
 (G_{10}\Delta_A)_{xj,E}\right\|_2^2dU_A}
 {\displaystyle\int W_A\operatorname{Pf}_{A\cup E}\,dU_A}
>0.}
\tag{10}
\]

The norm is the Hilbert–Schmidt norm of the complete coefficient
matrix, summing all four outputs and all face entries. Equation
(10) is a second moment of the actual response, not merely of a
local magnetic anticommutator. The reflected core has the identical
conclusion, with both its face outputs retained.

## 4. The full exterior inverse does not repair this comparison

The original exterior inverse `G_E` is fixed under the conditioning.
It acts on both exterior intervals. Its full Wilson matrix has
Hermitian part at least `mI` and norm at most `m+8`. Thus, for each
complete row (3), multiplication on the right by `G_E` gives

\[
\frac1{(m+8)^2}\|\text{the full row in (3)}\|_2^2
\le\|\text{the full row in (3)}\,G_E\|_2^2
\le\frac1{m^2}\|\text{the full row in (3)}\|_2^2.
\tag{11}
\]

This follows from the smallest singular value
`s_min(G_E)=1/||D_E||` and the accretive inverse bound. It is not a
new source definition. Integrating (11) in (2) and using (10) gives
a strictly positive propagated second moment. Multiplying (5) by
that same fixed inverse gives an exactly zero propagated mean.

Thus even the natural positive metric obtained from the complete
exterior inverse, with both arcs present, does not turn the positive
second moment into a lower bound on the squared mean. The actual
bilocal gluing in the slab theorem uses the correctly ordered
cross-end blocks and the two separately integrated responses. A
squared full-inverse norm does not equal that gluing. No such
equality is assumed here.

For each fixed admitted `N` all the conditional integrals above
are continuous in the exterior links. At the identity exterior
their mean-square numerator is zero and their second moment is
strictly positive. Hence their ratio is arbitrarily small on
exterior open neighborhoods. Those neighborhoods have positive
mass under the positive exterior marginal of (1), and also under
the original positive-mass vacuum marginal. There is therefore no
positive uniform constant, even at that fixed cutoff, giving the
reverse conditional second-moment comparison on almost every
exterior. The same statement follows for the propagated moments
in (11).

This is a conditional statement. It gives neither a small total
weight for those neighborhoods nor a bound on their contribution
to the original current. It does not rule out a lower comparison
after integration with the actual exterior law, or an estimate
which controls the separately averaged responses directly.

## 5. Consequence for the current-relative endpoint problem

The existing source-weighted curvature and canonical
anticommutator estimates control positive second moments. The
established slab reconstruction uses the conditional first moments
of the complete face responses. Equations (5), (10) and (11)
prove that a uniform conditional conversion between these two
quantities is unavailable, even with the exterior inverse retained.

The actual current denominator `N^3 Z_N c_2(N/3)` is unchanged.
No conclusion about an original numerator sign, determinant sign,
or the mass quotient follows from this conditional obstruction.
An endpoint proof can still use a direct, integrated estimate of
the full alignment residual or the correlated exterior response.
Both histories, all contact terms, the full Pfaffian and the
original physical acceptance remain intact. New score credit: zero.

## Exact finite check and source binding

The companion verifier checks the full adjoint covariance identity,
all complete clovers of the period-three witness at the original
`N=36` marked sheet, both nonzero Fourier coefficients, and the
full four-spinor Laurent determinant. It also solves the complete
four-spinor Green-row equation at `N=36`, with both nonzero source
momenta and both original exterior faces, and checks that its full
face norm is a strictly positive exact rational number. These
checks establish the
finite identities they execute; they do not evaluate a conditional
or full interacting Haar integral. Strict positivity in (10) is
proved analytically from the full-support density and nonzero
response, not from a sampled integral.

The two-core source at the PR #207 pin has Git blob
`63446f29454936385f010d68bbb2b9ef06da32a7`. The original complete
current and Ward source at the active PR #239 input has Git blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
The recent critical-spin susceptibility theorem is Git blob
`35460fd635ec44fb03464f13cbcf7843bc89d154` at the same PR #207 pin;
it bounds the minority source absolutely and explicitly leaves
the dominant-plane ratio open. The recent full-cap time-recovery
theorem is Git blob `7ffdad2b48e97a0aa36cd20a6b6c32ded3666acc`;
it supplies relative reconstruction with linear-in-period measured
lags, rather than an evaluated endpoint sign.

[slabs]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/two_endpoint_slabs.md
