# Independent review of the original good event and regular nearby fields

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_29`.
Issue 149, task `cliff40-15`, original theta-zero Wilson–Majorana route.
Scientific input: `6e6b8a885167a7d4005d531344b4b8f713c34380`, PR 166.

This is an independent internal AI analytic review. It is not external
human refereeing or formal proof-system verification. This reviewer
also supplied the exact cube characteristic polynomials and the
analytic-density observation during the shared calculation; that
contribution is disclosed. The separate signed-cut reviewer independently
constructed the same complete cubes and source response.

## 1. Frozen target and verdict

Reviewed [the complete two-field proof](../original_cut_mass_response.md),
SHA-256
`8ccbda402590133d9c6c2597d7f8f69e6a299edbd6c1ed6aadaf31acaa06fab2`.
The source-response audit has SHA-256
`4169497dcc5505eb419bbf17be8fee37565f5ce734b32d96a77642eaec9c1fcf`.

**Pass within its stated scope.** The two original fields are in the
interior of the actual coefficient-uniform good event whenever its
geometric hypotheses hold. At every fixed admitted period, the
conditional separated response signs persist at nearby fields with
nonzero conditional determinant. The scalar readouts are real on those
neighborhoods. No integrated numerator sign, physical admissible mass
or new completion credit follows.

## 2. The source event is an occupancy condition

I fetched and read the actual historical definition, not only the
latest theorem's global-gap consequence. The exact sources and local
byte checks are in [the event source registry](good_event_source_registry.json).
The historical source is
`ecf4bf18270a3bc73b8352c063baa08c694e0895`,
`n1/research/wilson_local_gauge_marginal/README.md`,
Git blob `8393ae439dccc08b75f87427447bc717fb9dd9af`.
Its exact text is [retained locally](inputs/response/historical_local_gauge_marginal.md).
The relative historical locator in the latest signed-current note
returned 404 at the scientific input; this direct immutable historical
locator resolves that citation without changing any hypothesis.

The original parameters and event are

\[
u=c_{26}g^2,\qquad R=\lceil u^{-1/2}\rceil,\qquad
c_{26}=\frac1{335542704525\,2^{254056}},\qquad 2R+2<N.
\]

Every translated box with `2R` vertices in each direction has its
prescribed tiling by `R^4` disjoint two-vertex-per-axis cubes. A cube
is rare when its full internal free-boundary covariant form has least
eigenvalue at most `14u`. The event `G` permits fewer than
`R^4/1016064` rare cubes in each translated box. Its definition is
independent of the coefficients of the complete polynomial source.
The implication `Re D_W(0)>u I` is a theorem about this event, not
an equivalent definition.

The proof tests a stronger sufficient statement: every original
internal cube is strictly nonrare. This establishes the required
condition simultaneously for every translated box and its tiling.

## 3. Independent calculation of both complete cubes

I constructed the original adjoint rotations directly as

\[
(\operatorname{Ad}U_i)^{ab}
=\frac12\operatorname{tr}(\sigma_aU_i\sigma_bU_i^\dagger).
\]

For `U_i=(3I+i sigma_i)/sqrt(10)` they are

\[
\begin{pmatrix}1&0&0\\0&4/5&3/5\\0&-3/5&4/5\end{pmatrix},\quad
\begin{pmatrix}4/5&0&-3/5\\0&1&0\\3/5&0&4/5\end{pmatrix},\quad
\begin{pmatrix}4/5&3/5&0\\-3/5&4/5&0\\0&0&1\end{pmatrix}.
\tag{1}
\]

For `U_i=(I+i sigma_i)/sqrt(2)` they are

\[
\begin{pmatrix}1&0&0\\0&0&1\\0&-1&0\end{pmatrix},\quad
\begin{pmatrix}0&0&-1\\0&1&0\\1&0&0\end{pmatrix},\quad
\begin{pmatrix}0&1&0\\-1&0&0\\0&0&1\end{pmatrix}.
\tag{2}
\]

On the eight spatial cube vertices with all three color entries,
the original form is one half the sum of squared covariant edge
differences. Its 24-dimensional matrix has diagonal `3I_3/2` at
each vertex and off-diagonal block `-Ad(U_i)/2` on each positive
edge, with the transpose in the reversed block. This defines every
matrix entry and gives `0<=K<=3I` for this local spatial form.

For the first field, the characteristic polynomial of ten times
that entire matrix is

\[
(z-21)^2(z-19)^3(z-18)(z-12)(z-11)^3(z-9)^2
(z^2-39z+272)^3(z^2-21z+2)^3.
\tag{3}
\]

For the second field, the characteristic polynomial of twice that
entire matrix is

\[
(z-5)^2(z-4)(z-3)^6(z-2)(z-1)^2
(z^2-7z+8)^3(z^2-5z+2)^3.
\tag{4}
\]

Here `z` is only the characteristic-polynomial variable. Every
multiplicity is kept; each degree is 24. A separate exact determinant
calculation gives respectively

\[
\begin{aligned}
\det(10K)
&=11339996406254156906496
=2^{18}3^9 7^2 11^3 17^3 19^3,\\
\det(2K)&=597196800=2^{15}3^6 5^2.
\end{aligned}
\tag{5}
\]

The full four-dimensional cube has two complete temporal copies and
the original temporal edge term. Its entire 48-dimensional matrix is

\[
\begin{pmatrix}K+I_{24}/2&-I_{24}/2\\
                -I_{24}/2&K+I_{24}/2\end{pmatrix}.
\tag{6}
\]

An invertible orthonormal change of the complete temporal basis gives
the two blocks `K` and `K+I_24`. Both blocks remain. A temporal seam
only conjugates (6) by the vertex-sign matrix with entries `I_24`
and `-I_24`. Thus all 48 original color-site eigenvalues, and all
four identical spinor copies, are accounted for.

Equations (3)–(6) give the exact least full-cube eigenvalues

\[
\frac{21-\sqrt{433}}{20},\qquad
\frac{5-\sqrt{17}}4.
\tag{7}
\]

They both exceed `1/128`. For the first comparison square
`sqrt(433)<667/32`, using `433*1024=443392<444889=667^2`.
For the second square `sqrt(17)<159/32`, using
`17*1024=17408<25281=159^2`. The weaker inequalities stated
in the main proof, respectively `1/200` and `1/5`, also hold.
Since `beta>=4` gives `g^2<=1`,

\[
14u\le14c_{26}<2^{-254056}<\frac1{128}.
\tag{8}
\]

No cube is rare. Constant links make all translated cubes identical;
the possible thermal seam has already been treated in (6).
Strictness also gives an open neighborhood in the full original
link space at every fixed finite period. There are finitely many
cubes; continuity preserves all their strict inequalities together.
This proves interior membership in the actual `G` whenever its
box geometry is defined.

As a distinct arithmetic check, positivity of the edge form,
its norm at most three and each positive integer determinant in
(5) give a least-eigenvalue bound exceeding `2^(-119)`. This
agrees with (7) and independently suffices for (8).

## 4. Generic-field reality and determinant density

The sign-persistence step requires reality at every nearby field,
not just at the two constant fields. In the original full Clifford
frame,

\[
(\gamma_5 C)\overline{\gamma_\mu}(\gamma_5 C)^{-1}
=\gamma_\mu,\qquad
(\gamma_5 C)^T C(\gamma_5 C)=C.
\tag{9}
\]

The adjoint link matrices, clover color coefficients and thermal
seam are real. Therefore the same conjugacy holds for the full
Wilson matrix, its inverse where defined, and every complete
curvature bivector. Using the original charge identity, the
four-spinor matrix

\[
\sum_{\vec x,j,k}\gamma(F^j(t,\vec x))
(D_W^{-1})^{jk}_{(t,\vec x),0}\gamma(F^k(0))^\dagger
\tag{10}
\]

also obeys (9). Since the original second readout is its trace
after left multiplication by `gamma_0`, conjugation of that
trace is a similarity transformation by `gamma_5 C`. The trace
is unchanged. Thus `c_2(t;m;U)` is real at every real mass and
nonsingular original field. Its mass derivative is real as well.
The same argument applies to the complete electric and supercurrent
rows. This is the inherited real structure in
[the pure-electric proof, section 3](inputs/response/admissible_pure_electric_currents.md),
and [the full-current proof, equation (8)](inputs/response/full_spacetime_current_coercivity.md);
it has also been checked here in all four original spinor positions.

At either exact magnetic field, `T_0=0`, so the conditional
determinant vanishes. The main proof states this explicitly. The
nearby regular fields are established in the entire connected
product of original SU(2) link groups, not only in the constant
magnetic family, where that determinant would remain zero.

At `m=0`, every unnormalized conditional coefficient is a complete
Berezin polynomial in real link coordinates. Hence

\[
\widehat\delta(0;U)
=\widehat c_1(0;U)\widehat\tau_2(0;U)
 -\widehat c_2(0;U)\widehat\tau_1(0;U)
\tag{11}
\]

is globally real analytic, including at fermion-kernel fields.
The inherited pure-electric witness, equations (14) and (23),
has positive full Pfaffian and nonzero (11) at the same period
and zero mass. It applies to every `3|N`, `N>=6`, including
the odd periods. Thus (11) is not identically zero on the
connected original link manifold. Its zero set has empty interior.

Near each field in the main proof, the full Pfaffian is nonzero
and positive; `c_2` is positive and its mass derivative has the
specified strict sign. These are continuous real functions there.
Intersect that open neighborhood with the open cube neighborhood
when `G` is being used. Equation (11) cannot vanish throughout
the intersection. Its nonzero locus is open, giving the claimed
nonempty open set of conditional regular fields. Such a set has
positive product Haar measure. No uniform lower measure, effective
perturbation radius for the response, or signed integrated dominance
is asserted or needed by this bounded statement.

## 5. Domain and verification

The conditional separated identities require `3|N`, `N>=36`,
the original cut `t=N/3`, and an ordinary mass neighborhood of zero.
The `G` assertion additionally retains `beta>=4` and `2R+2<N`.
The quoted signed-current quantitative tail imposes its further
stated hypotheses, all satisfied by `g_N^2=1/log N` and
`N>=c_26^(-2)`. None is asserted at `N=36` merely because
the exact finite-cut formulas hold there.

I ran

```sh
python3 -I -B acceptance/verify_original_good_event_cubes.py
```

from the packet's parent, with the path adjusted to this directory.
[Recorded output](original_good_event_cube_checks.json): three exact
scientific groups passed, covering both complete cube matrices and
the full real structure; nine source files matched their complete
Git blob, SHA-256 and byte counts. No floating-point comparison was
used. The independent script constructs every internal edge, checks
the complete temporal basis change and seam, factors both full
characteristic polynomials, and tests all their roots and multiplicities.
The real-analytic density argument is an analytic proof above, not
an inference from a numerical gauge sample.

This review verifies a pointwise obstruction to assuming a uniform
conditional sign at the original separated cut. The complete
gauge-integrated response and the original mass condition remain
separate. The final acceptance audit awards zero new completion
credit.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/acceptance_29`.
