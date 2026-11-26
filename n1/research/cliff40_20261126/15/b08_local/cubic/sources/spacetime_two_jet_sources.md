# Full spacetime source kernels with two real mass derivatives

26 November 2026, UTC. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.  
Issue149 / `cliff40-15`, original Wilson B08, PR166. Inspected main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`. Published scientific input:
`49e9dd7a2ae46c0b26485fc66c6e12b85be8a299`.

## 1. Exact new supplier and its scope

Keep the complete identity-reference Wilson operator, its original
antiperiodic temporal boundary condition, periodic spatial boundary
conditions, all four spinor coordinates and all three colors. The
fine period is `N`, with `3|N`, `N>=6`, and the real mass satisfies
`|m|<=1/2592`. In this note `|x-y|_infinity` is the maximum of the
four shortest coordinate distances on the original periodic torus.
This distance bounds norms; the actual covariance keeps its temporal
antiperiodic signs.

The complete fine inverse obeys

\[
\boxed{\begin{aligned}
\|D_W(1,m)^{-1}(x,y)\|
&\le\frac{2^9 3^6}{(1+|x-y|_\infty)^3}
 e^{-|\log(1+m)|\,|x-y|_\infty/2},\\
\|\partial_mD_W(1,m)^{-1}(x,y)\|
&\le\frac{2^{29}3^{12}}{(1+|x-y|_\infty)^2}
 e^{-|\log(1+m)|\,|x-y|_\infty/2},\\
\|\partial_m^2D_W(1,m)^{-1}(x,y)\|
&\le\frac{2^{49}3^{18}}{1+|x-y|_\infty}
 e^{-|\log(1+m)|\,|x-y|_\infty/2}.
\end{aligned}}                                                     \tag{1}
\]

The norms in (1) are on complete twelve-coordinate endpoint blocks.
These are position-dependent bounds, not only row Gram bounds.
They hold at every real mass in the cap, without a smallness condition
on `N|m|`. All intermediate points in the differentiated convolutions
remain.

For the retained inverse and original charge matrix, on the retained
torus of period `N/3`, the exact original forest average gives

\[
\boxed{\begin{aligned}
\|D_{\rm ref}^{-1}C_c^{-1}(x,y)\|
&\le\frac{1/3+2^9 3^9}{(1+|x-y|_\infty)^3}
 e^{-|\log(1+m)|\,|x-y|_\infty/2},\\
\|\partial_m(D_{\rm ref}^{-1}C_c^{-1})(x,y)\|
&\le\frac{2^{29}3^{15}}{(1+|x-y|_\infty)^2}
 e^{-|\log(1+m)|\,|x-y|_\infty/2},\\
\|\partial_m^2(D_{\rm ref}^{-1}C_c^{-1})(x,y)\|
&\le\frac{2^{49}3^{21}}{1+|x-y|_\infty}
 e^{-|\log(1+m)|\,|x-y|_\infty/2}.
\end{aligned}}                                                     \tag{2}
\]

The second new statement concerns the original point-split cubic term
of `B_0`, evaluated at identity links, and integrated against the
complete fine identity-reference Gaussian. Its exact coefficient is
`1/beta=g^2/4`. At `t=N/3`, `N>=12`, all original spatial sink sites
and all source spinor entries satisfy, for `j=0,1,2`,

\[
\boxed{\begin{aligned}
&N^{6-j}\sum_{\boldsymbol x}
\left\|\partial_m^j
 \left\langle B_{\rm cubic}(1;t,\boldsymbol x)
               B_{\rm cubic}(1;0)^T\right\rangle_{\rm Gaussian,m}
\right\|_{\rm coefficients}\\
&\qquad\le
\frac{1344^2\,2^{45+18j}3^{18+7j}}{\beta^2}
 e^{-(N-6)|\log(1+m)|/2}.
\end{aligned}}                                                     \tag{3}
\]

Here the coefficient norm sums every entry of the original four-by-four
source matrix. It bounds either original charge trace as well, since
each entry of its unitary contraction matrix has modulus at most one.
The expectation in (3) integrates every fine Majorana generator.
It is not an integral only over the source support.

At identity links this cubic has zero Gaussian correlation with every
linear fermion source, with both first and second mass derivatives
also zero. Its full six-fermion square has exactly three crossing
covariance lines. This cancellation is proved from the original
color coefficients, rather than inferred from odd-source parity.

Equation (3) is an identity-background source result. At general links
the original cubic contains nontrivial adjoint transports and its
self-contractions need not be annihilated by this color argument.
The original curvature current itself vanishes at identity links.
Consequently (3) is neither the full compact weak-coupling current
reference nor a bound on the full interacting `B_0` Gram bracket.
The full source algebra, including the nonidentity cubic coefficients,
the other parts of `B_0` and all higher generated fermion degrees,
remains the problem to be integrated.

## 2. Complete images along any of the four coordinate axes

The inherited dispersion notation is that of the
[complete reference mass proof](sources/reference_mass_jets.md),
equations (6)--(10). To sum in one chosen coordinate direction, its
three complementary momentum coordinates enter

\[
w=\sum_{\nu\ne\mu}(1-\cos k_\nu),\qquad
S^2=\sum_{\nu\ne\mu}\sin^2k_\nu,\qquad
b=1+m+w,
\qquad
\cosh\omega_f=\frac{b^2+1+S^2}{2b}.                         \tag{4}
\]

These are the same scalar quantities with their coordinate labels
permuted; no spinor subspace is selected. On the full centered zone,

\[
\frac12<b<8,\qquad w\le6,\qquad
w^2+S^2\ge2w.
\]

The last inequality gives

\[
\cosh\omega_f-1
=\frac{(m+w)^2+S^2}{2b}
\ge\frac{(1-1/2592)w}{b}\ge\frac w9.                    \tag{5}
\]

For `0<=u<=1`, `cosh u<=1+u^2`, as follows by dividing its positive
power series by `u^2` and using `cosh 1<2`. Since `sqrt(w)/3<1`,
(5) implies

\[
\omega_f\ge\frac{\sqrt w}{3}
\ge\frac{\sqrt2}{3\pi}|\boldsymbol k|
\ge\frac{|\boldsymbol k|}{9}.                              \tag{6}
\]

The middle step uses `sin(|k_nu|/2)>=|k_nu|/pi` in each centered
coordinate. The last step follows from `pi<4<3sqrt2`.
The inherited mass-gap bound remains valid with the same permutation:

\[
\omega_f\ge|\log(1+m)|.                                   \tag{7}
\]

For completeness, subtracting the zero-transverse dispersion gives

\[
2b\left[\cosh\omega_f-
\frac{(1+m)+(1+m)^{-1}}2\right]
=\left[2+(1+m)-(1+m)^{-1}\right]w
+2\sum_{\nu<\rho,\ \nu,\rho\ne\mu}
(1-\cos k_\nu)(1-\cos k_\rho)\ge0.
\tag{8}
\]

Along the temporal axis, the two images are exactly those of the
pinned proof. Along a spatial axis the direction is periodic, so
the two complete image coefficients at `0<u<N` are instead

\[
\frac{e^{-u\omega_f}-e^{-(N-u)\omega_f}}
 {2b(1-e^{-N\omega_f})},\qquad
\frac{e^{-u\omega_f}+e^{-(N-u)\omega_f}}
 {2b\sinh\omega_f(1-e^{-N\omega_f})}.                     \tag{9}
\]

They multiply the full `gamma_mu` and the full complementary
Clifford numerator, respectively. The latter has norm
`sinh omega_f`, by the exact identity (10) of the pinned proof.
The two positive images' sum and absolute difference combine to
twice their maximum. Thus the complete inverse at a separated
coordinate is bounded by

\[
\frac{e^{-\omega_f\min(u,N-u)}}{b(1+e^{-N\omega_f})}
\quad\hbox{for the temporal direction},
\]
\[
\frac{e^{-\omega_f\min(u,N-u)}}{b(1-e^{-N\omega_f})}
\quad\hbox{for a spatial direction}.                       \tag{10}
\]

In the second case the three complementary momenta still include
the original antiperiodic temporal momentum. Therefore
`|boldsymbol k|>=pi/N`, and (6) gives `Nomega_f>=pi/9>1/3`.
Since `exp(1/3)>1+1/3+1/18>4/3`,

\[
(1-e^{-N\omega_f})^{-1}<4.
\tag{11}
\]

Both cases of (10) consequently have the common upper bound
`8 exp[-omega_f min(u,N-u)]`. A periodic image denominator
was not silently replaced by an antiperiodic one.

At zero complementary momentum in the temporal case and `m=0`,
the exact limiting separated inverse is `gamma_0/2`. The same
bound holds directly; no singular division by `sinh 0` is used.

## 3. Every transverse momentum and the pointwise inverse

For distinct original sites choose a coordinate attaining
`|x-y|_infinity`. Its distance is an integer between one and `N/2`.
Keep all three complementary momentum sums and use (6)--(7):

\[
e^{-\omega_f|x-y|_\infty}
\le e^{-|\log(1+m)|\,|x-y|_\infty/2}
 e^{-|\boldsymbol k|\,|x-y|_\infty/18}.                    \tag{12}
\]

In centered integer or half-integer coordinates,
`boldsymbol k=2pi boldsymbol nu/N`. The Euclidean norm is at least
the coordinate absolute sum divided by `sqrt3`. Using
`pi>3` and `sqrt3<2`, each of the three complete sums is bounded by

\[
\sum_{n\in\mathbb Z}
 e^{-|x-y|_\infty |n|/(6N)}
\le1+\frac{12N}{|x-y|_\infty}
\le\frac{18N}{|x-y|_\infty},
\tag{13}
\]

or, for a half-integer coordinate, by

\[
\sum_{n\in\mathbb Z}
e^{-|x-y|_\infty|n+1/2|/(6N)}
=\frac1{\sinh(|x-y|_\infty/(12N))}
\le\frac{12N}{|x-y|_\infty}.
\tag{14}
\]

Extending the finite centered grid to these infinite positive sums
overcounts it. After its original `N^(-3)` normalization, (10)--(14)
give `8*18^3/|x-y|_infinity^3`. Since the distance is at least one,
replacing its denominator by `(1+|x-y|_infinity)^3` costs at most
eight. The resulting constant is

\[
8\cdot18^3\cdot8=2^9 3^6.                               \tag{15}
\]

At coincident sites the full thermal-Gram sum from
[the pinned Gram theorem](sources/thermal_gram_bounds.md),
equations (8)--(11) and (12), gives

\[
\|D_W(1,m)^{-1}(x,x)\|
\le\sqrt{\frac{2592}{2591}}\frac{\sqrt{15}}4<1.
\tag{16}
\]

This is below the first constant of (1). Thus the contact is retained
and the first line of (1) holds everywhere.

## 4. Complete four-dimensional convolutions and the first two jets

On a four-dimensional torus, the number of sites at integer maximum
distance `k>=1` is at most

\[
(2k+1)^4-(2k-1)^4=64k^3+16k\le80k^3.                   \tag{17}
\]

Periodic identifications only reduce this count. The contact shell
has one site. Summing (17) gives, for every nonnegative radius `R`,

\[
\sum_{|z-x|_\infty\le R}(1+|z-x|_\infty)^{-3}
\le81(1+R),
\]
\[
\sum_{|z-x|_\infty\le R}(1+|z-x|_\infty)^{-2}
\le81(1+R)^2.
\tag{18}
\]

For `R>0`, the two needed tails satisfy

\[
\sum_{|z-x|_\infty>R}(1+|z-x|_\infty)^{-6}
\le40/R^2,
\qquad
\sum_{|z-x|_\infty>R}(1+|z-x|_\infty)^{-5}
\le80/R.
\tag{19}
\]

For distinct endpoints split the complete intermediate-point sum into
the two balls of radius half the endpoint distance, then the remaining
points. Overcounting an overlap is harmless. On the remaining points
split according to which endpoint is closer. Equations (18)--(19)
give the exact outward convolution constants

\[
\boxed{
\sum_z\frac1{(1+|x-z|_\infty)^3(1+|z-y|_\infty)^3}
\le\frac{2048}{(1+|x-y|_\infty)^2},}
\tag{20}
\]
\[
\boxed{
\sum_z\frac1{(1+|x-z|_\infty)^2(1+|z-y|_\infty)^3}
\le\frac{1024}{1+|x-y|_\infty}.}
\tag{21}
\]

Explicitly, the first three-region price is at most
`324+324+1280=1928<2048`; the second is at most
`162+162+640=964<1024`. At coincident endpoints, (17) bounds the
respective sums by `41` and `81`, so (20)--(21) still hold.

The mass derivatives are exact full-matrix identities,

\[
\partial_mD_W^{-1}=-D_W^{-2},\qquad
\partial_m^2D_W^{-1}=2D_W^{-3}.                            \tag{22}
\]

Their position products sum every original intermediate site and
coordinate. Temporal seam signs remain until absolute values are
taken. The torus triangle inequality keeps the exponential of (1)
through each convolution. Therefore the two constants are

\[
2048(2^9 3^6)^2=2^{29}3^{12},\qquad
2\cdot2048\cdot1024(2^9 3^6)^3=2^{49}3^{18}.
\tag{23}
\]

This proves the remaining lines of (1) by differentiating the exact
inverse, rather than differentiating an upper bound.

## 5. Original forest average and exact real mass resummation

The inherited identity is

\[
D_{\rm ref}^{-1}
=\frac13\left(I+QD_W(1,m)^{-1}Q^\dagger\right).
\tag{24}
\]

Every original forest row has all eighty-one fine endpoints, with
coefficient modulus `1/9`. Consequently the full double endpoint sum
costs `81^2/81=81`, before the factor `1/3` in (24). For two distinct
retained sites their fine endpoint distances are at least
`3|x-y|_infinity-2>=|x-y|_infinity`. At coincident retained sites
the lower distance bound is zero. Applying (1) to all endpoint pairs,
and preserving the identity term of (24), proves (2).

In Fourier language this is exactly the full eighty-one-alias average;
no alias or high fermion degree has been removed. The unitary original
charge matrix does not change the complete endpoint operator norm.

The real mass may be shifted exactly as long as both endpoints remain
inside the signed cap: `D_W(1,m+delta_m)=D_W(1,m)+delta_m I`.
Recomputing (24) at the shifted real mass resums that complete quadratic
change. Equations (1)--(2) hold there with their unchanged constants.
This statement concerns the original fine mass change and its exact
blocked quadratic image; it does not identify that image with an
arbitrary local retained mass term.

## 6. The original point-split cubic at identity links

The original full coefficient, with its incoming transport still
displayed, is equation (6) of the
[complete nonlinear-source theorem](sources/complete_nonlinear_source_domain.md):

\[
B_{\rm cubic}(U;x)=\frac1\beta\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\tag{25}
\]

At identity links, the two full endpoint blocks of the outgoing
derivative are

\[
-\tfrac12(1-\gamma_\mu)\operatorname{ad}(T_a),\qquad
+\tfrac12(1+\gamma_\mu)\operatorname{ad}(T_a),
\tag{26}
\]

and the incoming edge has the same two blocks with its original
endpoints. Every temporal seam sign is inherited from the original
shift. The incoming adjoint rotation in (25) is then the identity.
Since `operatorname{ad}(T_a)` is the original SU(2) structure matrix,
each nonzero cubic monomial contains exactly one field of each of
the three colors.

The full identity-reference covariance and both its mass derivatives
are diagonal in these colors. Every contraction of two fields within
the same cubic monomial is therefore zero, at any pair of its actual
fine endpoints. This proves the stated zero correlations with any
linear source, without replacing (25) by a source with contractions
subtracted. In the square of (25), all six fields are retained. Of
the six possible all-crossing pairings, exactly the color-matching
pairing can survive. The other nine pairings of six fields contain
a forbidden self-contraction. The surviving three covariance factors
keep their original spinor matrices and their fermionic permutation sign.

The coefficient price can be evaluated in the pinned spinor frame
of [the original Majorana transfer construction](sources/all_slab_majorana_transfer.md),
equations (2)--(3), without changing that frame. Each gamma row has
one entry of modulus one. The full entry sums of `C(1+gamma_mu)`
and `C(1-gamma_mu)` are both four when `mu=0`, and both eight for
each spatial direction. Each adjoint generator has two entries of
modulus one. There are four endpoint blocks per direction in (25),
including incoming and outgoing edges, each with coefficient `1/2`.
For each output spinor row the full price is therefore

\[
3\cdot4\cdot\tfrac12\cdot2\cdot4
+3\cdot3\cdot4\cdot\tfrac12\cdot2\cdot8
=48+288=336.
\]

All four output rows give

\[
\|B_{\rm cubic}(1;x)\|_{\rm coefficients}\le1344/\beta.
\tag{27}
\]

Exterior reordering can only lower this absolute coefficient price.
The verifier constructs the full original polynomial and finds exactly
273 nonzero canonical cubic monomials in each output row, with entry
sum 336. No Wilson hopping zero is replaced by a field restriction.
All original integration coordinates remain.

## 7. Complete six-fermion source bounds at the required powers

Each support point of (25) is at most one fine step from its center.
For the two centers `(t,boldsymbol x)` and zero, with `t=N/3`, every
crossing line therefore has distance at least `N/3-2`. For `N>=12`,
its denominator `1+distance` is at least `N/4`.

For each pair of complete cubic monomials, the preceding color
calculation leaves the product of three full covariance entries.
The undifferentiated price is `(2^9 3^6)^3`; the first derivative
has three placements with price

\[
3\,(2^{29}3^{12})(2^9 3^6)^2;
\]

the second derivative has all three second-order placements and all
six ordered first-order placements, with total price

\[
3\,(2^{49}3^{18})(2^9 3^6)^2
+6\,(2^{29}3^{12})^2(2^9 3^6).
\tag{28}
\]

The three denominator powers are respectively 9, 8 and 7. Retaining
all `N^3` spatial sink sites and the full coefficient price (27)
gives exactly (3). Each line retains the exponential in (1); the
three distances have sum at least `N-6`, giving its displayed
exponential. No third mass derivative is used.

At this fixed reference Gaussian the only explicit bare-beta
dependence of this two-source coefficient is `beta^(-2)`.
Its beta derivative of order `k` is therefore exactly
`(-1)^k (k+1)! beta^(-k)` times the same coefficient. This supplies
its mixed first-two-mass/bare-coupling derivatives without changing
the source prefactor or introducing an output-coupling coordinate.

## 8. Saturation consequence and remaining supplier

The new statements supply actual mass-resummed connection kernels and
an exact three-line gain for the identity evaluation of the original
cubic. They do not use the finite-volume condition `b V_c/2<log 2`.
They also do not prove that this condition has been removed from the
complete interacting saturation theorem.

In the original generated logarithm, nonidentity gauge coefficients,
all even interaction vertices, and all scalar weights remain. An odd
current cut still permits one line in general. Neither (1) nor (3)
turns those complete source cuts into three-line cuts. The full
antisymmetrized defect bracket may cancel mass-parallel terms, but
an upper bound for its remaining original coefficients, after both
independent coarse integrations, is still required.

In particular no conditional value at identity coarse field is
identified with the full coarse Haar integral. No quantitative
physical-partition lower-bound condition is introduced; the common
partition still cancels in the Ward ratio. The original fixed-bare
coupling trajectory remains `g_N^2=K_0/log N`. B08 stays open, and
the accepted Wilson score remains 40.

## 9. Verification

Run `python3 -I -B verify_spacetime_two_jet_sources.py --check`.
The exact checks retain the full Clifford and color matrices, actual
periodic and antiperiodic one-axis inverses, the complete fine Fourier
sum and first two mass jets in a finite algebra fixture, both complete
torus convolutions, all original point-split cubic coefficients and
their seam placements, and the full six-field Wick identity. Imported
sources are pinned by commit, path, blob, byte count and SHA-256.
Finite checks support the displayed analytic estimates; they are not
the proof of all-period or full interacting saturation. A distinct
internal AI review is required.
