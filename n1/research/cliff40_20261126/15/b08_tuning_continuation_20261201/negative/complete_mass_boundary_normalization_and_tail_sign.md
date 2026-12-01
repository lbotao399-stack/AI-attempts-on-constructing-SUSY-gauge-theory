# Original normalization at the negative transfer boundary and both mass tails

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root/endpoint_structure`.
Issue149, cliff40-15, original Wilson--Majorana B08.3.3.
Research input: `921a1441fc3c99e454e96e083ce8881ceb7313ac`, PR239.
The reviewed score input remains PR262 at
`62730ff0206b84aa915a358827b7b88c0dc86755`, namely \(1012/25=40.48\).
This calculation changes no criterion, ledger, coupling or accepted packet.

The complete original partition satisfies the stronger comparison

\[
\boxed{Z_N(m,\beta)\ge Z_{\rm gauge}(\beta)>0,
\qquad m\ge-1.}
\tag{1}
\]

It follows from a full physical transfer comparison, retaining the
original signed Pfaffian. A quantified continuation then gives a small
connected normalization interval below minus one. Thus minus one is
not a hard boundary of the normalized original finite integral.
The negative large-mass tail nevertheless has a positive numerator,
not the negative numerator required by B08.3.3. No negative endpoint,
critical root, admissible residual sequence, or completion credit is
claimed.

## 1. Original coupling, source and acceptance data

Keep exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{2}
\]

The original independent integrated products remain

\[
P_N=\widehat s_2\widehat\tau_1-
       \widehat s_1\widehat\tau_2,
\qquad
\widehat\delta_N=\widehat c_1\widehat\tau_2-
       \widehat c_2\widehat\tau_1.
\tag{3}
\]

Every source row, all four physical spinor outputs, complete clovers,
Majorana contacts, spatial momentum and thermal arc retain the original
meaning. Each product in (3) has two independent full integrations.
The physical normalized numerator is \(P_N/Z_N^2\); the physical Ward
mass is \(P_N/\widehat\delta_N\) where its denominator is nonzero.

The frozen B08.3.3 criterion requires a negative numerator at the lower
side of one verified common search interval, at every cutoff in (2).
It does not separately write a lower bound of minus one. The previously
verified common interval used \(m>-1\) because that is the domain of
its imported quantitative normalization theorem. Any actual critical
or residual witness still has to satisfy the original cap

\[
-1/2592\le m\le1/2592.
\tag{4}
\]

The continuation proved below neither changes (4) nor establishes an
admissible witness there.

## 2. The complete canonical density has an exact occupied-state value

Use the original canonical coherent formulation from the
[signed transfer comparison][signed-transfer]. There are \(6V_s\)
complex canonical modes on a spatial slice of \(V_s\) sites, encoding
the original four-component adjoint Majorana field. Its complete local
density is

\[
\begin{aligned}
B_m&=(1+m)I+W_s,\qquad
W_s=\frac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I),\\
F_m^{\rm can}
&=e^{-c^TA_{\rm can}c/2}
       \det B_m\,\Gamma(B_m^{-1})
       e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\end{aligned}
\tag{5}
\]

The matrices \(A_{\rm can}\), the annihilation column \(c\), and the
complete exterior operator \(\Gamma\) have precisely their inherited
definitions. The pairing matrix is independent of mass. For \(m>-1\),

\[
B_m\ge(1+m)I>0,
\qquad F_m^{\rm can}>0.
\tag{6}
\]

Consider the normalized canonical Fock vector occupying all \(6V_s\)
modes. Every creation operator kills this vector. The right exponential
in (5) therefore acts as the identity on it. On this same top exterior
degree, the middle operator has exact value

\[
\det B_m\,\det(B_m^{-1})=1.
\tag{7}
\]

Taking the complete inner product, including the left exponential, gives

\[
\boxed{
\langle\text{fully occupied}|F_m^{\rm can}(U)
                |\text{fully occupied}\rangle=1.}
\tag{8}
\]

This is a matrix element of the original full local operator. Every
occupation degree and both pairing exponentials remain in that
operator. No physical state or source coefficient is deleted.

The vector is invariant under every local gauge transformation. At
each spatial site the adjoint color transformation has determinant
one, repeated for both canonical spin entries; its determinant on the
entire top exterior power is therefore one. Tensoring this vector
with any gauge-invariant scalar gauge wavefunction gives a vector in
the same original physical Hilbert space as the thermal trace.

The complete local operator has a polynomial continuation through
singular \(B_m\), as already established in the original
[one-Majorana transfer theorem][all-slab]. Equation (8) continues as
an exact polynomial identity. None of the separately displayed
inverse factors in (5) is used to define the endpoint.

## 3. Full physical transfer comparison

Use the original spatial Wilson multiplication \(v\) and full gauge
convolution \(K\). The canonical kinetic presentation of the full
physical transfer is

\[
K^{1/2}vF_m^{\rm can}K^{1/2}.
\tag{9}
\]

The exact equality with the original [mass-normalized thermal trace][thermal-normalization]
includes both the local factor

\[
F_\kappa=(2\kappa)^{6V_s}F_m^{\rm can}
\]

and the original Berezin Jacobian

\[
Z_m=(2\kappa)^{-6V_sN_t}Z_\kappa,
\qquad \kappa=\frac1{2(m+4)}.
\tag{10}
\]

They cancel in precisely (9). No mass-dependent normalization factor
is suppressed.

For any finite orthonormal family of gauge-invariant scalar gauge
wavefunctions, tensor every vector with the normalized fully occupied
Fock vector. Their norms and mutual inner products are unchanged.
Because \(K\) acts only on the gauge variables, (8) shows that the
entire quadratic-form matrix of (9) on this family is exactly the
quadratic-form matrix of the original pure-gauge transfer

\[
K^{1/2}vK^{1/2}.
\tag{11}
\]

Apply the variational characterization of every ordered eigenvalue
to these trial families inside the full physical Hilbert space.
For \(m>-1\), both complete transfers are positive and compact, so
every ordered physical eigenvalue is at least its corresponding
pure-gauge eigenvalue. Raising these nonnegative numbers to the
integer power \(N_t\), and summing all eigenvalues, gives

\[
Z_m\ge Z_{\rm gauge}.
\tag{12}
\]

This compares full traces. It neither replaces the full trace with a
chosen fermion sector nor assumes that powers preserve operator order.
All antiperiodic temporal fermions and the Haar-integrated temporal
holonomy have the original trace convention.

At fixed finite volume, \(Z_m\) is the entire original Pfaffian mass
polynomial. Passing to \(m=-1\) in (12) proves (1). Positivity at this
endpoint was already proved in the old [all-slab theorem][all-slab]
and its physical thermal continuation. The stronger comparison with
the entire pure-gauge partition is the additional statement here.

Together with the inherited [mass comparison][mass-normalization],
the combined exact lower bound is

\[
\boxed{
Z_m\ge\max\{1,(1+m)^{6V}\}\,Z_{\rm gauge},\qquad m\ge-1,
\quad V=V_sN_t.}
\tag{13}
\]

For negative mass this removes the vanishing factor in the old floor.
It does not assert pointwise positivity of a many-time Pfaffian.

### Even temporal periods admit every real mass for normalization

Every matrix entry of the complete middle factor in (5) is a
complementary exterior minor of \(B_m\), including its inherited
ordering sign. Thus the full density is a Hermitian operator
polynomial for every real mass, even where it is no longer positive.
Its coefficients are bounded uniformly on the compact gauge space.
The positive gauge convolution has Hilbert--Schmidt square root, so
every coefficient of (9) is trace class. Its fixed integer \(N_t\)-th
trace power is consequently a finite polynomial in the original mass.
It equals the original \(Z_m\) on \(m>-1\), and polynomial uniqueness
extends that same exact trace identity to all real \\(m\).

Equation (8) and the full trial-family comparison still hold there.
The selfadjoint transfer therefore has positive ordered eigenvalues
at least as large as all the pure-gauge ones. For even \(N_t\), every
negative eigenvalue also contributes a nonnegative \(N_t\)-th power.
Summing the complete trace gives the additional statement

\[
\boxed{Z_m\ge Z_{\rm gauge}>0,
\qquad m\in\mathbb R,\quad N_t\ \text{even}.}
\tag{13a}
\]

For odd \(N_t\), the negative eigenvalues can contribute with the
opposite sign, so this argument gives no all-real-mass comparison.
The required family (2) contains both temporal parities. Equation
(13a) does not justify removing any odd cutoff or replacing the
all-cutoff interval proved next. It asserts normalization, not
reflection positivity or positive source forms at arbitrary mass.

## 4. Explicit continuation below minus one at every required cutoff

The inherited [gauge-volume calculation][gauge-floor] gives

\[
Z_{\rm gauge}(\beta)
\ge\left[\frac1{576^4 e^3\beta^6}\right]^{N^4}.
\tag{14}
\]

At (2), use \(e<3\) and \(\log N<N\), retaining all original gauge
integrations, to obtain the strict rational lower bound

\[
Z_N(m,\beta_N)>
\frac1{2^{36N^4}3^{11N^4}N^{6N^4}},\qquad m\ge-1.
\tag{15}
\]

Here \(576=2^6\cdot3^2\), \(27=3^3\), and \(4^6=2^{12}\).
The Haar-volume estimate in (14) is inherited and is not awarded again.

For the original complex mass on the circle \(|z+1|=1\), the four
complete spin/shift hopping pairs have norm one. Their unitary shifts
retain the original temporal seam. Hence

\[
\|D_W(z)\|
\le |z+4|+4\le8,
\qquad
\left|\frac{\operatorname{Pf}(CD_W(z))}{\operatorname{Pf}(C)}\right|
\le8^{6N^4}.
\tag{16}
\]

The original Wilson gauge weight is at most one and its product Haar
measure has mass one, so the same last bound holds for \(|Z_N(z)|\).
Cauchy's differentiated integral on that circle gives

\[
|\partial_m Z_N\\(m\)|\le4\cdot8^{6N^4},
\qquad |m+1|\le\frac12.
\tag{17}
\]

The real part of this disk includes all real masses needed below.
Set the lower endpoint explicitly to

\[
\boxed{
-1-\frac1{2^{54N^4+3}3^{11N^4}N^{6N^4}}.}
\tag{18}
\]

Its distance from minus one is less than one half. The derivative
budget consumed between (18) and minus one is exactly

\[
\frac{4\cdot8^{6N^4}}
     {2^{54N^4+3}3^{11N^4}N^{6N^4}}
=\frac1{2^{36N^4+1}3^{11N^4}N^{6N^4}}.
\tag{19}
\]

Combining (15)--(19) proves the original normalization floor

\[
\boxed{
Z_N(m,\beta_N)>
\frac1{2^{36N^4+1}3^{11N^4}N^{6N^4}}>0
}
\tag{20}
\]

throughout the entire connected real interval from (18) to the
already accepted upper endpoint

\[
1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}.
\tag{21}
\]

On the part above minus one, use (15); below minus one, use (17)--(19).
No transfer positivity below minus one is inferred. This is a proved
normalization and continuity domain for the original finite integral,
not a new critical window or a negative-sign declaration. No frozen
common-family manifest is changed by this calculation.

For \(N=36\), the additional width and the floor (20) are exactly

\[
\frac1{2^{110854659}3^{38631168}},
\qquad
\frac1{2^{80621569}3^{38631168}},
\tag{22}
\]

respectively. Every unnormalized original source coefficient is a
finite mass polynomial. Consequently all normalized coefficients,
including the complete linear and cubic Ward terms and their source
contacts, continue analytically across minus one on this verified
interval. No inverse-background formula at a kernel is required.

## 5. The negative heavy-mass tail has the wrong numerator sign

The already accepted [complete polynomial margin][positive-endpoint]
imports the exact degrees and positive leading coefficients

\[
\deg_mP_N=12N^4-2t,\qquad
\deg_m\widehat\delta_N=12N^4-2t-1,
\tag{23}
\]

and the common leading-coefficient lower bound

\[
\frac{288}{N^{192N^4}(416\log N)^{4N/3}}.
\tag{24}
\]

It also bounds the sum of all remaining absolute coefficients of
each polynomial by \(512\cdot24^{12N^4}\). These are the complete
original integrated polynomials, with all wrapping paths and both
independent histories retained.

The first degree in (23) is even, while the second is odd. The same
all-coefficient triangle inequality used at the positive endpoint
therefore proves, for every real \\(m\) at least (21),

\[
\boxed{\begin{aligned}
P_N(-m)
&\ge\frac{288m^{12N^4-2t-1}}
 {N^{192N^4}(416\log N)^{4N/3}}>0,\\
-\widehat\delta_N(-m)
&\ge\frac{288m^{12N^4-2t-2}}
 {N^{192N^4}(416\log N)^{4N/3}}>0.
\end{aligned}}
\tag{25}
\]

This tail also has a well-defined original physical normalization.
For \(m>8\), \(0\le\sum_\mu L_\mu\le8I\), so

\[
\operatorname{Re}[-D_W(-m)]\ge(m-8)I.
\tag{26}
\]

The original Pfaffian is real, has no zero on this connected half-line,
and has positive leading sign \(m^{6N^4}\) as \(m\) increases without
bound. Its sign is therefore positive on every background there.
All its singular values obey (26), while
\(\|D_W(-m)\|\le m\). It follows that

\[
(m-8)^{6N^4}Z_{\rm gauge}
\le Z_N(-m,\beta_N)\le m^{6N^4},\qquad m>8.
\tag{27}
\]

In particular the Ward quotient in (25) is negative, but its numerator
is positive. A negative quotient obtained by a negative determinant
does not supply B08.3.3 and does not prove a numerator zero between
the two heavy tails.

## 6. What the boundary calculation leaves open

At every fixed cutoff, the full original amplitudes and \(P_N\) have
ordinary finite limits as \(m\downarrow-1\). Formula (20) shows that
the original normalizing partition \(Z_N\) remains strictly positive. A divergence in
a separate \(B_m^{-1}\) factor of (5) is cancelled in the complete
polynomial and cannot be used to select a dominant physical source.

The value and sign of the complete \(P_N(-1,\beta_N)\) have not been
calculated here. The occupation-state comparison signs the partition,
not the electric/magnetic source pairings in (3). Inserting the
source rows into (8) would require their entire ordered coherent
matrix elements, including all creation and annihilation terms and
their contacts. No equality for those insertions follows from the
unmarked identity (8).

The new physical conclusion is the partition comparison (1), with
its explicit connected continuation (18)--(20). The parity conclusion
(25) is an exact consequence of inherited complete coefficients. It
rules out the proposed negative-heavy-tail supplier. Neither result
establishes the missing actual negative numerator or the original
scaled physical mass limit. The score remains \(1012/25=40.48\).

## Verification and inputs

The adjacent read-only verifier retains all 64 Fock states for six
canonical modes, representing twelve Majorana coordinates and all
four physical spinor positions on its auxiliary slice. It constructs
the complete exterior polynomial, both pairing exponentials and the
original noncommuting rational adjoint links. It checks (8) at the
polynomial level and the exact normalization and continuation budgets.
Its finite fixture is not an evaluation of a required physical gauge
integral. The all-volume comparison is the argument in Sections2--4.
The input registry supplies immutable paths, Git blobs, lengths and
SHA256 values. Distinct internal AI mathematical review is required.

[signed-transfer]: inputs/signed_mass_transfer_boundary.md
[mass-normalization]: inputs/wilson_mass_normalization.md
[thermal-normalization]: inputs/thermal_mass_endpoint.md
[gauge-floor]: ../../b08_tuning_existence_20261128/normalization/explicit_signed_partition_floor.md
[all-slab]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/11cdc3207decc85fb4fb053057bf122dde6e9be2/n1/research/continuum_20261124/all_slab_majorana_transfer.md
[positive-endpoint]: ../../b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md
