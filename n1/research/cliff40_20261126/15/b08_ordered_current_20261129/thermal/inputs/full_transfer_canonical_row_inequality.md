# Complete canonical-row inequality for the original kinetic transfer

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/temporal_mass`. Task `cliff40-15`, Issue 149. Immutable input
`5adae318448dc7b80b2eb4d7273e38c138725f3f`, tree
`a2603d0f5f74fee558982f9b505115c5d507ebee`.

**Supplementary theorem submitted for distinct review. No original
numerator sign, tuned mass, mass gap, or additional completion credit.**
The first theorem concerns the actual complete Wilson transfer. The
last finite example tests a proposed extension of that theorem; its
two auxiliary gauge states are not an original Wilson gauge field.

## 1. Original density, all canonical rows, and full transfer

Retain the original complete density and its normalization [1, 2]:

\[
F_m^{\mathrm{can}}=(2\kappa)^{-6N^3}F_\kappa,
\qquad
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2}.
\tag{1}
\]

Here T denotes the kinetic presentation of the original transfer,
K is the complete Wilson gauge convolution, and v is the original
positive spatial gauge weight. All gauge coordinates and all
`2^(6N^3)` Fock occupations remain. The rows `c_r`,
`1<=r<=6N^3`, enumerate every original complex canonical annihilator;
their adjoints are all retained. This enumeration does not expand
the original output-spinor matrices or change their coherent dictionary.
The inherited canonical anticommutation relations are

\[
\{c_r,c_s^\dagger\}=\delta_{rs}I,
\qquad \{c_r,c_s\}=0.
\tag{2}
\]

Conjugation by the positive density on the entire annihilator/creator
column has the original matrix [1]

\[
S=\begin{pmatrix}
B_m+P^\dagger B_m^{-T}P&P^\dagger B_m^{-T}\\
B_m^{-T}P&B_m^{-T}
\end{pmatrix},
\quad
S^{-1}=\begin{pmatrix}
B_m^{-1}&-B_m^{-1}P^\dagger\\
-PB_m^{-1}&B_m^T+PB_m^{-1}P^\dagger
\end{pmatrix}.
\tag{3}
\]

The original `P=A_can` and `B_m` satisfy `B_m>=(1+m)I`.
Both full blocks have dimension `6N^3`. The scalar normalization
in (1) leaves (3) unchanged. In this theorem
`0<=m<=1/2592`; strict margins below require `m>0`.
No assertion at the negative endpoint is made.

## 2. Exact full sum and its positive mass margin

The density conjugation in (3), with adjoints kept in their original
order, gives the complete identity

\[
\begin{aligned}
&\sum_{r=1}^{6N^3}
\left(c_r^\dagger F_m^{\mathrm{can}}c_r
-c_rF_m^{\mathrm{can}}c_r^\dagger\right)
-\frac12\left\{
\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),
F_m^{\mathrm{can}}\right\}\\
&=\begin{pmatrix}(c_r)_r\\(c_r^\dagger)_r\end{pmatrix}^{\!\dagger}
F_m^{\mathrm{can}}
\begin{pmatrix}
I-B_m^{-1}&0\\
0&B_m^T-I+PB_m^{-1}P^\dagger
\end{pmatrix}
\begin{pmatrix}(c_r)_r\\(c_r^\dagger)_r\end{pmatrix}.
\end{aligned}
\tag{4}
\]

Every entry of the canonical column in (4) is an operator; multiplication
by the displayed numerical matrix means the sum over all its two
complete block indices. To check the orders directly, move the density
through that column using (3). The coefficient of the resulting
quadratic expression is exactly

\[
\begin{pmatrix}I&0\\0&-I\end{pmatrix}
-\frac12\left[
S^{-1}\begin{pmatrix}I&0\\0&-I\end{pmatrix}
+\begin{pmatrix}I&0\\0&-I\end{pmatrix}S^{-1}
\right]
=\begin{pmatrix}
I-B_m^{-1}&0\\
0&B_m^T-I+PB_m^{-1}P^\dagger
\end{pmatrix}.
\tag{5}
\]

This uses the inverse conjugation matrix and both anticommutator
orders. The off-diagonal cancellation in (5) does not discard the
pairing contribution: `PB_m^(-1)P^dagger` remains in the lower block.
Since the density is positive and commutes with numerical coefficients,
the coefficient-matrix order implies the operator order in (4).
The exact bounds are

\[
I-B_m^{-1}\ge\frac{m}{1+m}I,
\qquad
B_m^T-I+PB_m^{-1}P^\dagger\ge mI.
\tag{6}
\]

Each canonical row commutes with K and v. Multiplying (4) by v and
conjugating by `K^(1/2)` therefore preserves every order and gives

\[
\boxed{
\frac1{1+m}\sum_{r=1}^{6N^3}c_r^\dagger Tc_r
-(1+m)\sum_{r=1}^{6N^3}c_rTc_r^\dagger
\ge\frac12\left\{
\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T
\right\}.}
\tag{7}
\]

Thus (7) holds for the actual complete gauge-integrated kinetic
transfer, uniformly in beta and N. In particular it holds on the
prescribed `beta=4 log N`, for every original `3|N`, `N>=36`.
It required no canonical conjugation matrix for the integrated T.
Its reason for surviving the gauge convolution is the linear
dependence on the positive density together with the exact commutation
of the bare canonical rows with K.

At fixed N the original compact gauge space makes v and the density
bounded positive multipliers, and K is positive and trace class.
The rows are bounded on the complete Fock space. Consequently every
operator in (7) is bounded and the stated thermal traces exist.
The proof does not take an inverse of K or of a small transfer eigenvalue.

## 3. Physical traces retain the charged intermediate columns

The complete sums in (7) are gauge invariant. An individual `c_r`
need not preserve the physical space. When the input belongs to that
space, `Tc_r` and `Tc_r^dagger` in (7) still use the full kinematic
transfer on the resulting charged vectors.

Let `Z_N=Tr_phys(T^N)` be the original physical partition. Congruence
by `T^((N-1)/2)` and the physical trace give the actual inequality

\[
\begin{aligned}
&\frac1{(1+m)Z_N}\sum_{r=1}^{6N^3}
\left\|T^{1/2}c_rT^{(N-1)/2}\right\|_2^2
-\frac{1+m}{Z_N}\sum_{r=1}^{6N^3}
\left\|T^{1/2}c_r^\dagger T^{(N-1)/2}\right\|_2^2\\
&\hspace{12mm}\ge
\frac1{Z_N}\operatorname{Tr}_{\mathrm{phys}}
\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger)T^N\right].
\end{aligned}
\tag{8}
\]

The Hilbert--Schmidt norms in (8) sum a complete physical input basis
and the full kinematic output norm. No charged intermediate state has
been replaced by a physical one. On the right the summed number
operator preserves the physical space, so cyclicity of its bounded
product with `T^N` is valid. Commutation with T is not assumed.

Equation (7) also holds as a quadratic-form inequality on every
complete thermal current column. Inserting
`T^((t-2)/2) T_(chi_a) T^((N-t-2)/2)` retains the complete current,
both electric boundary half-powers, and every density tangent. It
then compares additional charged columns obtained by acting with all
canonical rows. Its right side contains the anticommutator with T;
it is not the ordinary fermion-number expectation of that current
column. Pairing already prevents the summed number operator from
commuting with the density. Accordingly (7) or (8) alone gives neither
a fermion-degree estimate for the actual current nor a parity-sector
spectral gap. The canonical diagonal matrix in (5) is not `gamma_0`.

## 4. Arbitrary bosonic annihilator rows at a fixed gauge field

Here `h(U)` is an arbitrary complex coefficient row on all original
annihilator modes, smooth in the original gauge coordinates. The
product `h(U)c` is scalar in the canonical-row indices and can carry
any retained external source index. It acts on the entire Fock space.
Its coefficient is a multiplier, not a Haar derivative. At each fixed
gauge configuration the following identity is exact:

\[
\begin{aligned}
&(h(U)c)^\dagger F_m^{\mathrm{can}}(h(U)c)
-(h(U)c)F_m^{\mathrm{can}}(h(U)c)^\dagger\\
&\quad-\frac12\left\{
(h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger,
F_m^{\mathrm{can}}\right\}\\
&=[F_m^{\mathrm{can}},h(U)c]^\dagger
(F_m^{\mathrm{can}})^{-1}
[F_m^{\mathrm{can}},h(U)c]
+h(U)(I-B_m^{-1})h(U)^\dagger F_m^{\mathrm{can}}\\
&\ge\frac{m}{1+m}\,h(U)h(U)^\dagger F_m^{\mathrm{can}}.
\end{aligned}
\tag{9}
\]

For completeness, expand the commutator square in (9). Its difference
from the left side is the original CAR contact minus

\[
F_m^{\mathrm{can},1/2}
\left\{
F_m^{\mathrm{can},-1/2}(h(U)c)F_m^{\mathrm{can},1/2},
\left[F_m^{\mathrm{can},-1/2}(h(U)c)F_m^{\mathrm{can},1/2}\right]^\dagger
\right\}
F_m^{\mathrm{can},1/2}.
\]

The displayed anticommutator is the scalar
`h(U)(S^(-1))_(11)h(U)^dagger=h(U)B_m^(-1)h(U)^dagger`.
The original CAR contact is `h(U)h(U)^dagger`. This proves (9),
including its sign, without an assumption that the coefficient row
commutes with the numerical matrix `B_m`.

The creator partner is retained as well. Replacing `h(U)c` by its
adjoint reverses the whole left side of (9). Its commutator-square
identity still holds, but its scalar contact becomes

\[
\overline{h(U)}
\bigl(I-B_m^T-PB_m^{-1}P^\dagger\bigr)h(U)^T
\le-m\,h(U)h(U)^\dagger.
\tag{10}
\]

Thus the positive scalar contact in (9) applies to an annihilation
row. For a mixed annihilation/creation row the contact instead uses
the whole `I-S^(-1)` and has no asserted nonnegative sign. The full
Majorana source cannot be replaced by the annihilation row alone.

## 5. All six corrections for a gauge-dependent coefficient row

Write every factor explicitly. Subtracting the `K^(1/2)` congruence
of the entire density expression on the left of (9), multiplied by v,
from the identical three-term expression with T in place of the density
gives exactly

\[
\begin{aligned}
&[(h(U)c)^\dagger,K^{1/2}]\,vF_m^{\mathrm{can}}K^{1/2}(h(U)c)\\
&+K^{1/2}(h(U)c)^\dagger vF_m^{\mathrm{can}}[K^{1/2},h(U)c]\\
&-[h(U)c,K^{1/2}]\,vF_m^{\mathrm{can}}K^{1/2}(h(U)c)^\dagger\\
&-K^{1/2}(h(U)c)vF_m^{\mathrm{can}}[K^{1/2},(h(U)c)^\dagger]\\
&-\frac12[(h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger,K^{1/2}]
vF_m^{\mathrm{can}}K^{1/2}\\
&-\frac12K^{1/2}vF_m^{\mathrm{can}}
[K^{1/2},(h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger].
\end{aligned}
\tag{11}
\]

There is no rearrangement of any factor through the density in (11).
The two source differences and the contact difference are self-adjoint
in total. All six terms vanish for a gauge-independent h. A general
bosonic multiplier does not commute with K; its correction has no
definite sign. Even a pointwise unitary gauge multiplier cannot be
removed from these commutators.

The complete original electric current has the two coherent primitives
`{D_i^j,c^j T}/beta` and `{D_i^j,T c^(j dagger)}/beta`, together with
the unchanged spinor dictionary and both outer `T^(1/2)` factors [2, 3].
Their complete differentiated density and induced cubic terms remain.
Those primitives are not arbitrary multiplication rows `h(U)c`.
Consequently (9) does not silently include the full electric source,
and the six-term identity (11) does not supply a current-relative bound
for that source. Estimating the latter requires the actual weighted
thermal columns, not only an unweighted operator or first kinetic
moment estimate.

The obstruction to assigning a definite fermion degree is already
visible before the original spinor contraction. The complete number
grading commutes with each original Haar derivative. The CAR and the
Leibniz rule therefore give, in the two original electric orders,

\[
\begin{aligned}
&\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),
\{D_i^j,c^jT\}\right]\\
&\qquad=-2\{D_i^j,c^jT\}
+\left\{D_i^j,c^j\left[
\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T\right]\right\},\\
&\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),
\{D_i^j,Tc^{j\dagger}\}\right]\\
&\qquad=2\{D_i^j,Tc^{j\dagger}\}
+\left\{D_i^j,\left[
\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T\right]c^{j\dagger}\right\}.
\end{aligned}
\tag{11a}
\]

For the fully marked primitives, the right sides of (11a) are multiplied
on both sides by `T^(1/2)` and divided by beta. The complete commutator
also contains the following two boundary terms in each order:

\[
\begin{aligned}
&\frac1\beta
\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T^{1/2}\right]
\{D_i^j,c^jT\}T^{1/2}\\
&\quad+\frac1\beta T^{1/2}\{D_i^j,c^jT\}
\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T^{1/2}\right],\\[2mm]
&\frac1\beta
\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T^{1/2}\right]
\{D_i^j,Tc^{j\dagger}\}T^{1/2}\\
&\quad+\frac1\beta T^{1/2}\{D_i^j,Tc^{j\dagger}\}
\left[\sum_{r=1}^{6N^3}(c_r^\dagger c_r-c_rc_r^\dagger),T^{1/2}\right].
\end{aligned}
\tag{11b}
\]

All original color, direction, site, and spinor contractions must still
be applied to (11a)--(11b). Pairing does not conserve the complete
canonical number, so its commutator with T cannot be set to zero.
The same applies to the boundary half-powers. These are explicit
additional terms, not a physical fermion-degree estimate.

## 6. Exact complete auxiliary failure of the uncorrected weighted claim

This example has all six complex canonical modes, all 64 occupations,
and both auxiliary gauge states. It tests the unrestricted algebraic
extension of (9) through K, and makes no claim about an original
clover coefficient or Wilson gauge integral. Set

\[
m=\frac1{2592},\qquad B_m=(1+m)I_6,\qquad P=0,
\qquad F_m^{\mathrm{can}}=(1+m)^{6-\sum_{r=1}^{6}c_r^\dagger c_r},
\]
\[
K^{1/2}=\frac13\begin{pmatrix}2&1\\1&2\end{pmatrix},
\qquad K=\frac19\begin{pmatrix}5&4\\4&5\end{pmatrix},
\qquad T=K\otimes F_m^{\mathrm{can}},
\]
\[
h(U)c=\begin{pmatrix}1&0\\0&-1\end{pmatrix}
\otimes\frac16\sum_{r=1}^{6}c_r.
\tag{12}
\]

All six coefficients in the row are nonzero. The full density and
transfer are strictly positive on all 128 states. Evaluate the entire
three-term expression on the left of (9), with T replacing the density,
on the test vector `(1,-1)^T` tensor the full Fock vacuum. This is a
quadratic-form test of the full operator; no state or mode is removed
from any operator. On that vacuum the matrix left after its Fock
expectation is exactly

\[
\frac{(1+m)^5}{6}\left[
(1+m)K-
\begin{pmatrix}1&0\\0&-1\end{pmatrix}
K\begin{pmatrix}1&0\\0&-1\end{pmatrix}\right].
\tag{13}
\]

The two gauge quadratic forms are `2/9` and `2`, respectively.
The complete expectation is therefore

\[
\boxed{
\frac{(1+m)^5(m-8)}{27}
=-\frac{20735\,2593^5}{27\,2592^6}<0.}
\tag{14}
\]

The same row satisfies the positive density identity (9) before the
kinetic congruence. Equation (14) identifies the concrete failure of
dropping (11). It neither disproves a Wilson-specific weighted estimate
nor supplies a physical numerator sign.

## 7. Verification and exact boundary of the result

`verify_full_transfer_canonical_row_inequality.py` uses rational and
Gaussian-rational arithmetic. It retains six modes and all 64
occupations in two complete noncommuting Gaussian fixtures, both
coherent orders, and all 128 states in the auxiliary kinetic tests.
It checks the full conjugation matrix, (4), the density identity (9),
the signed creator contact (10), kinetic preservation of the complete
sum, every term of (11), and the exact negative value (14).
Its three named groups are finite algebraic checks of the displayed
proof. They are not evaluation of an interacting lattice integral.

The result newly established here is (7), its physical interpretation
(8), and the precise weighted boundary (9)--(14). No identification
with the output-spinor `gamma_0`, no omission of creator or electric
terms, and no physical sector gap is used. In particular the original
Ward numerator signs, nonzero determinant at tuned masses, and
`N mfrak_m -> 0` remain unproved. No score change is requested.

## Sources

Paths are relative to `n1/research/cliff40_20261126/15/` at the immutable
input, except the explicitly identified companion manuscript.

1. `b08_current_comparison_20261128/electric/complete_connection_mass_response.md`,
   equations (4)--(6): full canonical matrix, inverse, and mass margin.
2. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1), (2), (5), (20): complete density normalization,
   coherent adjoint, physical source, and kinetic presentation.
3. Companion `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (11)--(13): both complete electric source orders and
   their exact thermal boundaries. This companion is used to state
   the current-application boundary, not to prove (4)--(14).

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/temporal_mass`.
