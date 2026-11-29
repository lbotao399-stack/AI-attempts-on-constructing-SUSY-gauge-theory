# Spatial locality of the full Gaussian electric coefficients

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/forest_mass_route`. This is a finite-volume uniform coefficient
lemma for the original Wilson–Majorana source. It is not a change of
regulator or source, and does not remove the cubic density contacts.

## 1. Original one-particle data

Use the original six complex coherent modes per spatial site, both
creation and annihilation rows, and the exact matrices of
`n1/research/intrinsic_covariance_20261125/local_mass_sources.md`,
equations (1), (5), (6). With the original nearest-neighbor adjoint
shifts,

\[
B_m=(m+4)I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger),\qquad
A_{\rm can}=\frac i2\sum_{i=1}^{3}(\epsilon\sigma_i)(T_i-T_i^\dagger),
\]

\[
S=\begin{pmatrix}I&A_{\rm can}^\dagger\\0&I\end{pmatrix}
\begin{pmatrix}B_m&0\\0&B_m^{-T}\end{pmatrix}
\begin{pmatrix}I&0\\A_{\rm can}&I\end{pmatrix}.
\tag{1}
\]

On the entire original cap `|m|<=1/2592`,

\[
\frac{2591}{2592}I\le B_m<8I,\quad
\|A_{\rm can}\|\le3,\quad
\frac1{128}I\le S\le128I.
\tag{2}
\]

The last inequality follows directly from (1) and its triangular inverse:
each triangular factor has norm at most four, and either middle factor
has norm below eight. No Fock-space condition number is used.

All distances below are the shortest-path distance on the original
periodic spatial lattice. A link distance uses its two endpoints.
The fixed spatial decay exponent in this calculation is `2^{-20}`.
It does not depend on the side length, mass, gauge field or coupling.

## 2. Uniform analytic functional calculus with weighted coordinates

For any real function of sites with nearest-neighbor differences at most
one, conjugate the one-particle matrices by the diagonal weights
`exp(2^{-20} times that function)`. Both signs of the function are
allowed. Every nearest-neighbor shift changes in operator norm by at
most `exp(2^{-20})-1<=2^{-19}`. Hence each of `B_m` and `A_can`
changes by at most `6 times 2^{-20}`. The conjugated `B_m` remains
invertible, its inverse has norm at most two, and its inverse changes by
at most `24 times 2^{-20}`. The same assertions apply to the transposed
inverse with the opposite weight.

The conjugated triangular factors have norm at most five and their
differences have norm at most `6 times 2^{-20}`. The conjugated middle
factor has norm at most nine and its difference has norm at most
`24 times 2^{-20}`. Telescoping (1) gives

\[
\|S_{\rm weighted}-S\|
\le(6\cdot9\cdot5+4\cdot24\cdot5+4\cdot8\cdot6)2^{-20}
=942\,2^{-20}<2^{-10}.
\tag{3}
\]

Use the positively oriented rectangle with vertical sides
`Re(z)=1/256` and `Re(z)=129` and horizontal sides
`Im(z)=+1/256,-1/256`. Its length is less than 259. Its distance
from the original spectrum is at least `1/256`. The original resolvent
has norm at most 256, and (3) plus its convergent resolvent Neumann
series bounds either weighted resolvent by 512 on this whole rectangle.
The principal branches of `z^{1/2}`, `z^{-1/2}` and `log z` are analytic
there, and their absolute values are less than 64. Their contour
integrals therefore give, for each of these three functions,

\[
\|f(S)_{xy}\|\le2^{21}\exp[-2^{-20}\operatorname{dist}(x,y)].
\tag{4}
\]

Here a block retains all twelve annihilation/creation coordinates at a
site. Formula (4) follows by choosing the weight function to be the
distance from `y`; the bound on its weighted operator norm implies the
displayed block bound. Periodic shortest-path distance has the required
Lipschitz property. This argument uses a contour for an analytic matrix
function, with no restricted spectral or occupation subspace.

## 3. Original link derivatives and their spatial anchors

An original left or right generator derivative at one link changes
`B_m` or `A_can` only on the two endpoint sites, with operator norm at
most four. Two such derivatives have norm at most sixteen on that
endpoint block; they vanish on these nearest-neighbor matrices if the
underlying links are distinct. These bounds include both hopping
orientations and any two of the three original adjoint generators.

Differentiate `B_m^{-1}` literally as

\[
D_e B_m^{-1}=-B_m^{-1}(D_eB_m)B_m^{-1},
\]

\[
\begin{aligned}
D_fD_eB_m^{-1}={}&
B_m^{-1}(D_fB_m)B_m^{-1}(D_eB_m)B_m^{-1}\\
&+B_m^{-1}(D_eB_m)B_m^{-1}(D_fB_m)B_m^{-1}
-B_m^{-1}(D_fD_eB_m)B_m^{-1}.
\end{aligned}
\tag{5}
\]

The order is retained even when both derivatives act on the same link.
The analogous transposed expressions follow by transposition.

With weights growing away from the two endpoints of `e`, the matrix
`D_eS` is bounded with a weight on **both** sides. Differentiate the
three factors in (1): the first and last terms each cost at most
`4*9*5=180`; the middle term costs at most `5*16*5=400`.
Thus its doubly weighted operator norm is at most `760<1024`.
Differentiating the analytic contour integral gives

\[
D_ef(S)=\frac1{2\pi i}\int f(z)
(z-S)^{-1}(D_eS)(z-S)^{-1}\,dz.
\tag{6}
\]

The original factors to the left and right of the local derivative in
(6) have the two opposite weighted resolvent bounds. Consequently

\[
\|(D_ef(S))_{xy}\|
\le2^{43}\exp[-2^{-20}
(\operatorname{dist}(x,e)+\operatorname{dist}(y,e))].
\tag{7}
\]

To check the volume independence at second order, differentiate (6).
The two terms with differentiated resolvent have the two orders

\[
(z-S)^{-1}(D_eS)(z-S)^{-1}(D_fS)(z-S)^{-1},
\quad e\leftrightarrow f,
\tag{8}
\]

and the remaining term contains `(z-S)^{-1}(D_fD_eS)(z-S)^{-1}`.
In (5) and in the product rule for (1), each term has a local endpoint
factor at `e` and a local endpoint factor at `f`, connected by the
same exponentially decaying inverse or analytic resolvent. If the links
coincide the second derivative is itself local at that link. There are
at most 64 such product terms, including both resolvent orders in (8).
Every weighted triangular or inverse
factor has norm at most 45; every local first or second derivative has
norm at most 16. The contour factor is at most `259*64`, and there
are at most three resolvents of norm 512. These bounds give the
conservative uniform block estimate

\[
\begin{aligned}
\|(D_fD_ef(S))_{xy}\|\le2^{100}\big[&
e^{-2^{-20}[\operatorname{dist}(x,e)+\operatorname{dist}(e,f)+\operatorname{dist}(y,f)]}\\
&+e^{-2^{-20}[\operatorname{dist}(x,f)+\operatorname{dist}(e,f)+\operatorname{dist}(y,e)]}\big].
\end{aligned}
\tag{9}
\]

For clarity, the off-diagonal estimate between the two endpoint spaces
uses the weighted operator bound directly:
`||1_e R 1_f||<=512 exp(-2^{-20}dist(e,f))`; the endpoint indicators
here only describe finite matrix supports. They do not restrict a field
or state integral. All remaining one-particle entries are summed.

The sum of `exp(-eta distance)` over a three-dimensional periodic
lattice is at most its sum over the infinite lattice, namely

\[
\left(\frac{1+e^{-\eta}}{1-e^{-\eta}}\right)^3\le(4/\eta)^3,
\qquad0<\eta\le1.
\tag{10}
\]

Equations (4), (7), (9), (10) therefore imply summable spatial decay
for the full rows and for their first two original link derivatives,
uniformly in volume. For example each fixed derivative of a row has
a summable coefficient bound anchored at the differentiated link,
and the sum over all second derivative links is bounded independently
of volume for a fixed original row.

## 4. Gaussian connection and the complete electric coefficient

Keep the original normalized odd coherent row `B`, the positive
half-density `M=(vF_m^{can})^{1/2}`, and the original anti-Hermitian
link derivative `D`. The full electric primitive is exactly

\[
\frac1\beta M^{-1}\{D,MBM\}M^{-1}.
\tag{11}
\]

For the following identity `M^{-1}(D M)` denotes a coefficient
multiplier; it does not differentiate its following vector. Its
Hermitian and anti-Hermitian parts, respectively, give

\[
\begin{aligned}
M^{-1}\{D,MBM\}M^{-1}
={}&2BD+(D B)+M^{-1}(D M)B-B(D M)M^{-1}\\
={}&\left\{B,D+\frac{M^{-1}(D M)-(D M)M^{-1}}2\right\}\\
&+\left[\frac{M^{-1}(D M)+(D M)M^{-1}}2,B\right].
\end{aligned}
\tag{12}
\]

In particular, the scalar `D log(v)/2` cancels exactly from the first
line. It is zero in the anti-Hermitian part and commutes with `B` in
the last line. This cancellation keeps the full density contacts;
it is not an omission of the Wilson gauge force from a Ward identity.

The annihilation and creation coefficient rows of `B` are the original
rows of `S^{-1/2}` or their coherent adjoints. The commutator action of
`F^{-1/2}(D_e F^{1/2})` on the complete Nambu column has matrix

\[
(D_e S^{1/2})S^{-1/2},
\tag{13}
\]

as follows by differentiating `F^{1/2} c F^{-1/2}=S^{1/2}c` and
retaining the order of the two factors. The adjoint connection has
the reversed matrix product. A scalar Gaussian normalization adds
only a scalar coefficient; it cancels from the anti-Hermitian part
and from the commutator in (12). Thus these two parts are completely
controlled by (13) and its reverse order, up to the scalar just
shown to cancel.

The conversion from the one-particle action to a quadratic Fock
coefficient has no hidden mode-count constant. In the original
annihilation-then-creation ordering, the trace-zero part with action
matrix (13) is exactly

\[
-\frac12\begin{pmatrix}c^T&c^\dagger\end{pmatrix}
\begin{pmatrix}0&I\\I&0\end{pmatrix}
\big[(D_eS^{1/2})S^{-1/2}\big]
\begin{pmatrix}c\\(c^\dagger)^T\end{pmatrix}.
\tag{13a}
\]

The canonical anticommutation relations verify its commutator with
every original annihilation and creation generator. Its normalized
Fock trace is zero, since the quadratic coefficient is antisymmetric
and the anticommutator matrix is symmetric. Every canonical generator
has norm one. Thus its operator norm is at most one half the sum of
absolute values of **all** matrix entries of (13), which the anchored
estimates and (10) bound independently of the number of sites.

Products of the anchored estimates (4), (7), (9) show that the quadratic
fermion coefficients of this connection have summable exponential
decay away from the original differentiated link. A factor of two
loss in the exponent absorbs each spatial convolution by (10).
Its first derivative at a second link has, in addition, summable
decay between the two links. These are estimates of **all** Nambu
entries, including pairing blocks.

The commutator of its Hermitian quadratic part with `B` is linear in
the original CAR generators. The anticommutator of its anti-Hermitian
quadratic part with `B` has degrees one and three. Each coefficient
has the same summable locality after a fixed further exponent loss.
Consequently (12) has its complete linear-CAR first-order coefficient,
all cubic density contacts, and a uniformly summable local
coefficient expansion. More precisely, the estimates control the first
two link derivatives of each principal linear row, the first derivative
of the quadratic Gaussian connection, and every undifferentiated
lower coefficient of degrees one and three. These are the coefficients
needed in the companion odd differential norm expansion.

No smallness of the integrated signed Ward remainder follows from
coefficient locality alone. Its intended use is a separate CAR
anticommutator estimate for the full electric thermal column.

## 5. The scalar part of the thermal Gaussian connection

The scalar connection cancels in the electric primitive (12), but a
separate bound on the bare gauge derivatives of a thermal vector also
uses the complete connection `(D_e M)M^{-1}`. Its scalar part must then
be retained. Use the trace-zero convention for quadratic CAR operators:
the scalar coefficient of an even quadratic operator is its trace over
the **entire** finite Fock space, divided by the Fock dimension.

Let `q=6N^3`, the original number of complex modes. In the inherited
factorization

\[
F_m^{\rm can}=E\det B_m\,\Gamma(B_m^{-1})E^\dagger,
\qquad E=e^{-c^TA_{\rm can}c/2},
\]

the nilpotent pairing factors have determinant one. The determinant of
the complete exterior second quantization is

\[
\det_{\rm Fock}\Gamma(B_m^{-1})
=(\det B_m)^{-2^{q-1}}.
\]

Each one-particle eigenvalue appears in exactly `2^{q-1}` of the
`2^q` exterior-basis eigenvalues. Therefore

\[
\frac1{2^q}\operatorname{Tr}_{\rm Fock}\log F_m^{\rm can}
=\frac12\operatorname{tr}\log B_m.
\tag{14}
\]

Differentiating the determinant, not an assumed commuting logarithm,
gives

\[
\begin{aligned}
\frac1{2^q}\operatorname{Tr}_{\rm Fock}
\left[(F_m^{\rm can})^{-1/2}D_e(F_m^{\rm can})^{1/2}\right]
&=\frac14\operatorname{tr}(B_m^{-1}D_eB_m),\\
\left|\frac14\operatorname{tr}(B_m^{-1}D_eB_m)\right|&\le24.
\end{aligned}
\tag{15}
\]

For the last inequality `D_eB_m` is supported on two sites, hence has
rank at most twelve on the original six-mode one-particle space. Its
norm is at most four and `||B_m^{-1}||<=2`, so the trace absolute
value is at most `12*4*2`. The value in (15) is real because `B_m`
and its real gauge derivative are Hermitian. Thus its anti-Hermitian
scalar part is zero, while its Hermitian scalar part commutes with
every odd row in (12).

For `M=(vF_m^{can})^{1/2}`, add the original real scalar
`D_e log(v)/2`. A spatial link belongs to four elementary spatial
plaquettes, and the derivative of each fundamental half-trace has
absolute value at most one half. Thus this additional scalar has
absolute value at most `beta` for an elementary spatial-link
generator. The sum of two original endpoint derivatives costs at most
twice this value. The trace-zero quadratic remainder is bounded by
the summable coefficient estimate following (13). Accordingly the
**whole** fermion connection has a volume-independent norm bound,
and the whole gauge-plus-fermion connection has a bound of the form
`C+beta` for each elementary derivative, with a fixed `C` independent
of all original fields and the mass cap.

This scalar calculation is used only when bounding the original
thermal derivative energy. It neither changes the normalized source
map nor replaces the signed original partition.
