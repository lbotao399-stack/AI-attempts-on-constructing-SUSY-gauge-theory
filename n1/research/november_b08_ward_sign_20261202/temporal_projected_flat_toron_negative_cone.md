# A negative Ward cone after the full temporal holonomy projection

Task `cliff40-16`, B08.3.3, Wilson–Majorana; Issue #150 and PR #292.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro,
`/root/uniform_lower_face`. This is a new estimate for the complete
Gaussian normal theory at the original flat saddles. It is not yet the
negative sign of the unrestricted interacting gauge integral.

Section 8 proves a second, all-period result: for every `3|N`, `N>=36`,
the same entire projected toron family has
`P<=-(1/105) N^(-8) 2^(-2N/3)` and normalized smaller singular value
greater than `2^(-69)`. The stronger `1/4` margin below applies to
`N>=4096`. The twenty remaining small periods in the all-period proof
are enclosed over complete momentum cells by exact integer interval
arithmetic, without sampling a holonomy or performing quadrature.

## 1. Statement, exact sources, and normalization

Retain the original spatially periodic gauge fields, temporally
antiperiodic Majorana field, all four spinor outputs, complete four-leaf
clovers, and every spatial momentum. Use

\[
m=-\frac12,\qquad 3\mid N,\qquad N\ge4096,\qquad t=N/3.
\tag{1}
\]

Fix any noncentral spatial adjoint holonomy
`(theta_1,theta_2,theta_3)` in the original angle cube. Integrate the
temporal holonomy over its complete circle with the **original flat
Gaussian vacuum density**. Average each of the six original rows before
forming the two independent products in the Ward numerator.

The normalization is common to every source. In the flat finite-part
donor's notation the row of any original insertion `O` is

\[
\frac{\displaystyle\int_{-\pi}^{\pi}
  W_N(\theta)B_O(\theta,-1/2)\,d\theta_0}
 {\displaystyle\int_{-\pi}^{\pi}
  W_N(\theta)p_{-1/2}(U(\theta))\,d\theta_0}.
\]

Both integrals are finite in each noncentral spatial sector, and the
denominator is strictly positive. The exact temporal products below
are the residual **total Cartan-charge-zero** projection of this full
normal theory. This is not an assertion that a chosen flat background
implements the unrestricted interacting Gauss law.

In the donor's existing common comparison units the resulting rows satisfy

\[
p_+>0,\qquad p_->0,
\]

\[
\boxed{
\det\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}<0,
\qquad
\sigma_{\min}\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}>\frac14.}
\tag{2}
\]

The bounds are uniform over the noncentral spatial holonomies. They are
also retained by every finite positive mixture of these spatial sectors
with the same mixing measure for all six rows, divided by that measure's
total mass. This is the probability measure induced by the full positive
Gaussian vacuum normalization. Thus the two histories remain separately
integrated before their determinant is formed.

The stronger `1/4` margin is not claimed for `36<=N<4096`. At the
central spatial holonomy, the standalone normal-Gaussian temporal
vacuum integral is divergent; it is not assigned a fictitious finite
value. Section 7 states precisely the limiting and original compact
central conclusions.

The formulas and conventions are the following immutable inputs.

1. PR268 `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`,
   `majorana_elimination/holonomy_ward_response.md`, blob
   `baafd1f50125f471e0d3fec0c660d4e91d236751`, and its complete row
   implementation `holonomy_ward_rows.cpp`, blob
   `8dcc9c3ecffc64db721528822dbaedc1573cffa9`.
2. At the same commit,
   `n1/research/stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md`,
   blob `55464c02b7d48d06a978a21a3c6223683e9952aa`, equations (2)–(7).
   These give the original flat measure, complete Gaussian clover,
   full oriented Pfaffian and exact temporal products.
3. PR292 `2c176c5f0366f673052eabea30a6cc0397d39f59`,
   `wide_negative_thermal_comparator.md`, equations (7)–(14), and
   `compact_negative_thermal.md`, equations (3)–(6). The former's
   `E,B,C,A,x,w,omega,E_f,p_sigma,Q_sigma` and its common comparison units
   are used here. No new field or source normalization is introduced.

The first two paths in item 1 are under
`n1/research/openai_november_reproduction_20261201/`.
The paths in item 3 are under
`n1/research/november_b08_ward_sign_20261202/`.

The residue formulas extend to (1): their required `A>0` follows from
`A=1/2+w`, and the full flat Wilson singular gap is at least `1/2` by
the identity in the compact source. Consequently the flat Pfaffian is
strictly positive throughout the full holonomy cube. This use of exact
residues does not extend a small-mass asymptotic estimate beyond its
proved interval.

## 2. The full temporal integral gives nonnegative arc weights

Use the original adjoint temporal angle and put `z=exp(i theta_0)`, as in
the response source. At fixed spatial holonomy, the part of the exact
flat gauge-vacuum product that depends on `z` is proportional to

\[
\prod_{k\ {\rm charged\ spatial\ modes}}
\frac{(1+z e^{-NE_{\rm f}(k)})^2
      (1+z^{-1}e^{-NE_{\rm f}(k)})^2}
     {(1-z e^{-N\omega(k)})^2
      (1-z^{-1}e^{-N\omega(k)})^2}.
\tag{3}
\]

The omitted factor is strictly positive and independent of `theta_0`.
Equation (3) is exactly the charged-color product from the donor's
gauge and Majorana temporal determinants. In particular its squared
fermion factors are retained. The neutral color is independent of this
angle.

For each charged spatial mode the four original arc multipliers are

\[
\begin{array}{c|cc}
 &\text{fermion forward}&\text{fermion reverse}\\\hline
\text{photon forward}&
\dfrac1{(1-z^{-1}e^{-N\omega})(1+z e^{-NE_{\rm f}})}&
\dfrac{z^{-1}}{(1-z^{-1}e^{-N\omega})(1+z^{-1}e^{-NE_{\rm f}})}\\[6pt]
\text{photon reverse}&
\dfrac{z}{(1-z e^{-N\omega})(1+z e^{-NE_{\rm f}})}&
\dfrac1{(1-z e^{-N\omega})(1+z^{-1}e^{-NE_{\rm f}})}.
\end{array}
\tag{4}
\]

Multiplying (3) by any entry of (4) removes precisely one factor from
one of the squared fermion polynomials, adds one geometric gauge factor,
and possibly multiplies by `z` or `z^(-1)`. The resulting Laurent
expansion has nonnegative real coefficients. Because all spatial
charged momenta are nonzero in a noncentral spatial sector, every
`exp(-N omega)` is strictly below one. The expansions converge absolutely
on the unit circle, so the complete temporal integral selects their
constant coefficient. The normalized integrated weight of each arc is
therefore nonnegative.

Both the vacuum (3) and its normalization are invariant under
`z -> z^(-1)`. Thus the integrated forward-forward and reverse-reverse
weights are equal. The two opposite-direction integrated weights are
equal as well. These equalities concern the complete projected weight,
not an assignment of positivity to a fixed temporal holonomy.

On modes with `omega>=1/20`, all four normalized weights have upper bound
four: their absolute values before integration are bounded by

\[
\frac1{(1-e^{-N\omega})(1-e^{-NE_{\rm f}})}\le4.
\tag{5}
\]

Here `N>=36`, `E_f>=log 2`, and `N omega>=36/20` suffice. The neutral
arc factors obey the same bound. The charged colors have the same real
rows after momentum reflection and conjugation, so their original color
weights are `2/3` and the neutral weight is `1/3`.

## 3. A mode cone for all low momenta, independently of the twist

Write `y_i=1-cos k_i`, `w=sum_i y_i`, `A=1/2+w`, and retain the original
exact coefficients

\[
E=(2+w)\sum_i(1-y_i/2)(w-y_i),\qquad
B=2\sum_{i<j}(1-y_i/2)(1-y_j/2)(y_i+y_j),
\]

\[
C=B\frac{\sinh\omega}{\sinh E_{\rm f}},\qquad
x=\frac{A-\cosh E_{\rm f}}{\sinh E_{\rm f}},\qquad
\cosh\omega=1+w.
\tag{6}
\]

The Wilson identities give at every spatial momentum

\[
E_{\rm f}\ge\log2,\qquad
0\le E_{\rm f}-\log2\le\frac23w,\qquad
\sinh E_{\rm f}\ge\frac34,\qquad |x|\le1.
\tag{7}
\]

For `0<omega<=1/20`, one has `0<w<=1/400`. The following exact bounds
will be deliberately weakened to convenient rationals:

\[
\frac{399}{100}w\le E,B\le\frac{401}{100}w,\qquad
0\le1+x\le\frac1{100},\qquad 0\le C\le\frac{B}{14}.
\tag{8}
\]

For the first bounds use

\[
4w(1-w)\le B\le4w,
\qquad
4w(1-w^2/4)\le E\le4w(1+w/2).
\]

The spin identity is
`(A-cosh E_f)^2+sum_i sin^2 k_i=sinh^2 E_f`. In this low region its scalar
numerator is negative. Hence

\[
0\le1+x
\le\frac{\sum_i\sin^2k_i}{\sinh^2E_{\rm f}}
\le\frac{32w}{9}\le\frac2{225}<\frac1{100}.
\]

Also `sinh(1/20)<=120/2399<3/56`, giving `C/B<1/14`.
The estimate `w<=omega^2` on this interval follows, for example, from
the geometric majorant for the even power series of `cosh`.

For a forward fermion, the original full and electric coefficients of
one photon orientation are

\[
\begin{array}{c|cc}
 &\text{full}&\text{electric}\\\hline
+&E(1-x)+B(1+x)\mathbin{\pm}2C&E(1-x)\mathbin{\pm}C\\
-&E(1+x)+B(1-x)\mathbin{\pm}2C&E(1+x)\mathbin{\pm}C.
\end{array}
\tag{9}
\]

The same sign in a row is its photon orientation. Each full entry lies
between `7w` and `9w`. For example its lower bound is at least
`(199/100)(399/100)w-(2/14)(401/100)w>7w`, while its upper bound is at most
`(2+1/100)(401/100)w+(2/14)(401/100)w<9w`.
The absolute difference between the electric and full entry in the `+`
row, and the absolute electric entry in the `-` row, are each at most

\[
\frac{401}{100}\left(\frac1{100}+\frac1{14}\right)w
<\frac w3.
\]

Consequently their ratios to their respective positive full entry obey

\[
\left|\frac{\text{electric coefficient}}{\text{full coefficient}}-1\right|
<\frac1{21}\quad(+),
\qquad
\left|\frac{\text{electric coefficient}}{\text{full coefficient}}\right|
<\frac1{21}\quad(-).
\tag{10}
\]

The centered derivative multiplier of either forward-fermion term is
`-sinh(E_f+-omega)`. Throughout this low region,

\[
\left|\sinh(E_{\rm f}\mathbin{\pm}\omega)-\frac34\right|<\frac7{100}.
\tag{11}
\]

For a direct rational proof, `0<=E_f-log2<=1/600` and `omega<=1/20`.
The upper displacement is at most `31/600`. Apply
`cosh u-1<=u^2` and `sinh u<=u/(1-u^2/6)` in the addition formula
`sinh(log2+u)=(3/4)cosh u+(5/4)sinh u`; their rational upper bound for
the difference is less than `7/100`. The lower displacement costs at
most `(5/4)sinh(1/20)<7/100`.

Every forward term has a nonnegative integrated arc weight and a
strictly positive full coefficient. Thus (10)–(11) pass to the sum of
all forward low modes separately in each temporal spin. The neutral
zero-spatial electric forward term also satisfies them, with exact
derivative `-3/4` and electric/full ratio one.

## 4. An original neutral mode gives a uniform denominator floor

Take the original neutral axial momentum `(2 pi/N,0,0)`. At the periods
in (1),

\[
\frac8{N^2}\le w=2\sin^2(\pi/N)\le\frac{32}{N^2},
\quad \omega\le\frac8N<\frac1{20},
\quad \sinh\omega\le\frac9N,\quad A\le1.
\]

The lower sine bound is `sin(pi/N)>=2/N`; the upper one uses `pi<4`.
The forward-forward neutral arc weight is at least `1/2`. Its full
coefficient is at least `7w` in either spin, and its original prefactor
is `N^(-3)/(4A sinh omega)`. Furthermore,

\[
t(\omega+E_{\rm f}-\log2)
\le\frac83+\frac{64}{3N}<4.
\]

Since `e<3`, the contribution of this single mode, including the
original neutral color weight `1/3`, is at least

\[
\frac13\frac{N^{-3}N}{36}\frac{56}{N^2}\frac12
\frac{2^{-t}}{81}
>\frac{2^{-t}}{512N^4}.
\tag{12}
\]

Equation (12) is a lower bound for each complete forward low-spin sum.
Every other mode remains in that sum or in the error bounds below; no
source sector or mode has been removed from the final reading.

## 5. Retain both reverse arcs and the entire high-momentum complement

For a low mode, pair a reverse-fermion term with the opposite photon
orientation and a forward fermion. Section 2 makes their integrated
arc weights exactly equal. Their full source coefficients exchange the
two temporal spins. Their exponential ratio is at most

\[
e^{-t(E_{\rm f}-\omega)}\le e^{-N/5},
\tag{13}
\]

because `log2>2/3` and `omega<=1/20`. Equations (9)–(11) bound each
reverse full, differentiated full, and differentiated electric entry
by twice `exp(-N/5)` times the same-spin forward low sum.

The neutral zero mode has its exact original reverse entry
`6*2^(-2t)/(N^4(1+2^(-N)))`, with derivative multiplier `+3/4`.
By (12), its cost relative to either forward low-spin floor is at most
`3072*2^(-N/3)`. Hence for every row entry the entire reverse cost,
including that zero mode, is less than

\[
\left(2e^{-N/5}+3072\,2^{-N/3}\right)
\bigl(\text{same-spin forward low norm}\bigr)
<\frac1{1024}\bigl(\text{same-spin forward low norm}\bigr).
\tag{14}
\]

For the remaining modes `omega>=1/20`, use the following global bounds
from the exact symbols, without assumptions on the spatial twist:

\[
A\ge\frac12,\quad E\le96,\quad B\le24,\quad C\le224,
\quad |x|\le1,
\quad E_{\rm f}<\log16,\quad\omega<\log14.
\]

In particular a full source coefficient has modulus at most `688`, an
electric coefficient at most `416`, the prefactor without `N^(-3)`
is at most ten, and each centered derivative multiplier has modulus
less than `112`. To check the energy upper bound, write
`cosh E_f=A/2+(1+sum_i sin^2 k_i)/(2A)`. For `1/2<=A<=13/2` its upper
bound `A/2+2/A` is at most `17/4`, which is smaller than
`cosh(log16)`. The gauge bound follows from `cosh omega<=7`.

Use (5), all four original arcs, all `N^3` spatial modes, the common
factor `N^(-3)`, and both charged colors. Every high-mode row entry has
absolute value at most

\[
2^{24}\,2^{-t}e^{-N/60}.
\tag{15}
\]

Indeed `4*4*10*688*112=12328960<2^24`; the differentiated electric and
undifferentiated rows have smaller constants. All four exponential
weights are at most `exp[-t(E_f+omega)]`. The color weights sum to one.
Dividing (15) by (12) gives

\[
2^{33}N^4e^{-N/60}<\frac1{1024},\qquad N\ge4096.
\tag{16}
\]

For a fully explicit verification, `N^4 exp(-N/60)` decreases for
`N>=4096`. At `N=4096=2^12`, use
`e>8/3>2^(4/3)` to get
`2^33 N^4 exp(-N/60)<2^(81-4096/45)<2^(-10)`.
Equations (14) and (16) show that the change in each of the three
entries of a spin row, from its forward low part to its complete row,
is less than `1/512` times that spin's forward low norm.

## 6. Complete normalized matrix and the strict sign

The full norms are at least `511/512` times their positive forward
low norms. For a normalized differentiated entry, changing numerator
and denominator therefore changes the ratio by less than

\[
\frac{2}{511}<\frac1{250}.
\tag{17}
\]

Both forward normalized differentiated entries have absolute value
below one, by (10)–(11), which justifies the numerator constant two in
(17). Combining all bounds gives the following entrywise distances
from the displayed limiting matrix:

\[
\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}
\quad\text{differs from}\quad
\begin{pmatrix}-3/4&-3/4\\-3/4&0\end{pmatrix}
\quad\text{by less than}\quad
\begin{pmatrix}3/40&3/25\\3/40&1/20\end{pmatrix}
\tag{18}
\]

in the corresponding absolute entries. Its Frobenius distance is
strictly smaller than `1/5`, because

\[
2\left(\frac3{40}\right)^2+
 \left(\frac3{25}\right)^2+
 \left(\frac1{20}\right)^2
=\frac{563}{20000}<\frac1{25}.
\]

The smaller singular value of the limiting matrix equals
`(3/8)(sqrt(5)-1)>9/20`, since `sqrt(5)>11/5`. Consequently the complete
matrix has smaller singular value strictly greater than

\[
\frac9{20}-\frac15=\frac14.
\]

The entire straight segment between the two matrices is invertible
by the same singular-value estimate. Its determinant has the sign of
the limiting determinant, `-9/16`. This proves (2).

The entry inequalities (18) are preserved by any positive mixture of
the spatial sectors: for each spin, its normalized row is the convex
average with weight equal to that sector's positive `p_sigma` times the
original common mixing weight. Thus no determinant is averaged
fieldwise. The original two independently integrated products have
strictly negative numerator `P=2 p_+ p_- det(matrix)`.

## 7. Central degenerations and scope of the result

For fixed `N`, the temporally normalized rows have uniform bounds as
the spatial holonomy approaches the center. In a charged mode with
`omega<=1/20`, its full coefficient is at most `9w` and

\[
\frac{w}{\sinh\omega(1-e^{-N\omega})}
\le \omega\left(1+\frac1{N\omega}\right)
=\omega+\frac1N.
\]

The bound uses `w<=omega^2`, `sinh omega>=omega`, and
`1/(1-e^{-u})<=1+1/u`. The fermion factors are bounded by two. High
modes already have the uniform bound (15). Therefore the rows are
bounded at every fixed period, while (12) and (14)–(16) keep their
norms bounded below. Every convergent subsequence of the normalized
rows at the central spatial limit retains the quantitative cone (18)
with non-strict endpoint bounds; its Frobenius radius remains strictly
below `1/5`, so the same strict conclusions (2) survive.

This does not assert a unique value for the divergent standalone
Gaussian integral at exactly central spatial holonomy. In the original
compact theory its central rank-one cone is resolved by the quartic
constant-link action. Its complete central source formula is already
proved in `compact_negative_thermal.md`: the forward zero-mode weights
are `2p_+(0)/3` in the `+` full and electric rows and `p_+(0)/3` in the
`-` full row, with zero `-` electric weight. These forward terms satisfy
the limiting matrix exactly. Their reverse companions have the same
`2^(-N/3)` suppression. The unchanged nonzero modes obey the bounds
above. Thus the original compact central completion also satisfies
(2) for (1), consistently with its stronger already-proved all-period
result.

The uniform assertion is new for the **temporally projected entire
noncentral spatial-toron family**. It retains all normal-Gaussian
momenta, complete Majorana vacuum weights, both thermal arcs, the
electric contact prescription and every original source term.

It does not bound the nonlinear gauge-fluctuation error on
`beta_N=4 log N`, does not assign a sign to the subtracted finite-part
coefficient alone, and does not close B08.3.3. In particular, positive
mixtures with a spatial cutoff retain (2), but a finite-part subtraction
is not itself a positive mixture. The actual full-measure relative
comparison remains to be proved.

## 8. A strictly negative uniform margin for every admitted period

### 8.1 Ordered projected weights preserve all three folded signs

In addition to positivity, the integrated same-direction arc weight
is at least the opposite-direction arc weight. Their difference is
the temporal integral of the positive vacuum (3), divided by its
positive integral, times

\[
\frac{(1+e^{-N\omega})(1-e^{-NE_{\rm f}})
                 (1-\cos\theta_0)}
 {|1-e^{-N\omega}e^{i\theta_0}|^2
  |1+e^{-NE_{\rm f}}e^{i\theta_0}|^2}\ge0.
\tag{19}
\]

To verify this, subtract the forward-forward and reverse-photon,
forward-fermion entries of (4). Before taking real parts the result is
`(1+exp(-N omega))(1-z)` divided by the gauge squared modulus and
`1+z exp(-N E_f)`. Multiplication by the conjugate fermion factor gives
exactly (19).

Fold the four original orientations as in equations (10)–(11) of the
wide-negative comparator, now with their integrated weights included
inside each of the three sums `u_e,v_e,u_o`. In these folded sums the
nonzero-mode prefactor is `N^(-3)/(4A sinh omega)`; the original photon
and fermion winding divisors are precisely the integrated weights
inside the sums, so they are not counted a second time. Include the
original neutral and charged color weights `1/3` and `2/3` in each
spatial sum. The same-direction pair
and the opposite-direction pair have respective arguments
`E_f+omega` and `E_f-omega`, with the common factor
`2 exp[-N(E_f+omega)/2]`. For `u_e` their remaining expressions are
the weighted sum of `sinh v sinh[(N/2-t)v]`; for `v_e` their weighted
difference; for `u_o` the weighted sum of
`sinh v cosh[(N/2-t)v]`. The first function is even and strictly
increasing in `|v|`; the second is odd and strictly increasing.
Since `E_f+omega>|E_f-omega|` and the same-direction weight is at
least the nonnegative opposite-direction weight, all three folded
expressions are nonnegative. They are strict in the unchanged neutral
axial modes used below.

The complete source identity therefore remains

\[
P=4(A_B L_E+A_E L_B),
\tag{20}
\]

with `A_E,A_B>=0`; only modes with `x>0` can give a positive contribution
to `L_E` or `L_B`. This folding is performed on every individual
already-integrated source row. Its two products are still products of
independent histories.

### 8.2 The six neutral axial lower bounds already hold at N=36

The proof of equations (15)–(19) in the wide-negative comparator
extends to every `N>=36` without changing its constants. Indeed

\[
\frac8{N^2}\le w\le\frac{20}{N^2}<\frac1{20},\qquad -x\ge\frac23,
\]

\[
t(E_{\rm f}-\log2+\omega)
\le\frac{40}{9N}+\frac{2\pi}{3}<\frac94,
\qquad
(N/2-t)(E_{\rm f}-\omega)>1.
\tag{21}
\]

For the second strict estimate one may use `log2>2/3`, `pi<4` and
`N>=36`; the left side is at least `N/9-4/3>=8/3`.
The first estimate uses `pi<22/7`. The original denominator bound
`a(k)>=N^(-3)/(7 sqrt(w))` is valid on `w<=1/20`, since
`4A sqrt(2+w)(1+exp(-N E_f))(1-exp(-N omega))<7`.
The same forward term and the same `tanh(1)>1/2` argument consequently
give the original six-mode bounds, multiplied only by the neutral
color weight `1/3`:

\[
A_E,A_B\ge\frac1{30}N^{-4}2^{-t},\qquad
\left. L_E,L_B\right|_{\text{six neutral axial modes}}
\le-\frac3{35}N^{-4}2^{-t}.
\tag{22}
\]

All complete-current coefficients are nonnegative mode by mode after
temporal projection. The exact clover identity used by the donor is

\[
C^2\le EB(1-x^2),
\]

which gives nonnegativity of every full coefficient in all four
orientations. Thus the same neutral modes give
`p_+,p_->(1/6)N^(-4)2^(-t)`; no negatively weighted omitted mode can
invalidate this particular lower bound.

### 8.3 Complete positive-x complement, including every spatial twist

For `N>=96`, the donor's global bound applies uniformly to a shifted
spatial grid as well. Namely `x>0` implies `A>5/4`, `w>3/4`, and
`omega>1`. The projected arc weights are at most four, and
`4/(4A sinh omega)<1`. On the entire cube, `E<=96`, `B<=24`, and
`E_f+omega<log126`, so every centered multiplier has modulus below
63. All four arc exponentials are at most `2^(-t)exp(-t)`.
Consequently the whole positive contribution to either folded `L`
is at most

\[
24192\,2^{-t}e^{-N/3}
<\frac1{20}N^{-4}2^{-t},\qquad N\ge96.
\tag{23}
\]

The strict scalar inequality at 96 is an exact positive Taylor lower
bound for `exp(32)`; its continuation follows from monotonicity of
`N^4 exp(-N/3)` for `N>=96`.

For each of the twenty periods `36,39,...,93`, the accompanying
`verify_toron_positive_complement.py` encloses the **entire** spatial
holonomy cube. For a centered absolute integer label `n`, its
`y=1-cos k` lies in

\[
\left[
1-\cos\frac{\max(0,2n-1)\pi}{N},\quad
1-\cos\frac{\min(N,2n+1)\pi}{N}
\right].
\tag{24}
\]

The usual multiplicities one or two reconstruct all `N` original
momenta on each axis, also for odd periods. Permutations reduce the
calculation without discarding any ordered triple. These product
cells contain every possible common spatial twist; their independent
enclosure is an upper bound, not a replacement of the gauge law.

For `x>0`, the exact scalar-pole identity forces `w>9/10`: otherwise
`2A(A-cosh E_f)<=2w^2-w-3/4<0`. It also forces `E_f<omega`, since
`2A(cosh E_f-cosh omega)=1/4-w^2-sum_i y_i^2<0` there.
The opposite-direction term in `u_o` is therefore nonpositive and
may be discarded when taking an upper bound. The remaining positive
mode is bounded by

\[
\frac{N^{-3}\max(x,0)\max(E,B)}{8A\sinh\omega}
\frac{e^{-(t-1)(E_{\rm f}+\omega)}
       (1+e^{-t(E_{\rm f}+\omega)})}
 {(1-e^{-N\omega})(1-e^{-NE_{\rm f}})}.
\tag{25}
\]

This uses `sinh(E_f+omega)<exp(E_f+omega)/2` and the original
same-direction weight bound. The verifier bounds (25) from above in
each cell by outward dyadic integer arithmetic. It evaluates
`exp(E_f)` and `exp(omega)` as their exact algebraic expressions in
`cosh E_f` and `w`, using integer square-root bounds; their inverse
powers have integer exponents. It encloses pi by the Machin formula,
uses a polynomial cosine enclosure with explicit Taylor remainder,
and rounds every operation outward. No floating computation or
temporal quadrature enters this bound.

Every period passes the strict test that the sum of (25), divided by
`N^(-4)2^(-t)`, is below `1/20`. The largest certified value is at
`N=36` and is strictly below `755290/10^9`. The receipt lists every
exact dyadic upper endpoint and the complete spatial counts; their
total is 6,524,820 modes.

Combining (22)–(25) proves, for every `3|N`, `N>=36`,

\[
L_E,L_B\le-
\left(\frac3{35}-\frac1{20}\right)N^{-4}2^{-t}
=-\frac1{28}N^{-4}2^{-t},
\]

\[
\boxed{P\le-\frac1{105}N^{-8}2^{-2N/3}<0.}
\tag{26}
\]

### 8.4 An explicit all-period normalized singular floor

The global pointwise source estimate from the wide-negative donor
gives absolute full and mixed coefficient, after division by
`4A sinh omega`, at most `29 sqrt(w)`. At a centered fractional
momentum write the already used radial label as `r=|Nk/(2 pi)|`.
The original trigonometric bounds remain valid for fractional labels:

\[
w\ge8r^2/N^2,\quad\sqrt w<5r/N,\quad N\omega\ge2r.
\]

For the projected arc weights use
`2/(1-exp(-N omega))<=2+1/r`. All four orientations then give a bound

\[
1160(r+1/2)e^{-2r/3}N^{-4}2^{-t}
\tag{27}
\]

for either norm or the absolute undifferentiated mixed reading.
There are at most 27 fractional grid points with `max_i|r_i|<1`.
For every integer shell `q<=max_i|r_i|<q+1`, `q>=1`, there are at
most `6(2q+3)^2<=150q^2` points. In that shell
`r+1/2<(9/2)q` and `exp(-2r/3)<(3/5)^q`. Therefore its complete sum,
with the original electric zero mode included, is less than

\[
1160\left[27\frac52+
 150\frac92\sum_{q\ge1}q^3(3/5)^q\right]+6
=69080181<70000000<2^{27}.
\]

The centered multiplier is bounded by 63, so in the original units

\[
p_\sigma<2^{27}N^{-4}2^{-t},\qquad
|\partial p_\sigma|,|\partial Q_\sigma|
<2^{33}N^{-4}2^{-t}.
\tag{28}
\]

By (26), the determinant magnitude of the unnormalized derivative
matrix is at least `(1/210)N^(-8)2^(-2t)>2^(-8)N^(-8)2^(-2t)`.
Its Frobenius norm is at most `2^34 N^(-4)2^(-t)`. Dividing its two
rows by the positive norms in (28) gives

\[
\boxed{\sigma_{\min}\begin{pmatrix}
\partial p_+/p_+&\partial Q_+/p_+\\
\partial p_-/p_-&\partial Q_-/p_-
\end{pmatrix}>2^{-69},\qquad 3\mid N,\quad N\ge36.}
\tag{29}
\]

Equations (22), (26) and (28) are preserved by finite positive spatial
mixtures normalized by their total mass, with the same measure in every
row. Without this common normalization the raw rows acquire that total
mass and `P` its square; the normalized matrix is unchanged. The
fixed-period boundedness argument in Section 7 and the closed bounds
(22), (26), (28) imply that every central accumulation row retains
(29) for all `3|N`, `N>=36`: its determinant has magnitude at least
`(1/210)N^(-8)2^(-2t)`, its derivative matrix has Frobenius norm at most
`2^34 N^(-4)2^(-t)`, and both norms are at most `2^27 N^(-4)2^(-t)`.
The resulting lower bound `(1/210)2^(-61)>2^(-69)` is still strict.
This limiting assertion does not assign a finite value to the divergent
central Gaussian temporal vacuum integral.

The central compact completion has its favorable additional
magnetic and electric zero-mode contributions and satisfies the same
sign bounds; the stronger central theorem is already an imported
result. No claim about the nonlinear interacting complement is made.
