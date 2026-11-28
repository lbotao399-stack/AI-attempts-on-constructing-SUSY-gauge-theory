# Complete reference signs: a first-period obstruction and an explicit eventual threshold

28 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/physical_sign_4050`. Issue149, task `cliff40-15`,
original Wilson–Majorana B08.3. Exact input:
`a539cdbd386742764ec36ba1e963eb8bededdca7`.

**New statements for distinct review.** The complete original compact
weak-coupling reference has no Ward mass zero anywhere in the original
signed cap at `N=36`. Its two endpoint numerator signs are opposite
at every admitted `N>=9000`, with explicit margins below.
These are reference statements. The first has a fixed-period
small-positive-coupling corollary; neither yields the prescribed
simultaneous physical tuning theorem or a score award.

## 1. Original formula and exact scope

All notation in the analytic argument is the notation of the inherited
`all_period_reference_determinant.md`, sections2–6. In particular its
subscript0 means the complete limit at fixed period of each original
current amplitude divided by `g^2`. It is not a mass derivative.
Every original spatial mode, all four spinor positions, all clover
leaves, the three colors, the compact harmonic contribution, both
thermal images and the original source remain. The original products
are formed after separately summing the complete amplitudes.

The inherited exact formula, including the spatial zero mode, is

\[
\begin{aligned}
c_{1,0}&=-\sum p(E-B)a z,&
c_{2,0}&=\sum p[(E+B)x+2Br y],\\
T_{1,0}&=\sum p[Ex+Br y],&
T_{2,0}&=-\sum pEa z,\\
S_{1,0}&=-\sum p(E-B)x,&
S_{2,0}&=\sum p(E+B)a z.
\end{aligned}
\tag{1}
\]

Here the already defined undifferentiated traces `T_{i,0},S_{i,0}`
are evaluated before the original central difference. Write `D` only
with its inherited meaning in that proof: the central difference in
`h=N/2-t`, so the physical time difference is `-D`. The original
numerator is the complete double sum

\[
\begin{aligned}
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
={}&\sum_{i,j}p_i p_j a_i Dz_i
\bigl[(B_iE_j+E_iB_j)Dx_j\\
&\hspace{41mm}+(E_i+B_i)B_jr_jDy_j\bigr].
\end{aligned}
\tag{2}
\]

Every factor in the bracket is nonnegative. The only possibly signed
factor is `a_i`. The inherited theorem proves the exact original
reference determinant is strictly positive throughout the signed cap,
at every `3|N,N>=9`.

## 2. Entire-cap result at the first period

The integer-only directed interval calculation in
`certify_complete_n36_reference.py`, recorded in
`complete_n36_reference_certificate_256.json`, proves

\[
\boxed{
\mathfrak m_{36,0}(m)>\frac1{20000}
\quad\text{for every }-\frac1{2592}\le m\le\frac1{2592}.}
\tag{3}
\]

Both the determinant and the original numerator are strictly positive
in every box. This is an enclosure on a continuous interval, not a
test at finitely many mass points.

### 2.1 Exact interval cover and all momentum multiplicities

The256 closed mass boxes have endpoints

\[
-\frac1{2592}+\frac{2j}{2592\cdot256},
\qquad 0\le j\le256.
\tag{4}
\]

Adjacent endpoints are identical rational numbers. Their union is
the whole original cap. All intermediate evaluations enclose the
image of an entire box.

For each axis the complete36-point momentum grid is represented by
`j=0,...,18`, with multiplicity1 at0 and18 and multiplicity2 elsewhere.
The inherited scalar contraction in (1) is invariant under spatial
axis permutations and sign reversals: it depends on each axis through
`cos k_j`, `sin^2 k_j` and `cos^2(k_j/2)`. Thus identical scalar
summands are grouped with the exact permutation and sign multiplicity.
There are

\[
\binom{21}{3}=1330
\quad\text{classes},\qquad
\sum\text{multiplicities}=36^3=46656.
\tag{5}
\]

The zero class is evaluated separately by its complete compact formula.
Every other class is evaluated; there is no discarded momentum range.
The two thermal Fourier sums have already been performed exactly in
the inherited formula, retaining both images.

### 2.2 Rational evaluation without transcendental sampling

The cosine arguments are exactly `pi*j/18`. The code bounds pi by
the Machin identity

\[
\pi=16\arctan\frac15-4\arctan\frac1{239},
\tag{6}
\]

using72 terms of each alternating rational series and its signed next
term. After outward rounding to dyadic rationals,44 cosine-series terms
and the signed next term enclose each required cosine. Reflection about
`pi/2` treats the negative cosines;0,1 and−1 are exact.
The tails are justified by their decreasing absolute terms. No binary
floating-point number enters these operations.

Every hyperbolic square root cancels before interval evaluation. For
each nonzero mode, using exactly the original `b,omega_b,omega_f`,

\[
\begin{aligned}
p={}&\frac3{36^3b\,\sinh^2\omega_b}
\frac1{\sinh(18\omega_b)/\sinh\omega_b}
\frac1{\cosh(18\omega_f)},\\
x(h)={}&\cosh(h\omega_b)\cosh(h\omega_f),\\
a z(h)={}&(b-\cosh\omega_f)\cosh(h\omega_b)
                    \frac{\sinh(h\omega_f)}{\sinh\omega_f},\\
r y(h)={}&\sinh^2\omega_b
\frac{\sinh(h\omega_b)}{\sinh\omega_b}
\frac{\sinh(h\omega_f)}{\sinh\omega_f}.
\end{aligned}
\tag{7}
\]

Both hyperbolic ratios in (7) are polynomials in their cosh argument.
The exact recurrences are

\[
\cosh((j+1)u)=2\cosh u\cosh(ju)-\cosh((j-1)u),
\tag{8}
\]

\[
\frac{\sinh((j+1)u)}{\sinh u}
=2\cosh u\frac{\sinh(ju)}{\sinh u}
-\frac{\sinh((j-1)u)}{\sinh u}.
\tag{9}
\]

Their starting values are1 and`cosh u` for (8), and1 and`2cosh u`
for the polynomial of degree0 and1 in (9). Their values are increasing
as functions of `cosh u>=1`. For (9), pair the exponential terms in
the exact sum `sinh((j+1)u)/sinh u` into nonnegative multiples of
`cosh(ku)`, which proves this monotonicity. Endpoint evaluation with
directed rational arithmetic therefore gives valid polynomial ranges.

The cosh arguments in (7) are the exact rational expressions

\[
\cosh\omega_b=1+w,
\qquad
\cosh\omega_f=\frac{b^2+1+S^2}{2b}.
\tag{10}
\]

Equations (7)–(10) therefore require only rational operations after
the finitely many certified cosine intervals have been established.
The code uses256 fractional dyadic bits and rounds every multiplication
and division outward by integer floor or ceiling. It rejects every
division whose denominator interval contains zero.

For the spatial zero mode, `b=1+m`; all its entries use the original
rational functions

\[
U(t)=\frac{b^{35-t}+b^{t-1}}{2(b^{36}+1)},
\qquad
\mathrm{scalar}(t)=\frac{b^{35-t}-b^{t-1}}{2(b^{36}+1)}.
\tag{11}
\]

The full six contributions are
`(-12 scalar,36 U,24 U,-24 scalar,-12 U,36 scalar)/36^4`.
Thus the complete harmonic field remains. The six complete sums are
evaluated at`t=11,12,13`; subtracting the neighboring sums gives the
original centered derivative. Only after these sums are complete are
the numerator and determinant products formed and divided.

The certificate records outer rational enclosures for every readout,
numerator, determinant and mass on every box. The smallest recorded
mass lower bound is

\[
\frac{102870545225592255984434411}{10^{30}}
>\frac1{10000}>\frac1{20000}.
\tag{12}
\]

Equation(3) deliberately retains the more conservative last margin.
The output verifies the complete mode count, the exact cap cover,
positive denominators, positive numerator/determinant, and all256
whole-box inequalities. These are one complete finite-period scientific
calculation; the256 boxes are not256 separate physical theorems.

## 3. Explicit negative reference endpoint for every N>=9000

Take exactly `m=-1/2592`. First identify every possible positive
summand in (2). The original identity for its scalar fermion entry is

\[
2b(b-\cosh\omega_f)
=w^2+\sum_j(1-\cos k_j)^2
-\frac{2(1+w)}{2592}+\frac1{2592^2}.
\tag{13}
\]

If `w<=1/100`, the right side is at most

\[
\frac1{5000}-\frac2{2592}+\frac1{2592^2}
=-\frac{2399567}{4199040000}<0.
\tag{14}
\]

Consequently every positive summand has `w>1/100`. Moreover

\[
\cosh\frac1{10}
\le\sum_{j\ge0}\frac{(1/10)^{2j}}{2^j}
=\frac{200}{199}<\frac{101}{100},
\tag{15}
\]

so that mode has `omega_b>1/10`. Equation(15) uses `(2j)!>=2^j`
for every nonnegative integerj. The exact complete dispersion theorem
in the inherited massive-reference proof gives

\[
\omega_f\ge\log\frac{2592}{2591},\qquad
\sinh\!\left(\log\frac{2592}{2591}\right)
=\frac{5183}{13431744}>\frac1{3000}.
\tag{16}
\]

These bounds apply to the entire spatial grid.

### 3.1 Uniform upper bound on every positive contribution

The complete original coefficients obey

\[
\frac12<b<7,\quad
0\le E\le96,\quad0\le B\le6,\quad
E+B\le102,
\tag{17}
\]

\[
\cosh\omega_b\le7,\quad\sinh\omega_b\le7,\quad
\cosh\omega_f\le53,\quad\sinh\omega_f\le53,\quad
0\le r<21000,\quad |a|\le1.
\tag{18}
\]

For every nonzero spatial grid label,

\[
\sinh\omega_b\ge\frac4N,\qquad N\omega_b\ge2.
\tag{19}
\]

Indeed `w>=2sin^2(pi/N)>=8/N^2`, while
`omega_b>=2arsinh(sin(pi/N))>=sin(pi/N)>=2/N`.

At `t=N/3` and `h=N/6`, the two full thermal images give

\[
\frac{\cosh(h\omega_b)}{\sinh(N\omega_b/2)}
\le\frac83e^{-t\omega_b},\qquad
\frac{\cosh(h\omega_f)}{\cosh(N\omega_f/2)}
\le2e^{-t\omega_f}.
\tag{20}
\]

For the first estimate use `1-e^{-Nomega_b}>=3/4`, which follows
from(19) and`e^2>4`. Thus every nonzero mode satisfies

\[
px\le\frac8{N^2}e^{-t(\omega_b+\omega_f)},
\qquad py,pz\le px.
\tag{21}
\]

The inherited full addition formulas for`Dx,Dy,Dz` have positive
coefficients whose sum is

\[
\sinh\omega_b\cosh\omega_f
+\cosh\omega_b\sinh\omega_f
\le742<2^{10}.
\tag{22}
\]

Consequently all three differentiated products obey

\[
pDx,pDy,pDz
\le\frac{2^{13}}{N^2}e^{-t(\omega_b+\omega_f)}.
\tag{23}
\]

The zero mode has`p_0x_0<=24N^{-4}e^{-tomega_f(0)}`,
`p_0Dx_0<=24N^{-4}e^{-tomega_f(0)}`, and`r_0=0`.
For the differentiated bound, its exact addition formula gives
`Dx_0=sinh(omega_f(0))*sinh(h*omega_f(0))`; the factor
`sinh(log(2592/2591))=5183/13431744` is strictly smaller than1,
and`sinh(h*omega_f(0))<=cosh(h*omega_f(0))`.
Including it and all other modes, each of the three complete sums

\[
\sum_jp_jE_jDx_j,\qquad
\sum_jp_jB_jDx_j,\qquad
\sum_jp_jB_jr_jDy_j
\tag{24}
\]

is at most

\[
2^{31}N\exp\!\left[-\frac N3\log\frac{2592}{2591}\right].
\tag{25}
\]

The bound is conservative: the nonzero-mode constants in(24) are
at most`96*2^13`, `6*2^13` and`6*21000*2^13`, each smaller than
`2^31`; the first two zero-mode contributions add at most`48/N^4`
and`24/N^4`. For every`N>=36` these fit in the stated margin.

For a possible positivei in(2), equations(14)–(16),(23) apply with
`omega_b>1/10`. There are fewer than`N^3` such labels. Since
`B_i+E_i+(E_i+B_i)<=204<2^8`, the sum of all positive contributions
to(2) is at most

\[
\boxed{
2^{52}N^2\exp\!\left[
-\frac N{30}-\frac{2N}3\log\frac{2592}{2591}\right].}
\tag{26}
\]

No physical summand was suppressed in forming(2). Removing negative
terms here gives an upper bound and is not a modification of the
reference or its source.

### 3.2 One retained negative term exceeds the entire positive bound

The zero-mode pair `i=j=0` in(2) is exactly

\[
-\frac{144\sinh^2(\log(2592/2591))}
       {N^8(2591/2592)^2}
e^{-(2N/3)\log(2592/2591)}
\frac{1-e^{-(2N/3)\log(2592/2591)}}
     {(1+e^{-N\log(2592/2591)})^2}.
\tag{27}
\]

For`N>=9000`, `log(2592/2591)>=1/2592` and hence the second
numerator is greater than`1/2`. Its denominator is at most4.
Equation(16) and`(2591/2592)^2<1` show that(27) is at most

\[
-\frac1{500000N^8}
e^{-(2N/3)\log(2592/2591)}.
\tag{28}
\]

The full positive bound(26) is smaller than half the magnitude of(28).
Indeed the exponential series and the following exact rational check
give, for every`N>=9000`,

\[
10^6 2^{52}N^{10}e^{-N/30}
\le\frac{10^6 2^{52}30^{64}\,64!}{N^{54}}
\le\frac{10^6 2^{52}30^{64}\,64!}{9000^{54}}<1.
\tag{29}
\]

The last rational number is exactly

\[
\frac{91833126111788287914534908983723875344794305129611264}
{15825516908968568900208107042004712639027275145053863525390625}.
\tag{30}
\]

Equations(26)–(30), together with the other nonpositive summands,
prove the complete bound

\[
\boxed{
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
< -\frac{e^{-(2N/3)\log(2592/2591)}}{1000000N^8}
\quad(m=-1/2592,\ 3\mid N,\ N\ge9000).}
\tag{31}
\]

## 4. Positive endpoint on the same explicit range

At`m=1/2592` every summand of(2) is nonnegative by the inherited
exact scalar identity. The zero-mode term is (27) with positive sign,
`2591/2592` replaced by`2593/2592`, and the positive energy
`log(2593/2592)`. Now

\[
\sinh\!\left(\log\frac{2593}{2592}\right)
=\frac{5185}{13442112}>\frac1{3000},\qquad
\log\frac{2593}{2592}\ge\frac1{2593},\qquad
\left(\frac{2593}{2592}\right)^2<4.
\tag{32}
\]

The same two-image bounds yield

\[
\boxed{
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
>\frac{e^{-(2N/3)\log(2593/2592)}}{2000000N^8}
\quad(m=1/2592,\ 3\mid N,\ N\ge9000).}
\tag{33}
\]

The original reference determinant is positive on the entire cap.
Thus(31),(33) supply a complete reference critical mass in its interior
at every admitted period in this explicit range. No uniqueness or slope
bound is claimed. The threshold9000 is sufficient; no claim of optimality
is made.

## 5. Exact positive-coupling consequences and their limits

The inherited compact weak-coupling theorem states uniform convergence
of the original `g^{-2}` current amplitudes on this fixed real cap at
every fixed period, including their mass derivatives. Since the
reference determinant has a positive minimum there, quotient convergence
is uniform too. Equation(3) therefore implies that some positive
coupling interval at the fixed period36 satisfies

\[
\boxed{
\mathfrak m_{36}(m,g)>\frac1{40000}
\quad\text{for every }|m|\le1/2592.}
\tag{34}
\]

This interval's endpoint has not been quantitatively evaluated. Its
existence is the exact uniform-convergence corollary, not a numerical
estimate or a conclusion about the particular coupling `g^2=1/log36`.
It excludes exact original Ward mass roots at sufficiently small
positive coupling at this one period. In particular an argument that
claims exact roots at every`N>=36` merely by taking one fixed positive
`K_0` sufficiently small is invalid.

For each fixed admitted`N>=9000`, equations(31),(33) and the same
uniform convergence give sufficiently small positive couplings at that
fixed period for which actual endpoint signs and an admissible critical
root persist. Their coupling neighborhoods have not been proved to
contain one common curve `g_N^2=K_0/logN`. The explicit reference
period threshold does not fix that distinct missing estimate.

Most importantly, the original B08.3 acceptance also permits controlled
residuals with `N mathfrak m_N ->0`. Finitely many low-period residuals
do not affect this limit. Therefore(34) does not contradict the unchanged
B08.3 criterion, does not prove failure of every fixed positive`K_0`,
and does not exclude a construction starting its asymptotic control
after a finite period. No conclusion for`K_0=1` follows.

## 6. Provenance and verification

The reference formula and its determinant positivity are imported from
the exact input path
`b08_massive_endpoints_20261128/reference/inputs/all_period_reference_determinant.md`.
Uniform fixed-period compact convergence is the first section of
`b08_massive_endpoints_20261128/reference/inputs/compact_ward_root.md`.
The complete dispersion minimum is equation(9) of
`b08_massive_endpoints_20261128/reference/fixed_mass_reference_endpoints.md`.
All three paths are beneath `n1/research/cliff40_20261126/15/` at
the input commit. Their byte hashes and complete-tree Git identities
are recorded in the accompanying source registry.

The whole-cap integer enclosure and the exact analytic-constant check
are two primary grouped calculations. Internal arithmetic assertions,
mass boxes, original-source provenance checks and reviewer replays are
not additional physical theorems. The preliminary floating-point scout
and an interrupted unnecessarily expensive rational-series attempt are
retained as exploratory history; neither is evidence for(3).

The full interacting period36 gauge/Majorana integral is not evaluated.
No physical same-family endpoint theorem, admissible residual sequence,
new criterion or score increase is claimed.
