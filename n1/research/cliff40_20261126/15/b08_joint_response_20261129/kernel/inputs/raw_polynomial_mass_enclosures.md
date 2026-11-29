# Complete raw mass coefficients at a fixed prescribed coupling

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/fixed_response_31`. Input: PR 209,
`aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
Original independent Wilson–Majorana B08.3 lane, Issue 149.

**Status:** an unconditional upper enclosure for the actual complete raw
mass polynomials. No integrated slope sign, numerator sign, small physical
residual or completion increment is claimed. The original separated cut,
oriented Pfaffian, all source insertions and independent histories remain.

## 1. Source and fixed normalization

Retain `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592` and `beta>=4`.
All symbols are those of the inherited
[complete-current mass-jet proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aad702ebd2ead6444967c0ba198f9ce6bb843c8b/n1/research/cliff40_20261126/15/b08_critical_control/response/all_order_full_current_mass_jets.md),
Git blob `6e86f5e8e26474f11afa0abf7e01cda51a86f7ff`.
In particular `z` is a complex mass shift, `k` its nonnegative integer
coefficient order, and the hatted readouts are the original unnormalized
compact integrals. The partition `Z_m` in every denominator below is
evaluated at the **fixed real base mass m** and is not differentiated.

The existing signed-mass comparison gives

\[
b=\beta+\frac1N\log\frac{Z_{\rm abs}}{Z_m},
\qquad
\beta\le b\le\beta+\frac6{N(1+m)}
 +\frac{12N^3\max(0,-m)}{1+m}.
\tag{1}
\]

The absolute partition in this already proved upper bound does not replace
the physical signed integral defining any readout.

Square brackets in the following formulas extract the indicated coefficient
of the complete polynomial in `z`.

## 2. Direct coefficient bounds before the full physical trace

The source proof uses the complete canonical density

\[
F_m^{\rm can}=E G_m E^\dagger=L L^\dagger,
\qquad
G_m=\det B_m\,\Gamma(B_m^{-1}),\qquad B_m\ge(1+m)I,
\tag{2}
\]

with `E` independent of mass. After balancing at the real base, every
complementary exterior-degree block of `G_{m+z}` is the corresponding
exterior power of `I+z B_m^{-T}`. On the degree `p` block, diagonalize
the positive matrix `B_m`; every eigenvalue of the coefficient of order
`k` is an elementary symmetric sum of `k` reciprocal eigenvalues among
`p` entries. All entries lie in `(0,(1+m)^{-1}]`. Thus, retaining every
degree `0<=p<=6N^3`,

\[
\left\|[z^k]\left(L^{-1}F_{m+z}^{\rm can}L^{-\dagger}\right)\right\|
\le\binom{6N^3}{k}(1+m)^{-k}.
\tag{3}
\]

The binomial coefficient is zero for `k>6N^3`. Equation (3) bounds
each coefficient directly; it is not inferred by differentiating an
operator-norm inequality.

The full two-bond gauge derivative has three terms, from the two pairing
endpoints and the middle exterior polynomial. The inherited one-particle
bounds are

\[
\|D_i^j B_m\|_1\le8,
\qquad \|D_i^j A_{\rm can}\|_1\le8.
\tag{4}
\]

For a rank-one variation of an exterior power, the exact derivative is one
creation row, the exterior power on one fewer degree, and one contraction
row. Summing the complete singular-value decomposition of the balanced
variation gives the middle coefficient bound

\[
\frac8{1+m}\binom{6N^3-1}{k}(1+m)^{-k}.
\tag{5}
\]

The left and right pairing derivatives each cost at most `4/(1+m)`
times (3). Adding all three terms, and using
`binom(6N^3-1,k)<=binom(6N^3,k)`, proves

\[
\left\|[z^k]\left(L^{-1}(D_i^j F_{m+z}^{\rm can})
 L^{-\dagger}\right)\right\|
\le\frac{16}{1+m}\binom{6N^3}{k}(1+m)^{-k}.
\tag{6}
\]

Every balancing factor in (3)–(6) stays at the real base. No derivative
of a mass-dependent change of coordinates is omitted.

The full coherent source is `c_I F_{m+z}^{can} c_J^dagger`, as in the
source proof; all hopping-field conversion factors cancel before this
identity. Its fixed-base row bounds therefore multiply (3) or (6).
No source factor is frozen at a mass at which it should vary. The electric
primitive remains the complete two ordered terms and commutator terms of
that proof's equation (13), including both incident bonds and the creator
sign. Every temporal clover leaf remains. Its unbounded `J` carries an
original adjacent real half-step exactly as in equations (17)–(19) there.

## 3. All density positions and all mass distributions

The complete current budget at the fixed real base is, from the source
proof's equations (15), (17), and (20),

\[
\frac{24}{\beta}(60Nb)
+\frac{168}{\sqrt{1+m}}
+\frac{576}{\beta(1+m)^{3/2}}
\le2^{11}N\frac b\beta.
\tag{7}
\]

The coefficient estimates above use exactly the same budgets: a mass
coefficient in a source-bearing density is bounded by the relevant term
of (7) times `binom(6N^3,k)/(1+m)^k`. There are still exactly `N`
density factors. A current replaces its original density factor; it does
not add one. The reflected probe is continued holomorphically with the
original canonical creation operators, so its coefficient degree and
bound are unchanged.

For each ordered allocation of the total coefficient order among those
`N` density factors, apply the same complete-physical-trace Schatten
inequality and the same two adjacent current half-steps as in the source
proof. None of the coefficient factors is commuted through a thermal arc.
Its partition factors multiply to exactly `Z_m`. Sum every allocation;
`k_j` is the nonnegative mass-coefficient order at density position `j`.
The exact coefficient identity

\[
\sum_{k_1+\cdots+k_N=k}\prod_{j=1}^{N}\binom{6N^3}{k_j}
=\binom{6N^4}{k}
\tag{8}
\]

follows by multiplying `(1+z)^{6N^3}` exactly `N` times. The integer
indices enumerate all ordered mass allocations, including coincident
marks; none is discarded. Two budgets (7), the complete spatial sink
sum, and (8) give

\[
\boxed{
\max_{i=1,2}
\frac{
\max\{|[z^k]\widehat c_i(m+z)|,
|[z^k]\widehat s_i(m+z)|,
|[z^k]\widehat\tau_i(m+z)|\}
}{Z_m}
\le
2^{22}N^5\left(\frac b\beta\right)^2
\binom{6N^4}{k}(1+m)^{-k}.}
\tag{9}
\]

Both centered time translates have total absolute coefficient one, so
their original relative signs remain before the upper estimate. Equation
(9) preserves the full spinor matrices up to the repository's unchanged
two scalar trace readouts. It uses the complete physical trace, without
a shorter-period partition or a selected thermal sector.

Equivalently, for `0<=k<=6N^4`,

\[
\max_{i=1,2}
\frac{\max\{|\partial_m^k\widehat c_i|,
|\partial_m^k\widehat s_i|,|\partial_m^k\widehat\tau_i|\}}{Z_m}
\le
2^{22}N^5\left(\frac b\beta\right)^2
\frac{(6N^4)!}{(6N^4-k)!}(1+m)^{-k}.
\tag{10}
\]

Higher derivatives vanish because these are complete finite polynomials.
The actual separated degrees can be lower; no sharper degree is needed.

## 4. Original two-history numerator and determinant

Keep exactly

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\tag{11}
\]

Every product in (11) is a product of independently integrated histories.
Applying (9) to both factors, summing the complete convolution of their
mass coefficients, and retaining both signed products gives

\[
\boxed{
\frac{\max\{|[z^k]P(m+z)|,
|[z^k]\widehat\delta(m+z)|\}}{Z_m^2}
\le
2^{45}N^{10}\left(\frac b\beta\right)^4
\binom{12N^4}{k}(1+m)^{-k}.}
\tag{12}
\]

Here `2*(2^22)^2=2^45`. The use of `12N^4` is an upper degree, not
replacement of the actual numerator or determinant by its leading term.

A prime in the following formulas denotes the bare-mass derivative of
the raw polynomial. Finite summation of (12) proves the following actual
variation enclosures for every complex `z`:

\[
\boxed{
\frac{|\widehat\delta(m+z)-\widehat\delta(m)|}{Z_m^2}
\le2^{45}N^{10}\left(\frac b\beta\right)^4
\left[\left(1+\frac{|z|}{1+m}\right)^{12N^4}-1\right],}
\tag{13}
\]

\[
\boxed{
\frac{|P'(m+z)-P'(m)|}{Z_m^2}
\le
\frac{12\cdot2^{45}N^{14}}{1+m}\left(\frac b\beta\right)^4
\left[\left(1+\frac{|z|}{1+m}\right)^{12N^4-1}-1\right],}
\tag{14}
\]

\[
\boxed{
\frac{|P(m+z)-P(m)-zP'(m)|}{Z_m^2}
\le2^{45}N^{10}\left(\frac b\beta\right)^4
\left[\left(1+\frac{|z|}{1+m}\right)^{12N^4}
-1-\frac{12N^4|z|}{1+m}\right].}
\tag{15}
\]

All three sums are exact finite binomial sums. No small-shift expansion or
asymptotic equality is used.

In particular these enclose the raw slope and determinant at the same
fixed gauge coupling about an actual candidate mass. They do not confuse
that slope with the normalized response:

\[
\partial_m(P/Z_m^2)
=P'/Z_m^2-2(P/Z_m^2)\partial_m\log Z_m.
\tag{16}
\]

The extra term is generally nonzero on an uncertified candidate bracket.
Its disappearance at an actual numerator zero cannot be used in advance.

## 5. Prescribed coupling and remaining actual data

At the prescribed `beta_N=4 log N`, equation (1) gives exactly

\[
\frac b\beta\le
1+\frac{3}{2N(1+m)\log N}
 +\frac{3N^3\max(0,-m)}{(1+m)\log N}.
\tag{17}
\]

Substituting the right side of (17) into (9)–(15) gives explicit physical
coefficient and variation bounds at that same prescribed coupling.
There is no exceptional-parameter or generic-constant selection.

For a proposed local slope certificate, the still-missing actual values
are the signed raw slope `P'(m)/Z_m^2`, the numerator `P(m)/Z_m^2`, and a
nonzero determinant value `widehat delta(m)/Z_m^2` at one candidate.
Equations (13)–(15) only transport certified values of those quantities.
They do not provide their signs or enough relative precision by themselves.
No such actual candidate values were established here.

The inherited full response remains
`partial_m hat c_i=-hat c_i^Sigma` and likewise for `s_i,tau_i`, where
`Sigma=(1/2) sum_x lambda_x^T C lambda_x`. The full Pfaffian-score and
propagator terms remain combined through kernel strata; the complete
breaking source and its four- and six-gluino mass insertions remain in
the differentiated Ward identity. The coefficient argument does not
remove any of those terms.

This is an upper-enclosure theorem, not a physical endpoint or tuning
certificate. The reviewed score remains 40.44, and no completion increment
is requested. A separate analytic review is required before publication.
