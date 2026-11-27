# A joint vacuum-angle domain for every original Wilson source coefficient

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/theta_response`.  
Task: Issue 149, original Wilson B08; input PR166 at
`441e3e58991506885146b25f1708432528c0c093`.

## 1. Original law, the added angle, and exact result

The gauge law, all adjoint Majorana variables, original source normalization,
periodic spatial boundary conditions and antiperiodic gluino time are those
of the [pinned original Ward construction](sources/current_and_ward.md).
The sole change is multiplication of its complete integrand by
`exp(i theta Q(U))`, where the companion charge construction retains all
original gauge configurations and proves

\[
 Q(U)\in\mathbb Z,\qquad |Q(U)|\le4N^4,
 \qquad Q(U^{\rm parity})=-Q(U).
 \tag{1}
\]

This charge is independent of the original mass and inverse gauge coupling.
Its definition on the auxiliary kernel-zero set is also retained. None of
the estimates below requires a background physical inverse, a positive
charge-sector weight, or a change of the physical Majorana operator.
The added angle is distinct from the original current readouts `tau_i`.

At the real base assume

\[
 |m|\le\frac1{2592},\qquad\beta\ge4,\qquad
 3\mid N,\quad N\ge36,\quad t=N/3.
 \tag{2}
\]

Use exactly the original quantity

\[
 b=\beta+\frac1N\log\frac{Z_{\rm abs}(m,\beta,0)}{Z(m,\beta,0)}.
 \tag{3}
\]

The base partition is the strictly positive physical thermal partition.
Let `z,w` be its complex mass and inverse-coupling increments, as in the
[pinned two-parameter theorem](sources/full_complex_coupling_response.md).
The following closed three-parameter domain is zero-free:

\[
 \boxed{\begin{aligned}
 |z|&\le\frac{1+m}{768N^4},\\
 |w|&\le\frac{\beta}{16384N^4b},\\
 |\theta|&\le\frac1{8N^4}
                  \left(\frac{1+m}{1+|m|}\right)^{3N^4}.
 \end{aligned}}                                                    \tag{4}
\]

More precisely,

\[
 \boxed{
 \left|\frac{Z(m+z,\beta+w,\theta)}{Z(m,\beta,0)}-1\right|
 \le\frac{721}{1575},\qquad
 |Z(m+z,\beta+w,\theta)|\ge\frac{854}{1575}Z(m,\beta,0).}
 \tag{5}
\]

The complete normalized Grassmann-source polynomial is holomorphic on a
neighborhood of (4). For each even source degree `2k`, where
`0 <= k <= 6N^4`, **every** ordered coefficient in the original unit
site-spin-color source basis obeys

\[
 \boxed{
 |\text{any complete normalized source coefficient of degree }2k|
 \le20\left(\frac{1+|m|}{1+m}\right)^{6N^4}
          \left(\frac{6N^4}{1+m}\right)^k.}
 \tag{6}
\]

The normalization divides the original full source functional by
its vacuum coefficient **at the same complex parameters**. Formula (6)
is coefficientwise, simultaneously for all source degrees and positions.
It is not a bound on the sum over the growing number of coefficients at
a fixed source radius. The complete source polynomial is retained; the
choice of a coefficient does not restrict the integrated physical field.
Odd coefficients of the vacuum generating functional vanish by its exact
fermion parity. Ordered polynomial insertions, source contacts and
gauge-dependent rows are obtained by their complete original contractions;
bounded gauge factors multiply the right side by their supremum norm,
and arbitrary rows by the sum of the absolute values of their exterior
coefficient weights. No source degree is discarded.

For nonnegative derivative orders `p,q,r`, Cauchy's formula gives (6)
times

\[
 p!q!r!\left(\frac{768N^4}{1+m}\right)^p
       \left(\frac{16384N^4b}{\beta}\right)^q
       \left[8N^4
              \left(\frac{1+|m|}{1+m}\right)^{3N^4}\right]^r
 \tag{7}
\]

as a bound for its complete mixed `mass`, `inverse coupling`, and `theta`
derivative at the real base. For the connected vacuum functional and
`p+q+r >= 1`, the same multiplier (7), with (6) replaced by `721/854`,
bounds the derivative of `log Z`. The logarithm is the branch equal to
the real `log Z(m,beta,0)` at the base.

These conclusions concern the original full finite source functional.
They do not supply an absolute Ward-determinant anchor or locate the
physical tuned mass.

## 2. Nonnegative mass coefficients of the oriented physical Pfaffian

At each fixed full gauge configuration, the original matrix satisfies

\[
 \frac{D_W(0)+D_W(0)^\dagger}{2}
   =\frac12\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)\ge0,
 \qquad D_W(m)^\dagger=\gamma_5D_W(m)\gamma_5
 \quad(m\in\mathbb R).
 \tag{8}
\]

Both identities keep the original thermal seam signs. The original
charge-conjugation matrix is unitary, and `C D_W(m)` is skew. Thus

\[
 \left[\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\right]^2
   =\det D_W(m).
 \tag{9}
\]

The Pfaffian ratio in (9) is monic of degree `6N^4`. The determinant
has real coefficients by the second identity in (8). Comparing
coefficients from highest degree downward in the square (9) proves
that the Pfaffian polynomial itself has real coefficients. Its zeros
are negatives of eigenvalues of `D_W(0)`, so (8) puts every zero in the
closed left half-plane. Every real-root factor therefore has the form
`m+a` with `a >= 0`; each conjugate pair gives
`m^2+2a m+a^2+c^2`, with `a >= 0` and real `c`. Multiplying these
factors proves that **every mass coefficient is nonnegative**.
The letters in this sentence only describe the roots of this finite
polynomial; no new physical parameters are introduced.

Consequently, for any real `m` and complex `z`,

\[
 \left|\frac{\operatorname{Pf}(CD_W(m+z))}{\operatorname{Pf}C}\right|
 \le\frac{\operatorname{Pf}(CD_W(|m|+|z|))}{\operatorname{Pf}C}.
 \tag{10}
\]

In particular the oriented original Pfaffian is positive for positive
bare mass and nonnegative at zero bare mass. This claim concerns bare
mass in the displayed `D_W` convention; it does not assert positivity
throughout a positive renormalized-mass interval at negative bare mass.
No zero-mode coefficient was divided by the vacuum Pfaffian.

## 3. Physical mass comparison on the same original trace

For a nonnegative real mass increase `h`, the complete canonical density
in the [pinned all-order mass proof](sources/all_order_full_current_mass_jets.md)
satisfies

\[
 F_{m+h}^{\rm can}
 \le\left(1+\frac h{1+m}\right)^{6N^3}F_m^{\rm can},
 \qquad m>-1.
 \tag{11}
\]

Indeed its complete complementary exterior factors are products of
`1+h/lambda`, with every spatial eigenvalue `lambda >= 1+m`; its two
pairing factors stay in the original congruence. Sandwiching by the
same real kinetic and gauge factors preserves (11). Eigenvalue
monotonicity for the resulting positive trace-class transfers gives

\[
 Z(m+h,\beta',0)
 \le\left(1+\frac h{1+m}\right)^{6N^4}Z(m,\beta',0),
 \qquad\beta'>0.
 \tag{12}
\]

This uses monotonicity of the trace of a positive power through its
eigenvalues; it does not commute the transfers or assert operator
monotonicity of arbitrary integer powers.

On the mass and coupling disks in (4), the pinned two-parameter theorem
already gives

\[
 \left|\frac{Z(m+z,\beta+w,0)}{Z(m,\beta,0)}-1\right|
 \le\frac{62}{225}.
 \tag{13}
\]

In particular its real positive endpoint is at most `287/225` times
the base partition. By (10), absolute integration at complex mass and
coupling is bounded by the partition at real mass `|m|+|z|` and real
coupling `beta-|w|`. Apply (12) from `m+|z|` to `|m|+|z|` and then
(13). This proves

\[
 \begin{aligned}
 &\frac{1}{Z(m,\beta,0)}
  \int dU\,e^{-(\beta+\operatorname{Re}w)S_W/4}
  \left|\frac{\operatorname{Pf}(CD_W(m+z))}{\operatorname{Pf}C}\right|\\
 &\hspace{12mm}\le\frac{287}{225}
                      \left(\frac{1+|m|}{1+m}\right)^{6N^4}.
 \end{aligned}                                                    \tag{14}
\]

The absolute exponential is majorized using `beta-|w|`;
no complex gauge measure is called positive.
The endpoint comparison is legal because `beta-|w| > 0` and
`m+|z| > -1`.

## 4. Parity, the angle disk, and the exact vacuum margin

Spatial parity preserves the original Wilson action and mass polynomial.
For the full Majorana change of variables its spin factor is `i gamma_0`:

\[
 (i\gamma_0)^TC(i\gamma_0)=C,\qquad\det(i\gamma_0)=1.
 \tag{15}
\]

The spatial site permutation has twelve original fermion rows at each
site, so its total Berezin sign is one. Time and the thermal seam are
unchanged. Combining this exact physical change of variables with (1)
gives, also for complex mass and coupling,

\[
 \begin{aligned}
 Z(m+z,\beta+w,\theta)
 &=Z(m+z,\beta+w,-\theta)\\
 &=\int dU\,e^{-(\beta+w)S_W/4}
     \frac{\operatorname{Pf}(CD_W(m+z))}{\operatorname{Pf}C}
       \cos(\theta Q(U)).
 \end{aligned}                                                    \tag{16}
\]

The complete parity statement and charge construction are in the
companion theorem. Equation (15), including its factor of `i`, is
essential; `gamma_0` alone would reverse the Majorana pairing.

For `0 <= x < sqrt(2)`, comparison of the exact power series yields

\[
 \cosh x-1\le\frac{x^2}{2-x^2},
 \tag{17}
\]

because `(2j)! >= 2^j` at every nonnegative integer `j`. Set
`x=4N^4 |theta|` and use (4). The right side of (17) is at most

\[
 \frac1{7}\left(\frac{1+m}{1+|m|}\right)^{6N^4}.
 \tag{18}
\]

Indeed the reciprocal ratio to the power `6N^4` is at least one,
so `1/(8 ratio - 1) <= 1/(7 ratio)`. Combining (14), (16) and (18)
gives

\[
 \frac{|Z(m+z,\beta+w,\theta)-Z(m+z,\beta+w,0)|}
      {Z(m,\beta,0)}\le\frac{287}{1575}.
 \tag{19}
\]

Finally,

\[
 \frac{62}{225}+\frac{287}{1575}=\frac{721}{1575},
 \qquad 1-\frac{721}{1575}=\frac{854}{1575},
 \tag{20}
\]

which proves (5). A finite bounded charge makes each unnormalized
source coefficient entire in `theta`; compactness and the finite
Majorana polynomial give its joint holomorphy. The strict margin in
(5) supplies a neighborhood of the closed product of disks.

## 5. Complete source minors with no background inverse

Here is the finite matrix estimate needed for every source degree.
Suppose the Hermitian part of `D_W(m+z)` is at least `-u I`, with
`u >= 0`, and take any positive real `r`. Direct multiplication gives

\[
 \begin{aligned}
 &[D_W(m+z)+(2u+r)I]^\dagger[D_W(m+z)+(2u+r)I]\\
 &\quad\ge D_W(m+z)^\dagger D_W(m+z)+r^2I.
 \end{aligned}                                                    \tag{21}
\]

Take determinants of these positive matrices. By (9), the fourth power
of the modulus of the shifted Pfaffian is at least the product of
`s^2+r^2` over **all** `12N^4` singular values `s` of the unshifted
original matrix. An ordered degree `2k` source coefficient is, with its
original sign, a complementary Pfaffian. The exterior-power norm
inequality bounds the fourth power of its modulus by the product of
the largest `12N^4-2k` squared singular values. In the other `2k`
factors use `s^2+r^2 >= r^2`. Taking fourth roots gives

\[
 |\text{degree }2k\text{ complementary Pfaffian at }m+z|
 \le r^{-k}
   \left|\frac{\operatorname{Pf}(CD_W(m+z+2u+r))}
                   {\operatorname{Pf}C}\right|.
 \tag{22}
\]

The unitary original `C` does not change singular values and has unit
Pfaffian modulus. This argument uses a finite exterior coefficient,
not an inverse of `D_W`; it therefore applies without modification on
every physical kernel stratum, including completely saturated sources.

For (4), take the actual values

\[
 u=\max(0,-m)+\frac{1+m}{768N^4},
 \qquad r=\frac{1+m}{6N^4}.
 \tag{23}
\]

Equation (8) verifies the required lower bound on the Hermitian part.
By (10), the shifted Pfaffian in (22) is bounded by the positive
original Pfaffian at mass

\[
 |m|+\frac{3(1+m)}{768N^4}+\frac{1+m}{6N^4}
   =|m|+\frac{131(1+m)}{768N^4}.
 \tag{24}
\]

Its original integral at coupling `beta-|w|`, divided by that at
`m,beta-|w|`, is, by (12), at most

\[
 \begin{aligned}
 &\left[1+\frac{2\max(0,-m)}{1+m}
              +\frac{131}{768N^4}\right]^{6N^4}\\
 &\quad\le
 \left(\frac{1+|m|}{1+m}\right)^{6N^4}e^{131/128}
 <4\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
 \end{aligned}                                                    \tag{25}
\]

For the last strict inequality, `e < 3` and
`exp(3/128) <= 1/(1-3/128)` give
`exp(131/128) < 384/125 < 4`. On (4),
`|exp(i theta Q)| <= exp(1/2) < 2`. Equation (13) contributes at most
`287/225`, and (5) contributes its reciprocal margin `1575/854`.
Multiplying all factors gives

\[
 2\cdot4\cdot\frac{287}{225}\cdot\frac{1575}{854}
   =\frac{8036}{427}<20,
 \tag{26}
\]

which proves (6) with every source position and degree retained.
This estimate also permits bounded joint spacetime gauge spectators:
unlike an argument restricted to time-slice operator insertions, (22)
was proved before the full gauge integral and (25) retains that same
integral. The cost with the source degree and negative bare mass is
explicit. It is not a uniform renormalized source norm.

The Cauchy formula on the three actual circles proves (7), including
all mixed normalization subtractions automatically. For the connected
vacuum, write the ratio in (5) as `1+h`; the convergent logarithm series
has absolute value at most

\[
 \sum_{j\ge1}\frac{|h|^j}{j}
 \le\frac{|h|}{1-|h|}\le\frac{721}{854}.
 \tag{27}
\]

This proves the stated logarithmic derivative bound.

## 6. Polynomial prices on a signed mass tube

If `m >= 0`, (10) gives `Z_abs=Z`, hence `b=beta`. Thus the exact
domain (4) contains

\[
 |z|\le\frac1{768N^4},\qquad
 |w|\le\frac1{16384N^4},\qquad
 |\theta|\le\frac1{8N^4},
 \tag{28}
\]

and (6) is at most `20(6N^4/(1+m))^k`.

There is also a signed interval, requiring no asserted critical root:

\[
 -\frac1{12N^4}\le m\le\frac1{2592}.
 \tag{29}
\]

For its negative part, put `u=-m` only in the following scalar
calculation. Bernoulli's inequality gives

\[
 \left(\frac{1-u}{1+u}\right)^{3N^4}
 =\left(1-\frac{2u}{1+u}\right)^{3N^4}
 \ge1-\frac{6N^4u}{1+u}\ge\frac12.
 \tag{30}
\]

Consequently the last radius in (4) is at least `1/(16N^4)`, and the
negative-mass multiplier in (6) is at most four. Equations (10) and
(12), now at the real base, also give

\[
 \frac{Z_{\rm abs}(m,\beta,0)}{Z(m,\beta,0)}
 \le\left(\frac{1+|m|}{1+m}\right)^{6N^4}\le4,
 \qquad
 \frac b\beta\le1+\frac{\log4}{4N}<2.
 \tag{30a}
\]

The inequality `log 4 < 2` follows from `e > 2`, and `N >= 36`.
The full signed-cap mass bound from the pinned theorem already
supplies `|z| <= 1/(769N^4)`. Thus a common explicit three-parameter
domain on (29) is

\[
 \boxed{
 |z|\le\frac1{769N^4},\qquad
 |w|\le\frac1{32768N^4},\qquad
 |\theta|\le\frac1{16N^4},}
 \tag{31}
\]

with the same partition margin `854/1575` and all-source bound

\[
 \boxed{
 80\left(\frac{6N^4}{1+m}\right)^k.}
 \tag{32}
\]

In particular, since `6/(1+m) <= 15552/2591 < 7`, every degree `2k`
normalized source coefficient has the explicit mixed derivative bound

\[
 \boxed{
 80\,p!q!r!\,7^k769^p32768^q16^r
       N^{4(k+p+q+r)}.}
 \tag{32a}
\]

For connected vacuum derivatives with `p+q+r >= 1`, replace
`80*7^k*N^(4k)` in (32a) by `721/854`.
At fixed source degree and derivative order all displayed prices are
polynomial in `N`. No statement that the actual tuned mass belongs to
(29) has been proved. In particular the fixed signed cap alone gives
only the angle radius

\[
 \frac1{8N^4}\left(\frac{2591}{2593}\right)^{3N^4},
 \tag{33}
\]

so the uniform fixed-negative-cap loss has not disappeared.

## 7. Scope, attribution and outstanding estimates

The old two-parameter vacuum domain is an imported theorem; it is not
credited again. New here are its complete integer-angle extension,
the exact mass-polynomial comparison, the inverse-free complementary
Pfaffian bound, and the resulting control of every original source
coefficient with a bounded joint spacetime gauge spectator.

The selected integer charge is an explicitly specified extension of
the old theta-zero lattice law. Agreement of its interacting continuum
limit with the requested vacuum-angle theory, restoration of the anomalous
chiral relation, and control of the topological-sector boundaries in
the gauge Ward variation remain separate obligations. No finite-spacing
anomaly law, all-angle reflection positivity, determinant lower anchor,
mass-tuning domain retention, or 40.35 score is asserted by this proof.

The companion charge/parity construction belongs to `/root/theta_lattice`;
the complete gauge Ward interface belongs to `/root`; the original-current
determinant transport belongs to `/root/b08_scope_35`. The theorem above
was authored by `/root/theta_response`. A distinct scientific review is
required before acceptance. The three imported source files were fetched
independently from the exact input commit and their actual Git blob hashes
were checked; see [the source registry](source_registry.json).
