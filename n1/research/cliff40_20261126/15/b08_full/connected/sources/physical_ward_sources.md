# Original physical Ward sources after exact forest integration

26 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `b08_new_scope` agent. Main scientific base:
`a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
The complete-saturation theorem used below is separately authored by
the coordinating and `b08_direct_ward` agents. Independent review of
this note is recorded separately. No Lean declaration is asserted.

**Result.** The original gauge-invariant curvature currents have no
forest-orbit source interaction. Their complete odd Ward variation has
the same exact cancellation, including the moving forest frame. On the
actual canonical first law at identity coarse center, every physical
curvature row gains one power of `g`, and every complete `g Q_xi`
current mark gains two powers. Combining this with the separate
complete-saturation theorem bounds all these coefficients throughout
the original signed mass interval. Every clover path, spinor index,
source contact and saturation coefficient remains.

These are upper bounds normalized by the *lifted* integral. The original
Ward mass still needs a nonzero raw current determinant and a relative
response bound. Integration
over nonadmitted coarse backgrounds and a uniform connected bound for
the newly marked source family are not consequences of these estimates.

## 1. Exact original normalization and immutable inputs

Use the original conventions of
[`current_and_ward.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a4d470c9c68d30df6db51bd42ad8749dffe54de9/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
Git blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`:

\[
 T_a=-i\sigma_a/2,\qquad
 F_{\mu\nu}(x)=\frac18\sum_{p\in\operatorname{clover}_{\mu\nu}(x)}
                         (U_p-U_p^{-1}),\qquad \beta=4/g^2.
 \tag{1}
\]

The four paths are, in their original order,
`(+mu,+nu,-mu,-nu)`, `(+nu,-mu,-nu,+mu)`,
`(-mu,-nu,+mu,+nu)`, `(-nu,+mu,+nu,-mu)`.
There is **no inverse coupling in this clover**. For the complete
four-component spinors, retain

\[
\begin{aligned}
 \gamma(F^a)&=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}^a,\\
 \chi&=\sum_a\gamma(F^a)\lambda^a,\qquad
 S_\mu=\sum_a\gamma(F^a)\gamma_\mu\lambda^a,\qquad
 T_0=\sum_{i=1}^3\sum_a\gamma_iF_{0i}^a\lambda^a.
\end{aligned} \tag{2}
\]

The symbol `chi` in (2) is the original physical composite, not the
retained Majorana coordinate occurring in the blocking formula.
The distinction is the original one. The canonically normalized
supersymmetry current is `S_mu/g`; the original B08 prescription uses
the unrescaled currents in (2).

The unchanged odd variation is

\[
\begin{aligned}
 Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
 v_{x\mu}^a&=\frac g2\left[
 \lambda_x^{aT}C\gamma_\mu\xi_x+
 (\operatorname{Ad}U_{x\mu})^{ab}
                    \lambda_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
 Q_\xi\lambda_x^a&=-g^{-1}\gamma(F_x^a)\xi_x .
\end{aligned} \tag{3}
\]

`xi` is the full commuting spinor parameter, with its original
antiperiodic continuation. Every coefficient of this parameter is
kept with weight one below. The odd external sources are on the left,
so `Q_xi(eta O)=-eta Q_xi O`.

The actual scalar law is the original forest/81-path law,

\[
 d\mu_{\rm av}(U\mid\bar U,m)=
 \frac{e^{-S_W(U)/g^2}\prod_{\bar e}K_g(\bar U_{\bar e}\mid U)
                    \mathcal W_f(U,m)\,dH(U)}{H_{\rm lift}(\bar U,m)},
 \quad
 \mathcal W_f=\frac{\operatorname{Pf}(C L)}{\operatorname{Pf}C},
 \quad L=D_W(m)+Q^\dagger Q.
 \tag{4}
\]

Here `H_lift` denotes exactly the integral in the numerator of (4),
with no retained Majorana integration and no factor `3^(-6 V_c)`.
The mass interval remains `|m|<=1/2592`. We use the common positive
domain of
[`finite_range_whitening_and_actual_law.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a4d470c9c68d30df6db51bd42ad8749dffe54de9/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md),
blob `6acfb3b93f7eb81027cc1a3a44627203b7ce51e5`, and the one-copy
domain cited in Section 7. This is not the tagged October map.

## 2. Exact forest cancellation before either Berezin integration

Write the original forest change using its complete adjoint rotation
`R_x=Ad(Omega_x)`, and its transformed fine spinor `psi_x`:

\[
 U_{xy}=\Omega_x V_{xy}\Omega_y^{-1},\qquad
 \lambda_x=R_x\psi_x,\qquad
 F_{\mu\nu}(U;x)=R_x F_{\mu\nu}(V;x).
 \tag{5}
\]

The last identity holds leaf by leaf, including every inverse and
ordered intermediate endpoint. Hence `R_x^T R_x=I` gives exactly

\[
 \chi(U,\lambda)=\chi(V,\psi),\quad
 S_\mu(U,\lambda)=S_\mu(V,\psi),\quad
 T_0(U,\lambda)=T_0(V,\psi).
 \tag{6}
\]

This is an equality of the entire source exponent and its terminating
exponential, before a source coefficient is read. If arbitrary colored
sources are also present, their complete Haar polynomials remain:

\[
 \int\!\prod_xdH(\Omega_x)\,
 e^{\sum_r\eta_r O_r(V,\psi)}
 e^{\sum_x\zeta_x^T R_x\psi_x}
 =e^{\sum_r\eta_r O_r(V,\psi)}
   \int\!\prod_xdH(\Omega_x)e^{\sum_x\zeta_x^T R_x\psi_x}.
 \tag{7}
\]

`O_r` is any original row or original linear combination of the currents
in (2). All variables on both sides are retained. The last factor is
precisely the previously computed complete colored-source Haar
polynomial, including its cubic contribution and the root factor.
Equation (7) does not declare that contribution absent from a larger
source family.

The moving-frame derivative must also be kept. The differentiated
orthogonality identity is

\[
 (Q_\xi R_x)^T R_x+R_x^T(Q_\xi R_x)=0.
 \tag{8}
\]

For example, the two frame terms in the varied contraction are

\[
 F(V;x)^T\big[(Q_\xi R_x)^T R_x
                  +R_x^T(Q_\xi R_x)\big]\psi_x=0.
 \tag{9}
\]

No interchange of odd factors is used in (9); the odd frame coefficient
is always to the left of the fine spinor. The transformed variations are

\[
\begin{aligned}
 Q_\xi\psi_x&=-g^{-1}\gamma(F(V;x))\xi_x
                         -R_x^T(Q_\xi R_x)\psi_x,\\
 Q_\xi V_{xy}&=\Omega_x^{-1}(Q_\xi U_{xy})\Omega_y
 -\Omega_x^{-1}(Q_\xi\Omega_x)V_{xy}
 +V_{xy}\Omega_y^{-1}(Q_\xi\Omega_y).
\end{aligned} \tag{10}
\]

The intermediate frame contributions in a complete clover path
telescope; its two remaining endpoint contributions are exactly those
cancelled in (9). The gamma matrices act on the complete spinor and
commute with the color rotation. Thus (9) applies to every current in
(2), every source row, every timeslice sum, and every centered
difference. It also applies at the forest root, whose rotation is the
identity. Differentiating the larger source family in (7) still retains
the full variation of its colored factor.

## 3. Actual full-compact curvature moments at identity coarse center

At `bar U=I`, the stationary coordinate in the actual-law theorem is
exactly zero for every admitted mass. Indeed the full lifted action is
invariant under simultaneous color conjugation, whereas its stated
strict quadratic stability gives a unique minimum. The minimum must
be fixed by every adjoint rotation. Each of its three-component link
coordinates is therefore zero.

Use the actual real coordinates `u=g z`. The cited theorem gives,
with all Haar boundaries and the rough complement included,

\[
 \mathbb E_{\rm av}\exp(t_0|z_e|^2)\le B,
 \qquad t_0=\frac1{122688\pi^2},\qquad B\ge1.
 \tag{11}
\]

The actual fine coordinates use `exp(i u_e dot sigma/2)`; their
sign is opposite to the generator convention in (1). The exact real
Duhamel formula gives `||exp(i u_e dot sigma/2)-I||<=|u_e|/2`.
Telescoping the four factors of
each clover leaf, and keeping both its orientations, gives

\[
 |F_{\mu\nu}(x)|
 \le\frac g4\sum_{p\in\operatorname{clover}_{\mu\nu}(x)}
                            \sum_{e\in p}|z_e|.
 \tag{12}
\]

The norm on the left is the Euclidean norm of its full adjoint color
vector; `|F|=2||F||` for a real anti-Hermitian SU(2) curvature.
Forest links have zero coordinate and may be included in this sum.
Each plane has sixteen edge occurrences and hence total weight four.
The sum of all six planes has total weight twenty-four; the three
electric planes have total weight twelve.

For every integer `k>=1`, (11), the nonnegative exponential series,
and Jensen's inequality give respectively

\[
 \mathbb E|z_e|^{2k}\le\frac{k!B}{t_0^k},\qquad
 \mathbb E|z_e|^2\le\frac{\log B}{t_0}.
 \tag{13}
\]

Minkowski's and Hölder's inequalities require no independence.
Consequently, for any `2k` prescribed current rows, at arbitrary
positions, their full row norms obey

\[
 \mathbb E_{\rm av}\prod_{j=1}^{2k}\|O_j\|_{\rm row}
 \le g^{2k}\left(\prod_{j=1}^{2k}w_j\right)
                                      \frac{k!B}{t_0^k}.
 \tag{14}
\]

Here the numerical weights are `w_j=24` for `chi` or `S_mu`, and
`w_j=12` for `T_0`. A specified full output spinor row is meant;
all four rows remain in the source functional. For an original sum
of rows with coefficients, multiply the corresponding weight by
the sum of their absolute coefficients. This keeps every spatial
site and both terms of every centered difference. In particular
`chi_t` and `(partial_0^c S_0)_t` have weight `24 V_s`,
`(partial_0^c T_0)_t` has weight `12 V_s`, and the original probe
`chi(0)` has weight `24`.

The sharper two-row and local-square bounds are

\[
\begin{aligned}
 \mathbb E\|O_1\|_{\rm row}\|O_2\|_{\rm row}
 &\le g^2w_1w_2\frac{\log B}{t_0},\\
 \mathbb E\sum_{\mu<\nu}|F_{\mu\nu}|^2
 &\le96g^2\frac{\log B}{t_0},\\
 \mathbb E\sum_{i=1}^3|F_{0i}|^2
 &\le48g^2\frac{\log B}{t_0}.
\end{aligned} \tag{15}
\]

For an arbitrary positive number `p` of physical rows, replace
`k! B/t_0^k` in (14) by
`(ceil(p/2)! B)^(p/(2 ceil(p/2))) / t_0^(p/2)` and use `g^p`
and `p` weights. This follows from the higher even moment in (13)
and is useful for mixed coefficients with colored source tags.

The six-plane clover union has 56 different unoriented positive-link
representatives and 33 vertices. The electric union has 32 links and
21 vertices. The counts can decrease on a small periodic quotient;
the stated upper bounds continue to hold. All endpoints lie within
distance two of the current insertion. A local polynomial support
therefore costs at most `exp(33 a)` or `exp(21 a)` at support
exponent `a`. Summing all translates through a root costs at most
33 or 21, respectively. These are the original local source supports,
not a claimed connected support estimate after full gauge integration.

For example, (12) gives the entirely included local rough tail

\[
 \mathbb P_{\rm av}\!\left(
       \sum_{\mu<\nu}|F_{\mu\nu}(x)|>\epsilon\right)
 \le56B\exp\!\left[-\frac{t_0\epsilon^2}{576g^2}\right]
 \qquad(\epsilon>0).
 \tag{16}
\]

No restriction to the event complementary to (16) is made.

## 4. Every term of the original current Ward mark

The exact variation of the first current is

\[
 gQ_\xi\chi
  =\sum_a g\gamma(Q_\xi F^a)\lambda^a
                      -\sum_a\gamma(F^a)^2\xi.
 \tag{17}
\]

For `S_mu` insert its original `gamma_mu` between the two factors;
for `T_0` its first factor is `sum_i gamma_i F_0i^a`.
The first term in (17) contains exactly two fine spinors after (3)
is inserted, and an explicit factor `g^2`. For every oriented
occurrence the path differentiation is

\[
 Q_\xi U_e=v_eU_e,\qquad
 Q_\xi U_e^{-1}=-U_e^{-1}v_e,\qquad
 Q_\xi U_p^{-1}=-U_p^{-1}(Q_\xi U_p)U_p^{-1}.
 \tag{18}
\]

All ordered prefixes and suffixes stay in (18); the second identity
also fixes the endpoint used by a backward link.

Here is an explicit complete canonical coefficient price. Give every
fine Majorana generator a temporary coefficient weight `h_f`, and
every coefficient of the full parameter `xi` weight one. This is
only a way of recording a polynomial inequality, not a field change.
A unitary four-by-four matrix has entrywise absolute sum at most
eight; a real three-by-three rotation has sum at most `3 sqrt(3)`.
Using `||T_a||=1/2`, (3) gives for each link

\[
 \|v_e\|_{\text{matrix coefficients}}
                    \le6g h_f(1+\sqrt3).
 \tag{19}
\]

For a traceless two-by-two coefficient matrix, its full color
coefficient sum is at most `2 sqrt(3)` times its operator norm.
The factors `1/8`, two inverse orientations, sixteen edge occurrences,
and the final complete spinor contraction therefore give

\[
\begin{aligned}
 \|Q_\xi F_{\mu\nu}\|_{\text{color coefficients}}
 &\le48\sqrt3(1+\sqrt3)g h_f,\\
 \left\|\sum_a g\gamma(Q_\xi F^a)\lambda^a\right\|
 &\le2304\sqrt3(1+\sqrt3)g^2 h_f^2.
\end{aligned} \tag{20}
\]

These norms sum all four output spinor positions and every open
parameter coefficient. `S_mu` has the same bound; `T_0` has half.
All spinors at the neighboring link endpoints and their thermal
signs remain. Multiplication of complete polynomials bounds also
every coincident contraction; no diagonal term is removed.

The bosonic part can be bounded more sharply than the square of the
sum of plane norms. Define `gamma_5=gamma_0 gamma_1 gamma_2 gamma_3`,
the unchanged complete Clifford product. The exact identity is

\[
\begin{aligned}
 -\sum_a\gamma(F^a)^2\xi
  ={}&\left[\sum_a\sum_{\mu<\nu}(F_{\mu\nu}^a)^2\right]\xi\\
 &-2\sum_a\left(F_{01}^aF_{23}^a-F_{02}^aF_{13}^a
                           +F_{03}^aF_{12}^a\right)\gamma_5\xi.
\end{aligned} \tag{21}
\]

Both terms in (21) remain. The scalar inequality used here is exactly
`|2 sum_a(F01^a F23^a-F02^a F13^a+F03^a F12^a)|`
`<=sum_(a,mu<nu)(F_mu nu^a)^2`. Since
the identity matrix has entry sum four and `gamma_5` has entry sum
at most eight, the complete spinor coefficient sum is at most
`12 sum_(a,mu<nu) (F_mu nu^a)^2`.
Also `||gamma(F^a)||^2<=2 sum_(mu<nu)(F_mu nu^a)^2`.
For `S_mu`, multiplication by the unitary `gamma_mu` and the full
matrix entry bound give sixteen times this sum of squares.
For `T_0`, the exact spatial Clifford identity gives
`||sum_i gamma_i F_0i^a||^2=sum_i(F_0i^a)^2`; Cauchy--Schwarz and
(15) give its indicated bound below.

The resulting complete actual-law prices are

| Original mark | Quadratic-spinor coefficient divided by `g^2 h_f^2` | Mean bosonic coefficient divided by `g^2 log(B)/t_0` |
|---|---:|---:|
| `g Q_xi chi` | `2304 sqrt(3)(1+sqrt(3))` | `1152` |
| `g Q_xi S_mu` | `2304 sqrt(3)(1+sqrt(3))` | `1536` |
| `g Q_xi T_0` | `1152 sqrt(3)(1+sqrt(3))` | `768` |

For `2k` additional physical rows, Hölder at exponent `2k+2`
replaces `log(B)/t_0` in the bosonic column by
`(k+1)! B/t_0^(k+1)`, and multiplies by their `g^(2k)` and
all their numerical weights. The quadratic-spinor column instead
uses `k! B/t_0^k`, with the value one at `k=0`.
This retains every source degree and every original Ward term of
the physical source. It does not replace the action or kernel Ward
variation, whose separate terms remain in the exact identity.

## 5. Complete retained saturation and every physical source degree

Use the separately authored theorem
[`complete_physical_saturation.md`](../saturation/complete_physical_saturation.md).
Its constants and full-coefficient inequality are

\[
 M=2592,\qquad q=1-\frac{2592}{544242241},\qquad
 |P_{m,R}(U)|\le\mathcal W_f(U,m)
       M^kq^{\max(6V_c-k,0)}\prod_{j=1}^{2k}\|R_j\|.
 \tag{22}
\]

The left side is the complete ordered `2k`-row physical coefficient,
after both fine and retained Berezin integrations. Its proof retains
the source-source contact and is polynomial through every physical
zero. Its exact retained change `zeta=sqrt(3) chi` has
`d chi=3^(6 V_c) d zeta`, cancelling the original `3^(-6 V_c)`.
Thus (22) is relative to `W_f`, and the following inequalities are
relative to `H_lift`. Relative to the unsaturated zero-retained-field
body, they would carry an additional `3^(6 V_c)`.

Integrate (22) against precisely the positive gauge/kernel weight
in (4). Combining with (14) gives for every `k>=1`

\[
 \boxed{\quad
 \frac{|\text{complete integrated physical }2k
                      \text{-source coefficient}|}{H_{\rm lift}}
 \le M^kq^{\max(6V_c-k,0)}g^{2k}
        \left(\prod_{j=1}^{2k}w_j\right)\frac{k!B}{t_0^k}.
 \quad} \tag{23}
\]

For two rows, replace `B` by `log B`. The source-empty coefficient
is bounded by `q^(6 V_c)`. The odd-source coefficients vanish after
the complete even-dimensional Berezin integral. These facts are
identities or bounds of the full polynomial, not modifications of it.

For the entire physical source exponential, let the numerical sum
`A_source=sum_r rho_r w_r` record all its prescribed source radii
and original row weights. Absolute source degree `2k` is bounded
by (23) times its full elementary symmetric sum of weights, which
is at most `A_source^(2k)/(2k)!`. Since
`k!/(2k)!<=1/k!` and
`q^max(6 V_c-k,0)<=q^(6 V_c-k)`, the complete finite polynomial obeys

\[
 \boxed{\quad
 \frac{\|\text{complete saturated physical source polynomial}\|_\rho}
                         {H_{\rm lift}}
 \le q^{6V_c}\left[
 1+B\left\{\exp\left(\frac{M g^2 A_{\rm source}^2}{t_0q}\right)-1\right\}
                                      \right].\quad}
 \tag{24}
\]

The exponential on the right is just an upper bound; the exact
source polynomial still terminates at its full degree. Every positive
prescribed radius is allowed in this finite inequality. For the
sixteen original Ward tags at their common radius `rho`, with the
four original spinor slots on each current/probe,

\[
                         A_{\rm source}=\rho(240V_s+96).
 \tag{25}
\]

For the original six Ward numerators themselves, keep `t=N/3`,
`N>=6`, `3|N`, the complete probe, and the two original unitary
trace contractions `C` and `C gamma_0`. Resolve each trace into its
four full spinor rows and absorb the unitary contraction into one
of them. If a hat denotes the unnormalized original integral, (15)
and (22) give all six bounds

\[
\begin{aligned}
 \frac{|\widehat s_i|}{H_{\rm lift}},\quad
 \frac{|\widehat c_i|}{H_{\rm lift}}
 &\le2304M q^{6V_c-1}g^2\frac{\log B}{t_0}V_s,\\
 \frac{|\widehat\tau_i|}{H_{\rm lift}}
 &\le1152M q^{6V_c-1}g^2\frac{\log B}{t_0}V_s,
 \qquad i=1,2 .
\end{aligned} \tag{25a}
\]

The centered difference retains both time slices with coefficient
one half. Equation(25a) is conditional on the identity coarse field;
its denominator is still `H_lift`, not the physical partition.

This explicitly records the timeslice-volume cost.

For a complete `g Q_xi O` insertion and `2k` further physical rows,
use its quadratic-spinor and bosonic prices from the table in Section4.
In the quadratic term replace `M^k q^max(6 V_c-k,0)` in (23)
by `M^(k+1) q^max(6 V_c-k-1,0)`; in the bosonic term keep it.
Replace the curvature moments by the exact ones specified after the
table. In particular the complete unaccompanied mark has bound

\[
 \boxed{\quad
 \frac{\|\text{complete integrated }gQ_\xi O\|}{H_{\rm lift}}
 \le g^2q^{6V_c}\left[
 \frac{M}{q}\,(\text{quadratic column})
       +\frac{\log B}{t_0}\,(\text{bosonic column})\right].
 \quad} \tag{26}
\]

With the entire physical source exponential still present, put
`x=M g^2 A_source^2/(t_0 q)`. The same all-degree sum gives

\[
\begin{aligned}
 \frac{\|\text{complete integrated }(gQ_\xi O)
                       e^{\sum_r\eta_rO_r}\|_\rho}{H_{\rm lift}}
 \le g^2q^{6V_c}\Bigg[&\frac{M}{q}(\text{quadratic column})
                                      \{1+B(e^x-1)\}\\
 &+\frac{\text{bosonic column}}{t_0}
                         \{\log B+B[(1+x)e^x-1]\}\Bigg].
\end{aligned} \tag{27}
\]

Indeed `(k+1)!/(2k)!<=(k+1)/k!`. The exact full variation of the
source exponential is
`g Q_xi exp(sum eta_r O_r)=-exp(sum eta_r O_r) sum eta_r g Q_xi O_r`.
Summing (27), with each original coefficient and radius, bounds
every term of that identity. There is no source truncation.

If colored tags or further complete canonical polynomial spectators
are present, retain all their coefficients and use (22) for their
additional rows as well. Each additional canonical fine row costs
`sqrt(M/q)` after taking out `q^(6 V_c)`. Thus a complete spectator
polynomial is priced by its entire canonical coefficient sum with
weight `(M/q)^(degree/2)`, including its scalar and saturated terms.
For gauge-dependent coefficients, take their supremum on the full
original compact fine domain, or keep this complete sum inside the
same expectation in (4).
For a colored linear source exponential this spectator price is at
most `exp(sqrt(M/q) sum_j rho_j)`; all original radii remain unchanged.
Mixed coefficients with an odd number of physical rows are bounded
separately using the arbitrary-`p` moment after (15). The even-only
bound (24) is not multiplied by this colored factor to bound those
mixed coefficients. A convenient bound on the **whole** mixed-source
polynomial, retaining every parity, is

\[
 \frac{\|\text{complete saturated mixed-source polynomial}\|_\rho}
                         {H_{\rm lift}}
 \le q^{6V_c}B\exp\left[
 \sqrt{\frac Mq}\sum_{j\ {\rm colored}}\rho_j
                  +\frac{M g^2 A_{\rm source}^2}{4t_0q}\right].
 \tag{27a}
\]

To prove it, divide the full nonnegative linear combination of
`|z_e|` in (12) by its total weight `A_source`. Jensen's inequality
for the square and then for the exponential bounds the mean of its
`exp(t_0 times square)` by `B`, using (11) for every link. Young's
inequality gives the second exponential term in (27a). The case
`A_source=0` follows directly without this division.
This accounts for every mixed coefficient of the full source family.
For a marked mixed coefficient with `p` physical rows, use the same
arbitrary-`p` moment for the quadratic-spinor part of its Ward mark,
and the arbitrary-`p+2` moment for its bosonic part. All colored rows
and their factors from (22) remain. Only the total fine-fermion parity
determines which saturated coefficients vanish.
A uniform contraction at
canonical radius two is not inferred from this larger coefficient
price.

## 6. Original mass marks, with their complete finite sum

The physical currents in (2) and the polynomial `g Q_xi O` have no
explicit mass dependence. Differentiation of their unnormalized
original integral inserts the entire mass polynomial

\[
 -\frac12\sum_y\lambda(y)^TC\lambda(y).
 \tag{28}
\]

The local unitary skew charge form has six unit pairs at each fine
site. Expanding the complete mass exponential, its degree-`j` Taylor
coefficient is bounded using `binom(6V,j)` choices of pairs. Each
pair adds two rows to (22). Therefore an order-`j` mass derivative
of a `2k`-row unnormalized coefficient has the bound (23), with

\[
 M^kq^{\max(6V_c-k,0)}
 \quad\hbox{replaced by}\quad
 j!\binom{6V}{j}M^{k+j}
                          q^{\max(6V_c-k-j,0)}.
 \tag{29}
\]

Every mass pair and every overlap with a physical source is retained;
overlap can only lower this upper bound. The exact polynomial vanishes
at orders exceeding its full available Grassmann degree. For the
quadratic part of a Ward mark use `k+1` in place of `k`; its bosonic
part still uses `k`. The same full moment factors occur. Formula (29)
normalizes by the real *base* `H_lift`; differentiation of a moving
normalizer is treated next, not omitted.

## 7. One common positive mass/coarse response domain

Use PR173 science
[`joint_mass_coarse_domain.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/94e92ae5657274ee132779de563dae700ac32a1a/n1/research/cliff40_20261126/16/mass_response/joint_mass_coarse_domain.md),
blob `4f43d20d6cd9db127f2ba5cfa0c671c7eb46a02c`, at the same identity
coarse center and the same real base mass. Retain its positive mass
radius `r_m`, coarse radius `sigma_coarse(g)`, and positive exponent
`b`, on the intersection with the actual moment domain. All original
source radii and retained radius two remain as in that theorem.

The exact original-variable coarse-kernel ratio has complete Taylor
majorant per coarse edge at most

\[
 \tau=\frac4{g^2}\{e^{3\sigma_{\rm coarse}(g)/2}-1\}
 =\min\left\{\frac12,\frac{b}{16B_{\rm response}}\right\}.
 \tag{30}
\]

There are `4 V_c` coarse edges; its complete exponential therefore
costs `exp(4 V_c tau)`. The mass series (29), using the larger
`q^(6 V_c-k-j)` to include every order, costs
`(1+M r_m/q)^(6 V)` in addition to the unshifted all-degree bounds.
These are full absolute power-series bounds on the original-variable
integral, not probability estimates under a complex measure.

PR173 equation(17), after subtracting the base scalar coefficient,
bounds the complete rooted logarithm of
`H_lift(m+delta,bar U(a))/H_lift(m,I)` by `b/2`. Summing over
all coarse roots gives the global bound `b V_c/2`. Its reciprocal
therefore has complete coefficient norm at most `exp(b V_c/2)`.
The original-variable ratio freezes the real stationary coordinates,
whitening and every external reference factor at the base point;
all mass and coarse displacement is inside that ratio. Thus no
unwritten moving-reference scalar multiplies this normalizer.
Consequently every bound in Section5 extends to the entire joint
mass/coarse series normalized by its **moving** `H_lift`, multiplied
by the fully displayed factor

\[
 \boxed{\displaystyle
 \left(1+\frac{M r_m}{q}\right)^{6V}
                \exp\{(4\tau+b/2)V_c\}.}
 \tag{31}
\]

At mass order `j` and coarse multi-index `alpha`, the corresponding
derivative costs an additional
`j! alpha! r_m^(-j) sigma_coarse(g)^(-|alpha|)`.
All source degrees remain summed. This is an explicit common-law
extension, including the denominator derivative. Its volume factor
is not discarded or called uniform. It does not prove a new marked
connected estimate with the same rooted bound `b/2`.

## 8. What the new estimate removes, and what still remains

The previously established
[`complete_canonical_curvature_bound.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a4d470c9c68d30df6db51bd42ad8749dffe54de9/n1/research/stage41_physical_20261125/sources/complete_canonical_curvature_bound.md),
blob `7bbf024e35356c1d63e24b2407fa0429185188c0`, already bounds the
full physically normalized canonical functional with one or two
curvature factors. Its volume-independent signed-mass estimate is
limited to a shallow negative window. The new ingredients here are
the exact physical-source moving-frame cancellation, all curvature
degrees and full original Ward-source marks on the actual first law,
and their combination with complete retained saturation throughout
the original signed interval. Equations(23)--(31) do not repeat that
earlier physical-normalizer theorem.

The orbit cancellation removes an artificial obstruction specific to
uncontracted colored sources. It does not supply a small compact
supremum: the bosonic term in (21) is independent of `g` at a fixed
nonflat field. For example take only the outer edge from `x+0` to
`x+0+1` nontrivial, with Hamilton quaternion `(3/5,0,0,4/5)`
in the convention `U=q_0 I-i q dot sigma=q_0 I+2 q^a T_a`,
so its matrix is exactly `(3/5) I-(4i/5) sigma_3`, with all other
links identity. At `x`, `F_01^3=2/5` and the other clovers vanish,
so the bosonic term of `g Q_xi chi` is exactly `(4/25) xi`.
It cannot be bounded by a uniform constant times `g^2` as `g` tends
to zero. A fixed fine-gauge analytic radius has the same obstruction.
At a nonflat stationary coarse center, the deterministic curvature
`F(U(v))` also remains in (12); a pure `g` gain is then unjustified.

Nor does (24) lower-bound the signed raw current determinant
`c_1 tau_2-c_2 tau_1`. Each individually normalized current coefficient
divides by `Z_conditional/H_lift`, but this common factor cancels
exactly from the original Ward mass ratio. B08 may therefore compare
equally `H_lift`-scaled raw current determinants without an additional
quantitative partition-function lower-bound prerequisite. The original
physical gauge integral still includes every coarse gauge field and
its nonadmitted complement, also when those raw numerators are used.
The upper bounds, even with `q^(6 V_c)`, establish neither the raw
determinant margin nor this coarse-complement comparison.
A connected marked estimate is also needed
to replace the explicit volume cost in (31) when the desired
application requires uniform mass/gauge response.

The original PR75 Ward condition, its electric and magnetic channels,
the full Wilson defects, and the fixed-output mass/coupling response
remain unchanged. In particular the current PR172 defect inventory
does not already control the two interacting mixing coefficients.
No full-C15 prerequisite is added to B08. Accepted Wilson score40
and B08 open are preserved.

## 9. Exact finite verification

`verify_physical_ward_sources.py` checks all four clover paths in all
six planes, the 56-link/33-vertex and 32-link/21-vertex counts, exact
rational quaternion gauge covariance, every link/color directional
derivative in those paths, the moving-frame contraction, and the
complete four-by-four Clifford identity(21). It also checks the
full compact nonflat example and the factorial inequalities used in
the complete source and mass sums. The executable contains no
floating-point arithmetic. Its certificate states the exact finite
checks and the source hashes; it does not simulate the actual
probability law or certify the missing physical denominator.

**Signed:** ChatGPT, GPT-6 Astra Pro, `b08_new_scope` agent,
under Li Botao.
