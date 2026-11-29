# A shared current-normalized error bound for the complete one-slice block

Author: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Input: PR 222, `e0af6b5b5d20183686d12ec51de5a99071bc8364`.
Route: original theta-zero Wilson–Majorana B08.3, Issue 149.

This theorem controls the error of a specified finite evaluation of the
exact block, after all remaining original integrations. It supplies no
signed central value and no tuned mass. The exact Pfaffian, all source
coefficients and their remainders remain in the equality being enclosed.

## 1. The original quantities and the finite evaluation

Keep `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592` and `beta=4 log N`.
The hats are the original unnormalized amplitudes. In particular

\[
 \widehat c_2=Z_Nc_2>0,\qquad
 P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
 \qquad
 \widehat\delta=\widehat c_1\widehat\tau_2
                      -\widehat c_2\widehat\tau_1.                 \tag{1}
\]

Each product has two independently integrated full histories. Its square
has four. The two desired normalized quantities are exactly
`P/hat c_2^2` and `hat delta/hat c_2^2`.

Use the companion exact slice-one block. Subscripts `f` and `r` mean its
complete fine slice and all retained original Majorana variables.
The skew matrix is `A=CD_W`; the exact retained matrix is

\[
 A_{\rm retained}=A_{rr}-A_{rf}D_{ff}^{-1}C_f^{-1}A_{fr}.          \tag{2}
\]

All original source rows in (1) have zero fine-fermion part. The probe's
clover coefficients still depend on the fine gauge links and stay inside
their integration. The exact action, original gauge weight and all
sources are those of `../inputs/current_and_ward.md`.

For the spatial hopping operator on the fine slice, use the explicit
expression

\[
 H=\frac12\sum_{i=1}^3
       [(1-\gamma_i)T_i+(1+\gamma_i)T_i^\dagger],\qquad
 D_{ff}=(4+m)I-H.                                             \tag{3}
\]

The shifts include every spatial site, spinor and adjoint color.
The companion block proof establishes `||H||<=3` and both temporal
cross-block norms equal to one. For a positive integer `L`, a superscript
`[L]` means the following finite evaluation, with its full tail enclosed:

\[
 (D_{ff}^{-1})^{[L]}
 =\sum_{j=0}^{L-1}\frac{H^j}{(4+m)^{j+1}},                       \tag{4}
\]
\[
 \left(\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}
 \right)^{[L]}
 =(4+m)^{6N^3}
 \exp\left[-\frac12\sum_{j=1}^{L-1}
             \frac{\operatorname{Tr}H^j}{j(4+m)^j}\right].       \tag{5}
\]

The empty sum in (5) is zero. The branch and orientation in (5) are fixed
by the original positive scalar matrix and the convergent logarithmic
series. The exact oriented fine Pfaffian equals (5) times the exponential
of the complete remaining logarithmic series. Thus its phase and tail
are accounted for, including at negative bare mass in the original cap.

Replace only the fine inverse in (2) by (4) to obtain
`A_retained^[L]`. Define each `hat c_i^[L], hat s_i^[L], hat tau_i^[L]`
by the same complete retained Berezin and full original Haar integrals,
using (4)–(5) and the unchanged original source rows. No remaining gauge
integral or retained Pfaffian is declared evaluated by this definition.
The superscripts on `P^[L]` and `hat delta^[L]` mean the same two products
as (1), formed from these readouts with two independent histories.

The charge-conjugation identity `H^T C_f=C_f H` implies that
`(D_ff^-1)^[L] C_f^-1` is skew. Therefore every retained matrix on the
straight segment between (2) and its finite evaluation is skew. No full
retained inverse is assumed anywhere below.

## 2. Fine tails and uniform matrix bounds

Throughout the complete mass cap,

\[
 \frac3{4+m}\le\frac{7776}{10367}<\frac45,
 \qquad
 \frac1{1+m}\le\frac{2592}{2591}<2.                            \tag{6}
\]

The convergent geometric and logarithmic series give

\[
 \|D_{ff}^{-1}-(D_{ff}^{-1})^{[L]}\|
 \le\frac{2592}{2591}
       \left(\frac{7776}{10367}\right)^L
 <2\left(\frac{7776}{10367}\right)^L,                         \tag{7}
\]
\[
 \left|\log\frac{
      \operatorname{Pf}A_{ff}/\operatorname{Pf}C_f}
      {(\operatorname{Pf}A_{ff}/\operatorname{Pf}C_f)^{[L]}}
       \right|
 \le\frac{6N^3}{L(1-7776/10367)}
             \left(\frac{7776}{10367}\right)^L
 <25N^3\left(\frac{7776}{10367}\right)^L.                      \tag{8}
\]

The logarithm in (8) is precisely the convergent tail from (5), not a
separately chosen multivalued logarithm. Its bound uses
`6*10367/2591<25` and `L>=1`.

The complete original matrix satisfies `||D_W||<=8+1/2592`, the fine
matrix satisfies `||D_ff||<=7+1/2592<8`, and (4) has norm at most
`2592/2591`. Hence

\[
 \|A_{\rm retained}\|,\ \|A_{\rm retained}^{[L]}\|
 \le 8+\frac1{2592}+\frac{2592}{2591}<10,                     \tag{9}
\]
\[
 \|A_{\rm retained}-A_{\rm retained}^{[L]}\|
 \le2\left(\frac{7776}{10367}\right)^L,
 \qquad
 \left|\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}\right|
 \le8^{6N^3}.                                               \tag{10}
\]

These bounds hold before any gauge integration, with no assumption on
invertibility of the retained or full physical matrices.

## 3. Complete two-source Berezin polynomial bound

Here the retained matrix has size `12(N-1)N^3`. For two full source rows
`F_1,F_2`, the ordered Berezin coefficient is a polynomial of degree
`6(N-1)N^3-1` in that skew matrix. Its bound is

\[
 \left|\int d_C\lambda_r\,
     e^{-\lambda_r^TA\lambda_r/2}
     (F_1\lambda_r)(F_2\lambda_r)\right|
 \le \|F_1\|\|F_2\|\|A\|^{6(N-1)N^3-1}.                    \tag{11}
\]

For two skew matrices of norm at most ten, it follows that

\[
\begin{aligned}
 &\left|\int d_C\lambda_r\,
  \left(e^{-\lambda_r^TA\lambda_r/2}
       -e^{-\lambda_r^TA^{[L]}\lambda_r/2}\right)
       (F_1\lambda_r)(F_2\lambda_r)\right|\\
 &\quad\le
 [6(N-1)N^3-1]\|F_1\|\|F_2\|
       \|A-A^{[L]}\|\,10^{6(N-1)N^3-2}.                     \tag{12}
\end{aligned}
\]

For completeness, the polynomial proof is as follows. A unitary change
of all integration coordinates places the two source rows in their
two-dimensional span. Their exterior product has norm at most
`||F_1||||F_2||`. Berezin extraction then gives the complementary skew
Pfaffian, of size `12(N-1)N^3-2`. This is an exact coefficient identity,
with every original integration variable retained. Its absolute value
is bounded by the matrix norm to half its size, using
`Pf(A)^2=det(A)`.

For the derivative, apply the unitary skew-congruence normal form to
that complementary matrix. The positive block parameters are its paired
singular values. The directional derivative of its Pfaffian contains
one term for each of its `6(N-1)N^3-1` pairs. Each term is a perturbation
entry, of modulus at most the perturbation norm, times all the other
block parameters. Every parameter is at most ten. This gives precisely
the coefficient and power in (12), after integration along the straight
segment. Singular matrices follow either directly from the polynomial
formula or by continuity. No division by a vacuum Pfaffian occurs.

The only external linear-algebra input is the full unitary congruence
normal form for a complex skew matrix, including its zero blocks:
D. C. Youla, *A normal form for a matrix under the unitary congruence
group*, Canadian Journal of Mathematics 13 (1961), 694–704,
[Corollary 2](https://doi.org/10.4153/CJM-1961-059-8).
The source bound and perturbation estimate above are derived here.

## 4. Original clover and complete readout constants

The original clover formula has four terms `(U_p-U_p^-1)/8`.
Thus its fundamental matrix norm is at most one. With the original
generators `T_a=-i sigma_a/2`, the Euclidean norm of its three real
color coefficients is at most two. Each Clifford product in a plane
has norm one. There are six planes in `chi` and `S_0`, and three in
`T_0=gamma_0 chi^E`. Consequently their complete local four-output
row matrices have norms at most

\[
 \|F_\chi(x)\|\le12,\qquad
 \|F_{S_0}(x)\|\le12,\qquad
 \|F_{T_0}(x)\|\le6.                                       \tag{13}
\]

The spatially summed rows have disjoint input coordinates at distinct
sites, so their norms are at most the corresponding constant times
`N^(3/2)`. The two rows of a centered time difference also have disjoint
input supports. Hence their norms obey the same upper constants
`12 N^(3/2)` and `6 N^(3/2)`; using their smaller factors is unnecessary.
The point probe has norm at most twelve.

The two original charge/spin readouts use unitary matrices `C` and
`C gamma_0` of size four. Applying (11) to all four output directions,
or equivalently using the trace norm of either readout matrix, costs
at most a factor four. For each of the original six raw scalar readouts,

\[
 |\widehat c_i|,\ |\widehat s_i|,\ |\widehat\tau_i|
 \le576N^2\,10^{6N^4},\qquad i=1,2.                         \tag{14}
\]

Indeed the sharper intermediate bound is
`576 N^(3/2) 8^(6N^3) 10^(6(N-1)N^3-1)`.
The full Haar measure has mass one and the original Wilson gauge weight
lies between zero and one. The oriented normalization `Pf(C)` has
modulus one. These facts prove (14) after every original integration.
They do not interpret the signed source integrand as a probability.

Assume temporarily that the last bound in (8) is at most one. Then
`exp(|tail|)<=3` and `|exp(tail)-1|<=3|tail|`. Combining (8), (10),
(12), and (13), including the change in the fine Pfaffian, gives for
each one of the same six amplitudes

\[
\boxed{
 |\widehat a-\widehat a^{[L]}|
 \le576N^2\,10^{6N^4}\,6N^4
                   \left(\frac{7776}{10367}\right)^L,
 \quad a\in\{c_1,c_2,s_1,s_2,\tau_1,\tau_2\}.}              \tag{15}
\]

Here `a` selects an original readout, not a new observable. The exact
coefficient arithmetic before rounding is

\[
 3\cdot25N^3+3\cdot\frac{6N^4}{10}\cdot2
 =75N^3+\frac{18}{5}N^4
 \le\frac{341}{60}N^4<6N^4.                                \tag{16}
\]

Equation (15) encloses the total fine-evaluation error of the full
integrated original readout, including its signed Pfaffian, rather than
only an unsewn fine inverse. Each approximate source is still integrated
against every original gauge variable.

## 5. The same physical current denominator

The inherited complete-current lower bound is an input theorem,
not new credit. Its original normalization gives

\[
 \widehat c_2=Z_Nc_2
 \ge\frac1{N^3}e^{-(2200N-6800)N^3}
             \beta^{-64(N-3)N^3}
 \ge\frac1{N^3}e^{-2200N^4}\beta^{-64N^4}.                   \tag{17}
\]

Its exact source and physical-space hypotheses are retained. See
`../inputs/complete_current_absolute_normalization.md`, equation (3),
input Git blob `ee87acb2932d1e72a5e80942dcbd982323f8d115`.

We give the common quotient calculation explicitly. Let `M` be a common
upper bound for the six raw amplitudes, `h` a strictly positive lower
bound for the original `hat c_2`, and `e` their common absolute error.
These three letters are used only in this elementary inequality. If
`M>=h`, `e/M<=1` and `e<=h/2`, the error of either two-product numerator
is at most `4Me+2e^2<=6Me`. The computed numerator has modulus at most
`2(M+e)^2<=8M^2`. The current-square difference has modulus at most
`e(2 hat c_2+e)<=5 hat c_2 e/2`, and the computed denominator has
modulus at least `hat c_2^2/4`. Therefore

\[
\begin{aligned}
 \left|\frac{P}{\widehat c_2^2}
       -\frac{P^{[L]}}{(\widehat c_2^{[L]})^2}\right|
 &\le\frac{6Me}{h^2}+\frac{80M^2e}{h^3}
 \le128\left(\frac Mh\right)^3\frac eM,\\
 \left|\frac{\widehat\delta}{\widehat c_2^2}
       -\frac{\widehat\delta^{[L]}}
                   {(\widehat c_2^{[L]})^2}\right|
 &\le128\left(\frac Mh\right)^3\frac eM.                    \tag{18}
\end{aligned}
\]

The two-copy products and their product errors are all present. This
conservative estimate is available on either route; the companion
signed calculation retains their correlations before applying bounds.

## 6. Explicit depth on the prescribed trajectory

Let `p` be any nonnegative integer specifying the requested absolute
accuracy in the two current-normalized quantities. Choose the integer
depth

\[
\boxed{
 L_N=\left\lceil5\left[
 N^4\bigl(6700+192\log\beta_N\bigr)
 +(p+20)\log N\right]\right\rceil,
 \qquad\beta_N=4\log N.}                                   \tag{19}
\]

All logarithms are natural. This is a declared finite evaluation depth,
not a new physical scale or change of coupling. Since
`log(5/4)>=1/5`, (6) implies

\[
 \left(\frac{7776}{10367}\right)^{L_N}
 \le e^{-L_N/5}
 \le e^{-N^4(6700+192\log\beta_N)}N^{-(p+20)}.               \tag{20}
\]

Insert in (18) the actual choices from (14), (15), and (17):

\[
 M=576N^2 10^{6N^4},\qquad
 h=N^{-3}e^{-2200N^4}\beta_N^{-64N^4},\qquad
 \frac eM=6N^4\left(\frac{7776}{10367}\right)^{L_N}.          \tag{21}
\]

The whole right side of (18) is at most

\[
\begin{aligned}
 &768\cdot576^3\,N^{19}
 e^{N^4(6600+18\log10+192\log\beta_N)}
 \left(\frac{7776}{10367}\right)^{L_N}\\
 &\quad\le146767085568\,N^{-(p+1)}
                e^{-N^4(100-18\log10)}\\
 &\quad< N^{7-p}e^{-46N^4}\le N^{-p}.                       \tag{22}
\end{aligned}
\]

The exact last checks are

\[
146767085568<36^8=2821109907456,\qquad
\log10<3,\qquad7\log N\le7N\le46N^4.                      \tag{23}
\]

There is no bootstrap assumption in this estimate. Equations (20)–(22)
first give `768 N^4 (M/h)^3 q^L <= N^-p`, with `q=7776/10367`.
Since `M/h>=1`, they imply both

\[
25N^3q^L\le\frac{25}{768N}<1,\qquad
 e/h\le\frac1{128(M/h)^2}\le\frac1{128}<\frac12.             \tag{24}
\]

Thus the tail and denominator hypotheses used in (15) and (18) hold.
Consequently the theorem is

\[
\boxed{\begin{gathered}
 |\widehat c_2^{[L_N]}-\widehat c_2|<\tfrac12\widehat c_2,\\
 \left|\frac{P}{(Z_Nc_2)^2}
       -\frac{P^{[L_N]}}{(\widehat c_2^{[L_N]})^2}\right|
 \le N^{-p},\\
 \left|\frac{\widehat\delta}{(Z_Nc_2)^2}
       -\frac{\widehat\delta^{[L_N]}}
                   {(\widehat c_2^{[L_N]})^2}\right|
 \le N^{-p}.
\end{gathered}}                                             \tag{25}
\]

The theorem is uniform for every original admissible `N` and every bare
mass in its complete signed cap at the one prescribed coupling. It uses
the same complete physical current in both denominators. At fixed `N`,
the same proof also gives convergence at arbitrary precision as `L`
increases. The explicit bound is expensive: the cutoff values are
recorded by a rigorous rational logarithm enclosure in the verifier.
No claim that this is the most efficient evaluation method is made.

## 7. Contacts and the local Ward identity are preserved

The actual block identities are exact before the finite evaluation.
To differentiate the finite expressions, differentiate their complete
ordered series; replacing their derivative by the inverse formula would
drop its boundary terms. In particular,

\[
 \partial_m(D_{ff}^{-1})^{[L]}
 =-\sum_{j=0}^{L-1}\frac{(j+1)H^j}{(4+m)^{j+2}},\qquad
 \partial_m\log
 \left(\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}\right)^{[L]}
 =\tfrac12\operatorname{Tr}(D_{ff}^{-1})^{[L]}.               \tag{26}
\]

For any one original gauge-link derivative, denoted here by `partial`,

\[
 \partial(D_{ff}^{-1})^{[L]}
 =\sum_{j=1}^{L-1}\frac1{(4+m)^{j+1}}
       \sum_{k=0}^{j-1}H^k(\partial H)H^{j-1-k},              \tag{27}
\]
\[
 \partial\log
 \left(\frac{\operatorname{Pf}A_{ff}}{\operatorname{Pf}C_f}\right)^{[L]}
 =-\frac12\sum_{j=1}^{L-1}
       \frac{\operatorname{Tr}[H^{j-1}(\partial H)]}{(4+m)^j}.
                                                                  \tag{28}
\]

The derivatives of both cross matrices, every gauge-dependent probe
coefficient, the retained Gaussian, the full gauge weight and the
normalization are also kept. At the normalized level the original mass
insertion is `Sigma=lambda^T C lambda/2`, summed over all sites, and the
complete response contains `-<O Sigma>+<O><Sigma>`, together with any
explicit source derivative. Equation (25) is a value error bound; it
does not assert that value accuracy alone controls every derivative.
For a finite depth the mass score is the complete derivative of (4)–(5)
and the retained exponential, including their displayed boundary terms.
The original `Sigma` formula in this paragraph refers to the exact law;
it is not an identification of the finite-depth score with an unmodified
mass insertion in a different Gaussian.

For the original local ghost on slice `t>=12`, all of the fine data,
the boundary Schur correction and the full blocked probe near time zero
are invariant under `Q_xi`. Both exact and finite expressions therefore
obey the same separated local Ward identity

\[
 \widehat s_i^{[L]}+\widehat b_i^{[L]}+m\widehat c_i^{[L]}=0.  \tag{29}
\]

The complete cubic insertion is in `hat b_i^[L]`; it is not discarded.
Equation (29) holds for the raw amplitudes at every depth. Its normalized
version is asserted only wherever the finite-depth partition is nonzero;
no such partition hypothesis is required for (25) or (29).
This equality does not certify the numerical source error: it holds
for every depth. Direct Ward and the matched BV coefficient have the
same exact identity and the same estimate (25) on this identical block.

## 8. What remains uncomputed

The centers in (25) still contain all retained and fine gauge
integrations. This packet does not evaluate their physical signs.
In particular, a positive lower bound for `hat c_2` is not a positive
lower bound for `|hat delta|`. The conclusion still required is an
admissible common sequence satisfying

\[
 |m_N|\le1/2592,\qquad\beta_N=4\log N,\qquad
 \widehat\delta_N(m_N)\ne0,\qquad
 N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|\to0.   \tag{30}
\]

Equation (25) supplies a concrete common numerical error budget for such
a calculation, including negative masses and retained kernel strata.
It does not establish (30), physical endpoint signs, a global finite
quantum master completion, or an improvement over direct Ward work.
Original B08.3.3–B08.3.5 remain subject to their unchanged acceptance.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
