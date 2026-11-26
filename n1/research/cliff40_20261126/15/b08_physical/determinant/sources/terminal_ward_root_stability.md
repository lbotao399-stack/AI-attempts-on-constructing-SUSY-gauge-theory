# Complete terminal Ward-root stability with explicit margins

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, mass agent `/root/mass`. Issue 104; task
`stage41-ward-20261124`; canonical input
`510b290145227725715cff8cd36b0842652beb48`.

This is a conditional theorem for the complete physical source functional.
It supplies quantitative terminal hypotheses for the existing backward
mass graph. It does not establish that the actual repeatedly blocked
Wilson density satisfies them and does not complete B08.

## 1. Original condition, complete sources, and normalization

The condition, its notation, and its original mass-response formula are
from [PR75 at 437bce05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
authored by Claude Code (Anthropic, `claude-fable-5-2`) under Li Botao.
Use its original clover, four-component gluino, two trace contractions,
and separated current/probe family. At a fixed thermal period $N$,
with $3\mid N$, $N\ge6$, and $t=N/3$, the six amplitudes are

\[
s_i=\ell_i\langle(\partial_0^cS_0)_t\chi(0)\rangle,
\qquad
\tau_i=\ell_i\langle(\partial_0^cT_0)_t\chi(0)\rangle,
\qquad
c_i=\ell_i\langle\chi_t\chi(0)\rangle,
\qquad i=1,2.
\tag{1}
\]

These are normalized by the complete partition function $Z$. Hats
retain their original meaning: for example, $\widehat s_i=Zs_i$.
The original unnormalized numerator and determinant therefore satisfy

\[
\begin{aligned}
P&=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
&\widehat\delta&=\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1,\\
\frac{P}{Z^2}&=s_2\tau_1-s_1\tau_2,
&\delta=\frac{\widehat\delta}{Z^2}&=c_1\tau_2-c_2\tau_1,\\
\mathfrak m&=\frac P{\widehat\delta}
=\frac{P/Z^2}{\delta}.
\end{aligned}
\tag{2}
\]

The source family is not restricted to these six coefficients. Every
original source coefficient, contact, odd insertion paired with its
spectators, kernel-saturated coefficient, and induced higher fermion
degree remains in the functional. Equations (1)--(2) select the already
specified scalar renormalization condition from that complete functional.
The [PR80 quantitative certificate proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/142bad0080b4ea32ebae6426d870f1d0d2dc4c07/n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/ward_mass/proof.md)
uses these same unnormalized $P,\widehat\delta$. Its full-interval
certificate and the present comparison theorem test the same quotient;
no alternative soft-mass condition is introduced.

For an exact blocked representation, (1) means the complete transported
source coefficients, with all source-dependent interaction terms and
contacts. Substitution of bare clover currents on the terminal lattice
requires a separate exact matching identity or a comparison estimate.
Action control alone is not that identity.

Let $J=[m_-,m_+]$ be a compact real mass interval. The subscript $0$
below identifies one reference functional on the same source convention;
it is not a second mass derivative or a deletion of interactions. Assume
both partition functions are real and strictly positive on $J$, and
all six normalized amplitudes are real and continuously differentiable
there. For the original physical Wilson measure, $m_->-1$ supplies
positive normalization by
[the complete transfer theorem](../../stage45_curved_20261124/mass/wilson_mass_normalization.md).
For a separately perturbed terminal density, its own normalization and
reality must instead be checked. Positivity of a reference alone does
not establish them.

### All mass derivatives are derivatives of the complete functional

For a mass-dependent insertion $O$ and complete action $S$, direct
differentiation of the finite functional gives

\[
\begin{aligned}
\partial_m\widehat O
 &=\widehat{\partial_mO-O\,\partial_mS},\\
\partial_m\langle O\rangle
 &=\langle\partial_mO-O\,\partial_mS\rangle
   +\langle O\rangle\langle\partial_mS\rangle.
\end{aligned}
\tag{3}
\]

For the original mass-independent sources (1), the mass mark is exactly
$\partial_mS=\tfrac12\sum_y\lambda(y)^TC\lambda(y)$.
Thus the original two-gluino amplitudes have complete four-gluino mass
marks. Rewriting them using $s_i+b_i+mc_i=0$ retains the full cubic
term of $B_0$, and therefore the corresponding four- and six-gluino
marked contributions. Coincident marks are included in (3).

After blocking or changing a mass-dependent reference, (3) also
differentiates the full Gaussian scalar, covariance, source contacts,
source-dependent shifts, and opposite interaction compensation. In a
coordinate where the complete remainder is held fixed, its mass
derivative is the derivative of that specified full coordinate family;
it must not be identified with an original bare-mass derivative without
the exact chain rule. The identities are polynomial source identities
before any background inverse and retain singular backgrounds.

Normalization derivatives cancel from the quotient exactly:

\[
\begin{aligned}
&\partial_m(P/Z^2)\,\delta
 -(P/Z^2)\,\partial_m\delta
   =\frac{P'\widehat\delta-P\widehat\delta'}{Z^4},\\
&\partial_m\mathfrak m
  =\frac{P'\widehat\delta-P\widehat\delta'}{\widehat\delta^2}
  =\frac{\partial_m(P/Z^2)\,\delta
        -(P/Z^2)\,\partial_m\delta}{\delta^2}.
\end{aligned}
\tag{4}
\]

Primes in (4) and below mean the full derivative in the specified mass
coordinate. Multiplication of all six unnormalized amplitudes by any
common nonzero differentiable scalar multiplies $P,\widehat\delta$
by its square and the numerator of (4) by its fourth power. Its derivative
cancels. Separate, untracked factors for individual channels are not
permitted. A mass-dependent common physical source factor has the same
quotient cancellation, but its derivative is still included when checking
the amplitude hypotheses below.

## 2. Explicit comparison theorem

The companion
[canonical norm comparison](../sources/canonical_norm_ward_comparison.md)
supplies the amplitude cap, complete first-derivative error and interaction
Lipschitz constant below from its stated full density-and-source norm
hypotheses. Those hypotheses must be verified for the actual terminal
output; the present theorem also applies to any other proved comparison
with the same complete coefficients.

The positive number $M_{\rm amp}$ bounds the modulus of every one of
the six normalized amplitudes and every one of their first mass
derivatives, for both the actual and reference functionals, throughout
$J$. The number $\varepsilon\ge0$ bounds each corresponding
amplitude difference and first-derivative difference. These are bounds
on complete physical coefficients after the required integrations.
An interaction norm will supply them only through a proved full
density-and-source comparison.

Assume the reference determinant has a constant nonzero sign on $J$.
Write that sign as $\operatorname{sgn}\delta_0$ in the formulas below.
Fix a desired positive slope $\kappa_{\rm W}>0$. Require all three
strict margin inequalities

\[
4M_{\rm amp}\varepsilon
 <\inf_{m\in J}|\delta_0(m)|,
\tag{5}
\]

\[
4M_{\rm amp}\varepsilon
 <\min\left\{
 -\operatorname{sgn}\delta_0\,
       \frac{P_0(m_-)}{Z_0(m_-)^2},\quad
 \operatorname{sgn}\delta_0\,
       \frac{P_0(m_+)}{Z_0(m_+)^2}
                    \right\},
\tag{6}
\]

\[
\begin{aligned}
&(64+16\kappa_{\rm W})M_{\rm amp}^3\varepsilon\\
&\quad<\inf_{m\in J}\left\{
 \partial_m(P_0/Z_0^2)\,\delta_0
 -(P_0/Z_0^2)\,\partial_m\delta_0
 -\kappa_{\rm W}\delta_0^2\right\}.
\end{aligned}
\tag{7}
\]

Then the actual determinant has the same sign as the reference and

\[
|\delta(m)|\ge
\inf_J|\delta_0|-4M_{\rm amp}\varepsilon>0.
\tag{8}
\]

There is exactly one actual root $m_*\in(m_-,m_+)$ of
$\mathfrak m=0$. Throughout $J$,

\[
\partial_m\mathfrak m>\kappa_{\rm W}>0,
\qquad
|m-m_*|\le\frac{|\mathfrak m(m)|}{\kappa_{\rm W}}.
\tag{9}
\]

The reference also has a unique root $m_{*,0}\in(m_-,m_+)$. Its exact
stability estimate is

\[
\boxed{
 |m_*-m_{*,0}|
 \le\frac{4M_{\rm amp}\varepsilon}
 {\kappa_{\rm W}
  (\inf_J|\delta_0|-4M_{\rm amp}\varepsilon)}.}
\tag{10}
\]

No assertion that these margins are independent of the terminal period,
coupling, mass interval, or chosen reference is made.

### Proof of every coefficient in (5)--(10)

For either quadratic determinant in (2), subtract products by the exact
identity $xy-x_0y_0=(x-x_0)y+x_0(y-y_0)$. Each of its two products
contributes two terms, so

\[
|\delta-\delta_0|\le4M_{\rm amp}\varepsilon,
\qquad
|P/Z^2-P_0/Z_0^2|\le4M_{\rm amp}\varepsilon.
\tag{11}
\]

Each first derivative is a sum of four products. Applying the same
identity to each gives

\[
|\delta'-\delta'_0|\le8M_{\rm amp}\varepsilon,
\qquad
|\partial_m(P/Z^2)-\partial_m(P_0/Z_0^2)|
 \le8M_{\rm amp}\varepsilon.
\tag{12}
\]

For both functionals,

\[
|\delta|,|P/Z^2|\le2M_{\rm amp}^2,
\qquad
|\delta'|,|\partial_m(P/Z^2)|\le4M_{\rm amp}^2.
\tag{13}
\]

The difference between the two antisymmetric derivative products in
(4) has four contributions. The respective bounds are

\[
(8M_{\rm amp}\varepsilon)(2M_{\rm amp}^2),\quad
(4M_{\rm amp}^2)(4M_{\rm amp}\varepsilon),\quad
(4M_{\rm amp}\varepsilon)(4M_{\rm amp}^2),\quad
(2M_{\rm amp}^2)(8M_{\rm amp}\varepsilon).
\tag{14}
\]

Their sum is $64M_{\rm amp}^3\varepsilon$. Also

\[
|\delta^2-\delta_0^2|
\le(|\delta|+|\delta_0|)|\delta-\delta_0|
\le16M_{\rm amp}^3\varepsilon.
\tag{15}
\]

This proves exactly the constant in (7). Equations (5), (11) preserve
the determinant sign, while (6), (11) give a negative Ward mass at
$m_-$ and a positive one at $m_+$, for either determinant sign.
Equations (7), (15) and (4) prove (9). Continuity and strict monotonicity
give existence and uniqueness. At the reference root, (11) gives

\[
|\mathfrak m(m_{*,0})|
\le\frac{4M_{\rm amp}\varepsilon}
 {\inf_J|\delta_0|-4M_{\rm amp}\varepsilon}.
\]

Apply (9) to obtain (10). The same strict reference margins prove its
own unique root. This completes the proof.

If the reference slope is bounded below by $\kappa_0>0$, a directly
usable choice is $\kappa_{\rm W}=\kappa_0/2$: the right side of (7)
is then at least

\[
\frac{\kappa_0}{2}\big(\inf_J|\delta_0|\big)^2.
\tag{16}
\]

Thus reference denominator, endpoint, and slope data give three explicit
tolerances; no perturbation of an unnormalized vacuum factor enters them.

## 3. Full interaction dependence and the terminal mass graph

Let $u$ range in one closed ball of the complete coefficient space
used by the admitted exact map. It includes every other mass channel,
all higher fermion terms, the full scalar correction and all source
coefficients. Assume (5)--(7) and the amplitude bounds hold uniformly
for that entire ball. Assume, at the same $m\in J$, every one of the
six amplitude values changes by at most

\[
 K_{\rm amp}\,\|u-v\|
\tag{17}
\]

between any two complete coordinates $u,v$. No first-derivative
Lipschitz bound is needed in (17); the uniform mass derivative margins
are already supplied by (7).

The unique root defines the complete terminal graph $m_*=h_{\rm term}(u)$.
At the root for $v$, the normalized numerator vanishes. The same
four-product estimate used in (11), followed by (9), gives

\[
\boxed{
 \operatorname{Lip}h_{\rm term}
 \le\frac{4M_{\rm amp}K_{\rm amp}}
 {\kappa_{\rm W}
  (\inf_J|\delta_0|-4M_{\rm amp}\varepsilon)}.}
\tag{18}
\]

If the complete coefficients are continuously differentiable in $u$,
the ordinary scalar implicit differentiation at the unique root gives
the full directional response

\[
 D_u h_{\rm term}[v]
 =-\frac{D_u(P/Z^2)[v]}{\partial_m(P/Z^2)}
 =-\frac{D_uP[v]}{\partial_mP}
 \qquad\text{at }m=h_{\rm term}(u).
\tag{19}
\]

The denominators are nonzero because
$\partial_m(P/Z^2)=\delta\,\partial_m\mathfrak m$ at a root.
Equation (18) also bounds (19). The derivatives in (19) include the
entire interaction, normalization and source dependence. The equality
using $P$ follows from $P=0$, so the derivatives of $Z^{-2}$
cancel there. It does not assume a quadratic effective action.

The exact residual identity in
[the preceding mass packet](../../stage45_curved_20261124/mass/ward_residual_and_conditioning.md),
equation (4), remains available for proving the mass-derivative hypotheses.
It retains the complete $B_0-A\partial_0^cT_0-\widehat\mu\chi$
insertion and all local mass marks. The stability theorem does not assume
that an absolute source bound proves that residual is relatively small.

## 4. Exact composition with the existing backward mass theorem

The integer $n$ in this section counts exact blocking steps, independently
of the fixed terminal lattice period $N$. Retain the complete coordinate
space and notation of
[backward_mass_graph.md](../../stage45_20261124/mass/backward_mass_graph.md).
For a fixed grouping $L=3^k\ge3$, the exact free chart is

\[
 f_L(m)=\frac{Lm}{1+(L-1)m/2},
 \qquad f_L^{-1}(s)=\frac{s}{L-(L-1)s/2}.
\tag{20}
\]

It is a chart of the complete operator and source identity, not just a
zero-momentum mass prescription. The complete interacting map must
actually have the extraction/reconstruction form

\[
 m'=f_L(m)+\beta_j(m,u),\qquad u'=\Phi_j(m,u).
\tag{21}
\]

Here the five other allowed mass coefficients, winding corrections,
higher fermion terms and all source coefficients stay in $u$.

### The explicit mass disks and fine gaps must still be respected

Use the constants of
[complete_mass_chart.md](../../stage45_20261124/mass/complete_mass_chart.md),
equations (7), (18)--(22):

\[
\begin{gathered}
r_m=\frac1{2^{20}\pi^2},\qquad
\sigma=\frac1{2^{21}\pi^2},\qquad
M_L=327L,\\
S_0(q)=\left(\frac{1+q}{1-q}\right)^4,\qquad
K_D=9S_0(e^{-\sigma/2}),\qquad
r_{\rm lifted}=\frac{r_m}{1+16M_fK_D}.
\end{gathered}
\tag{22}
\]

The $M_f$ in (22) is the actual lifted-reference constant in that cited
theorem. Choose the common graph radius $R>0$ with

\[
R\le\min\left\{
 \frac{r_m}{2L},\frac{r_m}{1+8M_L},
 \frac{r_{\rm lifted}}2,\frac1{2592}
\right\},
\qquad R<\frac2{L-1},
\qquad J\subset[-R,R].
\tag{23}
\]

The actual interacting source and analytic input domain must contain
this entire interval and its required complex neighborhood. On the
grouped free conditional operator the cited bound gives
$\|K^{-1}\|\le2M_L=654L$. On the complete all-compact lifted
reference it gives

\[
\operatorname{Re}L_b^+(U;m)\ge\frac1{8M_f},
\qquad\|L_b^+(U;m)^{-1}\|\le8M_f.
\tag{24}
\]

These are fine conditional gaps. They are not a physical mass gap or
an estimate on the signed Ward determinant. The opposite reference
compensations remain in (21).

On $[-R,R]$ times one common complete interaction ball, suppose the
actual full maps obey

\[
\begin{gathered}
|\beta_j|\le b_0,\quad |\partial_m\beta_j|\le a_0,
\quad\operatorname{Lip}_u\beta_j\le b_1,\\
\|\partial_m\Phi_j\|\le c_0,
\quad\operatorname{Lip}_u\Phi_j\le q,
\quad\Phi_j([-R,R]\times\mathcal B)\subset\mathcal B.
\end{gathered}
\tag{25}
\]

All constants in (25) are those of the existing graph theorem and
have separate meanings. Its inverse-map constant is

\[
\kappa=\frac{L}{[L-(L-1)(R+b_0)/2]^2},
\quad A=1-\kappa(a_0+q),
\quad H=\frac{2\kappa b_1}{A}.
\tag{26}
\]

This $\kappa$ is distinct from the physical Ward slope
$\kappa_{\rm W}$. Require the complete original conditions

\[
\begin{gathered}
R+b_0<\frac{2L}{L-1},\qquad
b_0\le f_L(R)-R,\\
A>0,\qquad4\kappa^2b_1c_0\le A^2,
\qquad
\frac{4M_{\rm amp}K_{\rm amp}}
 {\kappa_{\rm W}(\inf_J|\delta_0|-4M_{\rm amp}\varepsilon)}
 \le H.
\end{gathered}
\tag{27}
\]

The last inequality is precisely the new terminal graph interface,
from (18). Then the exact equation

\[
 h_j(u)=f_L^{-1}\!\left[
 h_{j+1}(\Phi_j(h_j(u),u))-\beta_j(h_j(u),u)
 \right],\qquad h_n=h_{\rm term},
\tag{28}
\]

has the unique backward solution in the original graph class. Each
graph stays in $[-R,R]$ and has Lipschitz constant at most $H$.
The mass contraction is

\[
\vartheta=\kappa(a_0+c_0H)<1.
\tag{29}
\]

For two admitted terminal graphs, the resulting bare masses satisfy

\[
\|h_j-\widetilde h_j\|_\infty
\le\left(\frac{\kappa}{1-\vartheta}\right)^{n-j}
\|h_n-\widetilde h_n\|_\infty.
\tag{30}
\]

Under the additional original condition $\kappa<1-\vartheta$, and
actual common estimates at arbitrarily many steps, terminal dependence
contracts with depth. Finite terminal stability is not a proof of those
all-step hypotheses.

The theorem (28)--(30) is the cited earlier backward graph theorem,
with its previously unspecified terminal mass condition now replaced
by the explicit complete-source test (5)--(7), (18). No duplicate claim
to that earlier graph theorem is made.

## 5. What the proved fixed-period Wilson root supplies

[PR81 at 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md),
sections 1--3, proves a simple root for the original compact thermal
Wilson model with the full probe $\chi$. It includes every compact
gauge variable and uses the physical signed Pfaffian minors.

In this paragraph $M$ has PR81's original meaning: any fixed positive
number larger than its explicit $\beta_\chi$. For all sufficiently
large fixed periods and sufficiently small strictly positive coupling
at each such period, the interval is

\[
J=[-M/N^4,0].
\tag{31}
\]

The determinant is strictly positive on $J$, the endpoint Ward masses
have opposite signs, and the derivative is strictly positive uniformly
on that fixed interval. Continuity on the compact interval supplies
strictly positive denominator and slope minima. Thus this actual
reference supplies the reference side of (5)--(7), with
$\kappa_{\rm W}$ less than its minimum slope. The complete amplitudes
and derivatives have finite caps. PR81 does not provide numerical
values of those margins or of its period-dependent coupling threshold;
none are invented here. A numerical use of (5)--(7) must bound the
specific chosen reference values.

For any fixed allowed $R>0$, (31) lies in $[-R,R]$ exactly when

\[
N^4\ge M/R.
\tag{32}
\]

There are arbitrarily large admissible periods satisfying (32). This
shows compatibility of the *reference* mass interval with any fixed
positive chart radius. It does not establish the terminal interaction
smallness, its Lipschitz constant (18), or condition (27).

There is an additional exact matching obligation in an application to
repeated blocking. PR81's operator is the original terminal Wilson
operator. The free chart in (20)--(24) at depth $b$ is the full
$D_b(m)$, with its complete accumulated scalar and source contacts.
Their difference cannot be omitted. One must either bound the entire
density-and-source difference in (5)--(7), or prove the requisite
base-root margins for that actual depth-$b$ reference. Smallness of
the interaction *relative to* $D_b$ does not by itself compare it
to PR81's Wilson reference. The original fine Ward source descendants
also need the exact dictionary specified after (2).

## 6. Executed algebra and remaining physical obligation

The [exact algebra verifier](verify_terminal_ward_algebra.py) checks the
complete six-channel determinant, derivative and scalar-normalization
identities symbolically over rational polynomials, every numerical
coefficient in (11)--(15), both determinant signs, endpoint rejection,
the root-shift bound, and the explicit constants in the companion
[ordered-limit calculation](ordered_limit_separation.md). It introduces
no fermion model and evaluates no compact physical integral.

The physical input needed for B08 remains a complete actual output
satisfying (3), (5)--(7), (17), and (23)--(27), with the exact source
dictionary and the intended simultaneous mass/coupling prescription.
Neither a finite reference root nor these conditional stability
inequalities supplies that input. The ordered-limit nonuniformity in
the companion note is preserved rather than bypassed.
