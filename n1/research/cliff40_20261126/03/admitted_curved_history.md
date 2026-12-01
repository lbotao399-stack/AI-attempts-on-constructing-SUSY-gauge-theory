# An explicit admitted fluctuation domain on a changing odd calendar

Task `cliff40-03`, Issue #137, parent #116, Wilson--Majorana route, frozen
gate C15. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
agent `/root/gap137`. Date: 26 November 2026 (Asia/Shanghai).
Publication base: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.

## 1. Source notation and the precise result

The operators \(D_W(m)\), \(D_j\), \(Q\), \(C\), the oriented thermal
transports, \(u_L\), the scalar or matrix contact \(c_b\), the block ratio
\(L\), the real bare mass \(m\), the operator norm, and the positive margin
\(\gamma\) retain [N15], [W2], [W4], and [Odd]. Subscripts on \(L,Q,\gamma\)
specify their place in the selected calendar. Thus \(L_{j+1}\) is the ratio
used to map \(D_j\) to \(D_{j+1}\), and \(Q_{j+1}\) is that actual centered
all-shortest-path average. The field argument (1) denotes the flat,
massless Wilson comparison history on the **same** calendar; it does not
replace \(D_j(U)\) by a fresh Wilson matrix. The symbol \(\epsilon\) is the
oriented-link error radius already used in [W2] and [Odd]. No field,
Gaussian-kernel, or source normalization is changed. The precision is the
existing choice \(a=1\).

This note proves three bounded statements.

1. For an arbitrary finite list of odd ratios \(L_1,\ldots,L_{j+1}\ge3\),
   the actual free Wilson Schur orbit has a fluctuation gap depending
   only on \(L_j,L_{j+1}\), independently of the number of preceding
   steps and the volume. The exact changing contact is retained.
2. An explicit inequality in the complete current quadratic operator,
   oriented-link error, and complete generated quadratic correction
   admits a curved input and propagates admission to the next input.
   An explicit nonempty tube of actual sequential Schur histories,
   including both signs of \(m\), satisfies these inequalities for every
   prescribed finite history.
3. The massless compact history in [Obstruction] fails this tube test
   at its tested coarse field for a gauge-invariant reason.

The finite-history tube radius decreases with the requested history
length. No claim is made that the physical conditional gauge law has
support inside this tube. No all-depth physical admission, localization
in the original gauge directions, source estimate, or milestone credit
is obtained from these operator inequalities.

## 2. Exact free composition for different odd ratios

The physical single-step formula, including its fixed field dilation,
is [Odd, equations (2)--(7)]

\[
 D_{j+1}=L_{j+1}
 \left[1-Q_{j+1}(D_j+Q_{j+1}^TQ_{j+1})^{-1}Q_{j+1}^T\right].
 \tag{1}
\]

Where the physical inverse exists, the full Schur identity gives

\[
 D_{j+1}^{-1}
 =\frac1{L_{j+1}}I+
   \frac1{L_{j+1}}Q_{j+1}D_j^{-1}Q_{j+1}^T.
 \tag{2}
\]

At the flat field \(Q_{j+1}Q_{j+1}^T=I\). The centered digits in one
coordinate are

\[
 r_1+L_1r_2+\cdots+(L_1\cdots L_{j-1})r_j,
 \qquad
 -\frac{L_s-1}{2}\le r_s\le\frac{L_s-1}{2}.
 \tag{3}
\]

Their largest value is

\[
 \frac{L_1-1}{2}+
 L_1\frac{L_2-1}{2}+\cdots+
 (L_1\cdots L_{j-1})\frac{L_j-1}{2}
 =\frac{L_1\cdots L_j-1}{2}.
 \tag{4}
\]

If two digit lists give the same integer, their first digits are
congruent modulo \(L_1\). Both lie in an interval of \(L_1\) consecutive
integers, so they coincide. Subtract them and divide by \(L_1\);
repeat through all digits. Thus (3) enumerates the complete centered
interval exactly once. Apply this in all four coordinates. Consequently
the flat composed block is exactly \(Q_{L_1\cdots L_j}\), with its
unchanged coefficient \((L_1\cdots L_j)^{-2}\). There is no deletion of
aliases, sites, spinors, or adjoint colors.

Iterating (2) now gives the exact contact and full covariance:

\[
 \begin{aligned}
 c_{L_1\cdots L_j}
 &=\sum_{s=1}^j\frac1{L_sL_{s+1}\cdots L_j},\\
 c_{L_1\cdots L_{j+1}}
 &=\frac{1+c_{L_1\cdots L_j}}{L_{j+1}},\\
 D_j(1;p)^{-1}
 &=c_{L_1\cdots L_j}I+
 \frac1{L_1\cdots L_j}
 \sum_{\ell\in\left\{-(L_1\cdots L_j-1)/2,\ldots,
                         (L_1\cdots L_j-1)/2\right\}^4}
 u_{L_1\cdots L_j}\!\left(
       \frac{p+2\pi\ell}{L_1\cdots L_j}\right)^2
 D_W\!\left(0;\frac{p+2\pi\ell}{L_1\cdots L_j}\right)^{-1}.
 \end{aligned}
 \tag{5}
\]

For example, ratios \(3,5,3\) have contacts

\[
 \frac13,\qquad \frac15+\frac1{15}=\frac4{15},\qquad
 \frac13+\frac1{15}+\frac1{45}=\frac{19}{45}.
 \tag{6}
\]

They are not the contact of one direct ratio-45 kernel. Equation (5)
also shows

\[
 \frac1{L_j}\le c_{L_1\cdots L_j}
 \le\frac1{L_j}\sum_{s=0}^{j-1}3^{-s}
 <\frac3{2L_j}\le\frac12.
 \tag{7}
\]

The \(j=1\) right inequality remains strict, as does every finite sum.
The subscript of \(c_{L_1\cdots L_j}\) records the total scale of the
fixed ordered history; it does not make the contact a function of that
product alone. The histories \((3,5)\) and \((5,3)\) have the same total
ratio 15 but contacts \(4/15\) and \(2/5\).
The complete filter normalization is

\[
 \sum_\ell u_{L_1\cdots L_j}
 \!\left(\frac{p+2\pi\ell}{L_1\cdots L_j}\right)^2=1.
 \tag{8}
\]

Indeed, expand both finite centered filter sums. Summing the character
over the complete alias classes sets the sum of the two digits to zero
modulo \(L_1\cdots L_j\). That sum lies strictly between minus and plus
\(L_1\cdots L_j\); it therefore equals zero. There is exactly one
opposite digit for every first digit, leaving normalized value one.
For real momenta all summands in (8) are nonnegative.

The inherited antiperiodic seam is included in each flat Fourier mode.
Every odd block sends the complete thermal momentum grid to the complete
thermal momentum grid. The lift used in (3) is the same signed lift as
N15 Q6', including cells crossing the seam.

## 3. A free gap independent of the number of earlier steps

[W4, equation (14)] gives, on the complete real momentum torus,

\[
 \begin{aligned}
 D_W(0;q)^\dagger D_W(0;q)
 &=2\sum_\mu(1-\cos q_\mu)I
   +2\sum_{\mu<\nu}(1-\cos q_\mu)(1-\cos q_\nu)I,\\
 D_W(0;q)^\dagger D_W(0;q)&\ge\frac{4|q|^2}{\pi^2}I,\\
 \operatorname{Re}D_W(0;q)^{-1}&\ge0.
 \end{aligned}
 \tag{9}
\]

Choose each fine alias representative in \([-\pi,\pi]^4\). Its length
is at least \(|p|/(L_1\cdots L_j)\). Equations (5), (8), and (9) imply

\[
 \begin{aligned}
 \operatorname{Re}D_j(1;p)^{-1}&\ge c_{L_1\cdots L_j}I,\\
 \|D_j(1;p)^{-1}\|
 &\le c_{L_1\cdots L_j}+\frac{\pi}{2|p|}.
 \end{aligned}
 \tag{10}
\]

For an invertible Dirac matrix the required identity is valid without
normality or Hermiticity:

\[
 \begin{aligned}
 D_j^\dagger\frac{D_j^{-1}+(D_j^{-1})^\dagger}{2}D_j
 &=\frac{D_j^\dagger D_j^{-1}D_j+
          D_j^\dagger(D_j^\dagger)^{-1}D_j}{2}\\
 &=\frac{D_j^\dagger+D_j}{2}.
 \end{aligned}
 \tag{11}
\]

Since \(|p|\le2\pi\), (7), (10), and (11) give

\[
 \begin{aligned}
 \operatorname{Re}D_j(1;p)
 &\ge
 \frac{c_{L_1\cdots L_j}|p|^2}
      {(c_{L_1\cdots L_j}|p|+\pi/2)^2}I\\
 &\ge\frac{4|p|^2}{9\pi^2L_j}I\\
 &\ge\frac4{9\pi^2L_j}
       \sum_{\mu=0}^3|e^{ip_\mu}-1|^2I.
 \end{aligned}
 \tag{12}
\]

The last inequality uses \(2|\sin(p_\mu/2)|\le|p_\mu|\), coordinate
by coordinate. The flat Poincare estimate of N15 at the **next** ratio is

\[
 \|\psi\|^2\le\|Q_{j+1}(1)\psi\|^2+
 \frac{L_{j+1}^3(L_{j+1}^2-1)}8
 \sum_\mu\|(T_\mu-1)\psi\|^2.
 \tag{13}
\]

Combining the two terms with their displayed coefficients proves

\[
 \boxed{
 \operatorname{Re}\!\left[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)\right]
 \ge
 \frac{32}
 {9\pi^2L_jL_{j+1}^3(L_{j+1}^2-1)}I,
 \quad j\ge1.}
 \tag{14}
\]

The scalar on the right is below one, so no minimum with the coefficient
of \(Q^TQ\) has been suppressed. A convenient exact rational reserve is

\[
 \gamma_j=
 \frac2{9L_jL_{j+1}^3(L_{j+1}^2-1)},\qquad j\ge1,
 \tag{15}
\]

using \(\pi<4\). For the initial massless Wilson input, [Odd] supplies

\[
 \gamma_0=\frac4{L_1^3(L_1^2-1)}.
 \tag{16}
\]

These numbers depend on the selected adjacent block ratios; they have
no volume or preceding-history factor. No bound uniform over unbounded
block ratios is asserted. In the constant ratio-three case, (14) is
exactly W4's \(4/(729\pi^2)\), and (15) is \(1/2916\).

### Flat holonomies and physical zero modes

The same estimates hold relative to any fixed flat periodic SU(2)
connection, not only the identity connection. A flat connection on the
periodic torus has commuting cycle holonomies. Simultaneously
diagonalizing their adjoint actions leaves all three color components
and all four spinor components. Each color simply has its own shifted
thermal momenta. The signed centered block multiplier is the same
\(u_L\) at those momenta, and the complete alias sum is unchanged.
Coarse holonomies must be the exact products of the chosen flat fine
connection; they cannot be chosen independently at each step.

If one shifted thermal momentum is zero, its physical massless Wilson
matrix is singular. Equations (5) and (10) are used only on nearby
holonomies where those physical inverses exist. The actual expression
(1) uses only the fluctuation inverse. Starting with the bare gap (16),
the uniform estimate (14) and continuity of this finite matrix
expression extend inductively to the zero-momentum holonomy. Thus no
inverse of a physical zero mode is used in the statement. Every
comparison below can use this flat history in place of the field
argument (1). The gauge transformations on successive lattices are
restrictions of the same compatible choice of frames.

## 4. Curved admission with a checkable next-step inequality

Fix a step and its common gauge frames. Suppose each oriented adjoint
link differs from the corresponding link of the flat comparison by
at most \(\epsilon\). Every factor in either real compact transport
has norm one. A telescoping product along a path of \(n\) edges gives

\[
 \begin{aligned}
 W_n\cdots W_1-W_n(1)\cdots W_1(1)
 =\sum_{s=1}^n
 W_n\cdots W_{s+1}[W_s-W_s(1)]
 W_{s-1}(1)\cdots W_1(1),\\
 \|W_n\cdots W_1-W_n(1)\cdots W_1(1)\|\le n\epsilon.
 \end{aligned}
 \tag{17}
\]

The longest centered path has length \(2(L_{j+1}-1)\).
The endpoint coefficient is \(L_{j+1}^{-2}\), and there are
\(L_{j+1}^4\) endpoints. Row Cauchy--Schwarz gives
\(L_{j+1}^{-2}\sqrt{L_{j+1}^4}=1\). Different rows have disjoint
cells. Since both real blocks are contractions,

\[
 \begin{aligned}
 \|Q_{j+1}(U)-Q_{j+1}(1)\|
 &\le2(L_{j+1}-1)\epsilon,\\
 \|Q_{j+1}(U)^TQ_{j+1}(U)-Q_{j+1}(1)^TQ_{j+1}(1)\|
 &\le4(L_{j+1}-1)\epsilon.
 \end{aligned}
 \tag{18}
\]

The transpose here is the adjoint on the original real color-coordinate
space. In the complex spinor realization it remains the same physical
matrix; the operator estimate uses the Hermitian adjoint of the full
block, which equals that transpose because \(Q\) is real and spin scalar.

The promised effective-input admission test is

\[
 \boxed{
 \|D_j(U)-D_j(1)\|+4(L_{j+1}-1)\epsilon
 \le\frac{\gamma_j}{2}.}
 \tag{19}
\]

Equations (14)--(19), or (16) at \(j=0\), yield

\[
 \begin{aligned}
 \operatorname{Re}\!\left[D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)\right]
 &\ge\frac{\gamma_j}{2}I,\\
 \left\|[D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)]^{-1}\right\|
 &\le\frac2{\gamma_j}.
 \end{aligned}
 \tag{20}
\]

The actual quadratic \(D_j(U)\), including its full generated correction,
appears in (19). This is an admission inequality, not a declaration
that it holds for every generated physical output.

Here is its exact propagation bound. The resolvent identity is

\[
 \begin{aligned}
 &[D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)]^{-1}
 -[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}\\
 &=-[D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)]^{-1}\\
 &\quad\times
 \big[D_j(U)-D_j(1)+Q_{j+1}(U)^TQ_{j+1}(U)
                         -Q_{j+1}(1)^TQ_{j+1}(1)\big]\\
 &\quad\times[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}.
 \end{aligned}
 \tag{21}
\]

To compare the two Schur expressions, first replace both outer blocks
while keeping the flat inverse, then replace the inverse between the
actual blocks. The two outer-block differences cost
\(4(L_{j+1}-1)\epsilon/\gamma_j\); (21) costs
\(2[\|D_j(U)-D_j(1)\|+4(L_{j+1}-1)\epsilon]/\gamma_j^2\).
The resulting fully displayed inequality is

\[
 \begin{aligned}
 &\Big\|L_{j+1}\big[1-Q_{j+1}(U)
 [D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)]^{-1}Q_{j+1}(U)^T\big]
       -D_{j+1}(1)\Big\|\\
 &\quad\le L_{j+1}\left\{
 \frac{4(L_{j+1}-1)\epsilon}{\gamma_j}
 +\frac2{\gamma_j^2}
  \left[\|D_j(U)-D_j(1)\|+4(L_{j+1}-1)\epsilon\right]
 \right\}.
 \end{aligned}
 \tag{22}
\]

For clarity, the algebra used for the outer-block replacement is the
following exact expansion, with every inverse displayed:

\[
 \begin{aligned}
 &Q_{j+1}(U)[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}Q_{j+1}(U)^T\\
 &\quad-Q_{j+1}(1)[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}Q_{j+1}(1)^T\\
 &=[Q_{j+1}(U)-Q_{j+1}(1)]
 [D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}Q_{j+1}(U)^T\\
 &\quad+Q_{j+1}(1)[D_j(1)+Q_{j+1}(1)^TQ_{j+1}(1)]^{-1}
 [Q_{j+1}(U)^T-Q_{j+1}(1)^T].
 \end{aligned}
 \tag{23}
\]

Add the norm of the **complete** generated quadratic correction to the
right side of (22), namely

\[
 \Big\|D_{j+1}(U)-L_{j+1}\big[1-Q_{j+1}(U)
 [D_j(U)+Q_{j+1}(U)^TQ_{j+1}(U)]^{-1}Q_{j+1}(U)^T\big]\Big\|.
 \tag{24}
\]

If the sum of (22)'s right side, (24), and the next block error
\(4(L_{j+2}-1)\epsilon_{j+1}\) is at most \(\gamma_{j+1}/2\), then
(19) holds at the next step. This is the exact inequality for tasks
#139 and #146 to supply. The current and next oriented-link radii can
be different. All constants are explicit functions of the selected
adjacent ratios. The inequality contains the full quadratic residual;
no extracted coefficient or scalar mass alone replaces it.

If the generated operator retains the charge-conjugation and
quaternionic reality identities of the source, (20) also permits the
same oriented Pfaffian-positivity proof: the line from the identity
matrix to the actual fluctuation stays accretive, its oriented
Pfaffian ratio is real and nonzero, and at the identity it is one.
An arbitrary matrix perturbation lacking those identities is not
covered by this positivity statement.

## 5. A nonempty domain of actual curved sequential histories

For any fixed finite changing calendar, (16), (18), and the bare Wilson
hopping expansion give

\[
 \|D_W(m;U)-D_W(0;1)\|\le |m|+8\epsilon_0.
 \tag{25}
\]

Starting with (25), apply (22) successively and include (24) at every
step. All right sides vanish at \(m=0\), every link error zero, and
every generated quadratic correction zero. Every denominator
\(\gamma_j\) in (15)--(16) is positive for the selected finite list.
Thus the finitely many explicit inequalities (19) admit a nonempty
neighborhood of the exact free history. This statement follows from
the displayed finite recursion, without presupposing any of the
curved fluctuation inverses.

The following completely numerical version makes the size and the
history dependence visible. Use ratios three for \(j\) completed
blocks and one further tested fluctuation. Take
\(\gamma_r=1/2916\) for every \(0\le r\le j\); (16) has more reserve
than this at \(r=0\). Suppose all oriented-link errors are at most
\(\epsilon\), and the full expression (24) is at most \(\epsilon\)
at each of the \(j\) completed steps. For the pure sequential fermion
Schur history (24) is zero exactly. Formula (22) gives

\[
 \begin{aligned}
 \|D_{r+1}(U)-D_{r+1}(1)\|
 &\le6(2916)^2\|D_r(U)-D_r(1)\|\\
 &\quad+\big[24(2916)+48(2916)^2+1\big]\epsilon\\
 &=51018336\|D_r(U)-D_r(1)\|+408216673\epsilon.
 \end{aligned}
 \tag{26}
\]

Because \(408216673<9(51018336-1)=459165015\), iterating (26) gives

\[
 \begin{aligned}
 \|D_r(U)-D_r(1)\|+8\epsilon
 &\le51018336^r(|m|+8\epsilon)
 +408216673\epsilon\sum_{s=0}^{r-1}51018336^s+8\epsilon\\
 &\le51018336^r(|m|+8\epsilon)
 +9\epsilon(51018336^r-1)+8\epsilon\\
 &\le51018336^r(|m|+25\epsilon).
 \end{aligned}
 \tag{27}
\]

The finite sum is zero at \(r=0\); the same bound holds there. Therefore

\[
 \boxed{
 |m|+25\epsilon\le\frac1{5832\,51018336^j}
 \quad\Longrightarrow\quad
 \operatorname{Re}[D_r(U)+Q_{r+1}(U)^TQ_{r+1}(U)]
 \ge\frac1{5832}I\quad(0\le r\le j).}
 \tag{28}
\]

This is proved by induction. At stage zero, (25) and (27) imply (19),
so the first actual inverse exists. Assuming the earlier actual steps
exist, (22), (24), and (27) imply the next (19), which supplies the
next actual inverse. No inverse is used before that step of the
induction. The same constant (5832) bounds every tested inverse
in operator norm. Both signs of the bare mass are allowed by (28).

For a concrete nonflat family, start with identity gauge links and
perturb one spatial fine link to

\[
 \frac{(1-\epsilon^2/64)I+i(\epsilon/4)\sigma_3}
      {1+\epsilon^2/64},\qquad 0<\epsilon<1.
 \tag{29}
\]

Its adjoint-link error is

\[
 \frac{\epsilon/2}{1+\epsilon^2/64}\le\frac\epsilon2.
 \tag{30}
\]

The adjacent plaquettes are nontrivial. At every level take coarse
gauge links to be the actual straight products of the same fine field,
on a torus larger than the finite products. Such a straight product
contains the changed fine link at most once, so its adjoint-link error
is again at most \(\epsilon/2\). Equations (25)--(28) apply to these
actual sequential fermion Schur histories, with all twelve coordinates
per site present. The original antiperiodic seam is unchanged.

The flat-holonomy version replaces the identity links in this
construction by any fixed flat connection, with compatible frames;
unitary telescoping still bounds the one-link change. This establishes
nonemptiness with genuine curvature, not only nonemptiness of an
abstract operator ball. It is not a claim that the full coupled gauge
pushforward equals a chosen straight-product history.

## 6. The existing compact-history obstruction is excluded explicitly

At the tested coarse scale in [Obstruction], a seam-spatial fundamental
plaquette has eigenvalues \(e^{2\pi i/3},e^{-2\pi i/3}\). Its chord is
\(\sqrt3\), and its adjoint operator satisfies

\[
 \|\operatorname{Ad}(U_\square)-I\|
 =2|\sin(2\pi/3)|=\sqrt3.
 \tag{31}
\]

For any field whose four oriented plaquette links are within
\(\epsilon\) of a flat comparison in one compatible gauge, (17) gives

\[
 \|\operatorname{Ad}(U_\square)-I\|\le4\epsilon.
 \tag{32}
\]

Thus that obstruction requires \(\epsilon\ge\sqrt3/4\). The finite
tube (28) has

\[
 \epsilon\le\frac1{145800\,51018336^j}
 \le\frac1{145800}<\frac14<\frac{\sqrt3}{4}.
 \tag{33}
\]

It fails (19)'s link-domain supplier regardless of a gauge change or
choice of flat holonomies. Its arbitrarily small fine plaquettes do
not repair this tested coarse violation. The example is retained as
a required large-field/complement input; no configuration is deleted
from the Wilson path integral by this note.

## 7. Actual conditional gauge averaging and the remaining interface

The exact normalized law remains

\[
 \nu_V(dU)=
 \frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU.
 \tag{34}
\]

For the zero-interaction quadratic, the genuine conditional output
uses the expectation under (34) of the full Schur matrix in (1).
Triangle inequality bounds its difference from the same free
comparison by the expectation of the left side of (22). With
interaction one must additionally retain the complete quadratic
coefficient from the actual logarithm. Therefore (22) is usable
under (34) only after its integrand estimate and its complementary
region have been integrated with the **actual** law, and the complete
analogue of (24) has been bounded. Conditional score derivatives and
all higher source coefficients remain separate inputs to #144/#146.

In particular, positivity of the actual compact density does not make
it supported on (28). Gauge charts, rough histories, source weights,
and the forced invoices of #142 must pay their actual mass. The
known obstructions G02, G04, G05, and G07 are respected: this is a
quadratic admission theorem, it does not close the interacting action,
it does not truncate the gauge law to smooth backgrounds, it does not
reimpose bare admissibility after blocking, and its gap is not a
physical mass gap.

The first unresolved quantitative input is the full expected Schur
defect plus the complete generated quadratic correction satisfying
the next (19), in the original support/source norms and on the same
physical history. This is precisely the producer required from #139,
#142, #144, and #146. The explicit tube (28) does not establish a
depth-independent physical admission radius or the tuned mass
trajectory of #150.

## 8. Verification and acceptance scope

`verify_admitted_history.py` checks exact mixed-ratio digit/filter
identities, complete contact histories, noncommuting Schur/resolvent
algebra in the complete twelve-coordinate spin/color fiber, exact
rational recursion constants, the finite-depth induction envelope,
and the rational one-link SU(2) construction. The finite matrices
used to test the matrix identities are explicitly algebraic witnesses,
not samples of a four-dimensional physical lattice. The uniform
volume/history statements are the written proofs above, not a
consequence of those finite checks.

No Lean declarations or build are supplied. A distinct-agent AI scope
review is required before accepting this bounded result. It is not
external human refereeing. Frozen B08/B09/C14--C18 criteria and all
route totals remain unchanged.

[N15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[W2]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md
[W4]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f/n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md
[Odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[Obstruction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/compact_massless_calendar_obstruction.md
