# C15: nonlinear reference, complete compact histories and exact axial obstructions

Human operator: Li Botao. AI author: ChatGPT GPT-6.2. 2026-11-25.
Issue #68; Wilson–Majorana route, C15. Canonical input
a573a6a4aab8412655530317e6e4fae2dac7e617 (40/100). Independent comparison
input in PR #53: e27bc520247e9b16d5e4d74d503b0c3f41e6364c.
The original author-side input has now passed separately attributed AI reviews
of its full-link stationary history and its quartic/reference algebra. No
ledger credit is requested. The continuation below is dated 24 November 2026
(America/Los_Angeles), by ChatGPT GPT-6 Astra Pro under the same human operator.

## Further reviewed contribution: full nonlinear reference and compact histories

The [new continuation](continuation/README.md) proves a volume-uniform
analytic local chart for the full non-Abelian compact classical minimum
at each fixed depth, complete normalized grouped-history bounds, and
signed conditional normalization at specified flat terminal fields.
The stronger nested-forest constant grows linearly with the group length.
All original paths, fields, winding sectors, Pfaffian minors and source
contacts remain.

Separate AI mathematical reviews and exact noncommuting replays are
included. The depth-uniform chart, physical prefactor, complete critical
source hierarchy and actual next-input membership remain open.
The verified Wilson score stays **40/100**. The earlier proofs below
are preserved.

## Reviewed continuation: exact nonlinear history and sixth-order obstruction

- [Full-coordinate review](full_space_review.md) proves stationarity against
  every original gauge-link direction; its exact replay checks 9,720 link
  coordinates on three tori.
- [Independent quartic/reference review](quartic_reference_review.md) verifies
  the all-depth algebra, positive compact completion and actual analytic
  support. It also sharpens the real lower bound to `43 c S_W/64`.
- [Exact nonlinear one-axis reduction](nonlinear_axis_reduction.md), with
  [separate scope review](nonlinear_review.md), identifies the full compact
  minimum near zero at every fixed finite depth and volume. The physical
  longitudinal holonomy is retained and is required beyond linear order.
- [Sixth-order response](sixth_order_response.md), with
  [independent calculation review](sixth_order_review.md) and
  [independent reference review](sixth_reference_review.md), includes every
  cubic displacement of the minimizing history. The full-link replay checks
  9,396 coordinates, 9,396 ordered paths and 14,094 plaquettes; every linear
  and cubic Euler residual is exactly zero.
- The same reference is proved to fail at sixth order, even after arbitrary
  single-plaquette class functions and common stiffness are added, for each
  fixed damping parameter. This identifies a further actual C15 obstruction;
  it does not claim general non-Abelian matching or critical source control.

The frozen score remains **40/100**. These reviews are AI reviews, not external
human refereeing or formal verification. The original quartic derivation is
retained below.

## 1. Full compact variational problem and scope of the test

The first missing C15 condition is matching the actual nonlinear classical
scalar action, not just its quadratic Hessian and a finite list of local
curvature couplings. The PR #53
[variational history theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/gauge_running/variational_history.md)
defines the exact classical action A_j as the minimum over all original
compact gauge histories of the original Wilson action and every transition
cost 4(a_e-q_e), where a_e=sqrt(det M_e), q_e=Tr(V_e^{-1}M_e)/2 and M_e
is the arithmetic mean of the actual 81 ordered paths. At fixed finite
volume and depth one, including the stated signed mass window, this is
the leading negative g^2 logarithm of the physical scalar output modulo
the field-independent normalization. We use that fact only for the
first-step obstruction. At arbitrary depth the new formula concerns
the classical variational action itself.

Use periodic terminal links U_2(X)=exp(it y_{X_1} sigma_3/2), with all
other terminal links identity. Here y is an arbitrary real periodic
profile and t is its real amplitude. Let F_X=y_{X+1}-y_X, with X denoting
the longitudinal site. Divide the action by the number of transverse
terminal sites. The final lattice can have periods divisible by three,
so it admits the next blocking step. All fine gauge variables, including
those not in this test sector, are integrated/minimized in the original
definition. This is a test of the full variational action, not a new
truncated physical model.

The flat zero-history gap at fixed depth follows from the original
nested-forest filling inequalities in
[variational_constant_curvature.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/gauge_running/variational_constant_curvature.md).
At identity terminal links its interior estimate bounds every independent
nonforest chord by a fixed finite multiple of the total action. Thus the
zero in those coordinates is unique. At fixed finite torus and depth,
compactness and continuity imply that every global minimizer for
sufficiently small t is in the small chart about this zero. There all
path means are near identity, the action is analytic, and the positive
full Hessian and analytic implicit function theorem give a unique
analytic minimizing history. Constant Cartan rotations preserve the
terminal field and the action, and commute with the nested forest
coordinate choice. Uniqueness forces the history to be fixed by these
rotations. Conjugation by i sigma_1 sends the terminal amplitude t to -t
and negates all Cartan angles. Consequently the minimizing angles are odd
in t. The degree-four coefficient of the minimized action is its full
degree-four polynomial evaluated at the linear minimizing history:
the internal gradient of the quadratic polynomial vanishes there, so
the order-three shift of the minimizer cannot contribute at degree four.
This argument uses the gap and uniqueness at each fixed depth and volume;
it does not establish a uniform nonlinear stationary chart as depth grows.

## 2. Exact linear minimizing history on the axis

Let y_i denote the profile at level i, i=0,...,j, with y_j=y.
At the linearized level, the transverse average of every 12 curl equals
the one-axis difference of the averaged 2-link profile, since the other
difference telescopes. Similarly, averaging the linearized 81-path
2-link block over transverse coarse roots cancels the connector
differences and gives sum_{r=0}^2 y_{i-1}(3X+r). Jensen's inequality
then bounds the full nonnegative quadratic action below by

\[
 \frac{27^j}{2}\sum_x (y_0(x+1)-y_0(x))^2
 +\frac12\sum_{i=1}^j27^{j-i}\sum_X
       \left[\sum_{r=0}^2y_{i-1}(3X+r)-y_i(X)\right]^2.       \tag{1}
\]

The bound is attained in the full coordinate space. Take the transverse
2-link angle constant on each slice, with other transverse link angles
zero. The linear block of the 1-link produced by the ordered connectors
is a longitudinal difference: for the coordinate order 0,1,2,3, it is
the difference of the averages of r_2 y_{i-1}(3X+r_1), hence of the
block averages of y_{i-1}. It has zero period sum. A fine pure-gauge
longitudinal difference can cancel this or match any prescribed
coarse longitudinal pure-gauge difference, because the linear block
of a fine gauge difference is exactly the coarse difference of its
values at the roots. Choose these successively backwards from the
terminal longitudinal angle zero. Every other curl and residual mean
is then zero. The root-fixed forest transformations leave the block
residuals and plaquette angles unchanged. Thus (1) is the exact
quadratic minimum, including the original forest constraints. In
the Abelian lift, paths on each outgoing transverse 2-link have
angles 3y_{i-1}(3X+r) (each r occurs 27 times), independent of the
longitudinal gauge correction, up to the same endpoint gauge difference
which cancels against the coarse link. Other outgoing directions
have residual mean zero and hence zero quartic transition cost below.

Let L be the positive longitudinal periodic Laplacian
(Lw)_X=2w_X-w_{X-1}-w_{X+1}. Define
\[
 A_i^{\rm lin}=\frac{23}{24}(1-9^{-i}),\qquad
 K_i=(I+A_i^{\rm lin}L)^{-1},\qquad
 z_i=K_i(y_i(X+1)-y_i(X)).
\]
These letters distinguish the linear coefficient A_i^{lin} from
the full classical action A_i. At i=0 the filter is the identity.
The multiplier is precisely the axis restriction of the complete
quadratic symbol in
[layered_ordered_reference.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/history_scalar/layered_ordered_reference.md).

Here is an independent recursion from (1). At transition i write p=z_i(X-1),
w=z_i(X), and mu_X=sum_r y_{i-1}(3X+r)-y_i(X). Vary each incoming
profile angle after minimizing the preceding levels. Its Euler
equation is 27[z_{i-1}(u)-z_{i-1}(u-1)]=mu_X for u in the X block.
The outgoing gradient is -mu_X=z_i(X-1)-z_i(X).
Thus
\[
 \mu_X=w-p,\qquad z_{i-1}(3X+r)=\frac{(2-r)p+(r+1)w}{27},
 \quad r=0,1,2.                                             \tag{2}
\]
The common constant of integration is zero because both filtered
difference profiles have zero sum. To verify the outgoing filter
without assuming its formula, first define w as the unique zero-mean
periodic primitive of mu_X (the sum of the stationary equations gives
sum_X mu_X=0). Equation (2) follows. The difference of adjacent sums
of three incoming angles equals the sum of five successive incoming
differences with multiplicities 1,2,3,2,1. Substituting
F_{i-1}=(I+A_{i-1}^{lin} L)z_{i-1} and subtracting
mu_{X+1}-mu_X gives
\[
 F_i(X)=w+\left(\frac{23}{27}+\frac{A_{i-1}^{lin}}9\right)(Lz_i)_X.
\]
This proves the stated recursion and the filter. The incoming residual
path angles for direction 2, after subtracting the outgoing angle, are
\[
 \left(\frac{23w-32p}{27},\frac{26(w-p)}{27},
                    \frac{32w-23p}{27}\right).              \tag{3}
\]
Indeed their mean is mu_X and their consecutive differences are three
times F_{i-1}(3X) and F_{i-1}(3X+1); Lz_{i-1} vanishes there by
(2). The minimum of (1) is sum_X F_X z_j(X)/2.

## 3. The full quartic coefficient at every finite depth

For real residual path angles r_l, with their actual equal-weight
multiplicities, set m_k=E_l r_l^k. The mean relative quaternion has
real part q(t)=E cos(tr_l/2) and imaginary Cartan component
s(t)=E sin(tr_l/2). Since a^2=q^2+s^2, the exact scalar transition is
4(a-q)=4s^2/(a+q) near zero. Taylor expansion gives the quadratic
coefficient m_1^2/2 and the quartic coefficient
\[
 -\frac{m_1m_3}{24}+\frac{m_1^2m_2}{16}-\frac{m_1^4}{32}.
\]
This proves the preceding zero-mean statement without requiring that
every individual connector path have zero angle. Substitution of all
three angles (3) gives
\[
 T(p,w)=-\frac{(w-p)^2(22031p^2-34990pw+22031w^2)}{1889568}.  \tag{4}
\]
The bare Wilson plaquette contributes -F_0^4/96. No finite-width
normalization correction is inserted in the classical action: the
definition uses exactly the limiting 4(a-q); the earlier comparison
theorem handles finite-width terms.

Iterating (2), with n=3^{j-i}, gives at the incoming level i
\[
 z_i(nX+r)=n^{-2}\left[p+\frac{r+1}{n}(w-p)\right],
 \quad p=z_j(X-1),\ w=z_j(X),\quad 0\le r<n.                 \tag{5}
\]
For a transition at distance s from the terminal scale put n=3^s.
The fourth-degree factor of (4) contributes n^{-8}, and the
transverse multiplicity is n^3. Write D=w-p. The neighboring
interpolation values before the factor n^{-2} have difference D/n
and midpoint p+(r+1/2)D/n. The bracket in (4) equals 9072 times
the square of this midpoint plus 19763 times (D/n)^2. The exact
mean of the squared midpoint over r=0,...,n-1 is
(p^2+pw+w^2)/3-D^2/(12n^2). Thus the total per terminal cell at
this transition is
\[
 -\frac{D^2}{1889568}
 [3024(p^2+pw+w^2)n^{-6}+19007 D^2 n^{-8}].
\]
For the finest Wilson term take n=3^j. Summing the fourth powers
in (5), multiplying by n^3, gives the bare quartic
\[
 -\frac{1}{96n^4}\left[
 \frac{p^4+p^3w+p^2w^2+pw^3+w^4}{5}
 +\frac{D(w^3-p^3)}{3n^2}-\frac{D^4}{30n^4}\right].
\]
Here the exact right-endpoint sum differs from the displayed
symmetrized sum by (w^4-p^4)/(2n) inside the brackets, which
telescopes on the periodic terminal axis. The bracket is also
the average of the two endpoint-oriented sums of fourth powers
of positive linear interpolants; its absolute monomial coefficient
sum equals one.

Combining these finite sums, the complete answer is
\[
\begin{split}
 [t^4]A_j/\#(\text{transverse terminal sites}) &=
  \sum_X P_j((K_jF)_{X-1},(K_jF)_X),\\
 P_j(p,w)={}&-\frac{1}{96\,81^j}\left[
 \frac{p^4+p^3w+p^2w^2+pw^3+w^4}{5}
 +\frac{(w-p)(w^3-p^3)}{3\,9^j}
 -\frac{(w-p)^4}{30\,81^j}\right]\\
 &-\frac{(w-p)^2}{1889568}\left[
 3024(p^2+pw+w^2)\frac{1-729^{-j}}{1-729^{-1}}
 +19007(w-p)^2\frac{1-6561^{-j}}{1-6561^{-1}}\right].
\end{split}                                                  \tag{6}
\]
The amplitude coefficient here is the ordinary Taylor coefficient
(with its factorial included). In particular
\[
 P_1(p,w)=
 \frac{-44177(p^4+w^4)+158024(p^3w+pw^3)-228180p^2w^2}
 {3779136},\qquad P_j(w,w)=-w^4/(96\,81^j).
\]
The constant-flux value agrees with the separately derived
constant-curvature result in PR #53. The polynomial is real symmetric.
Its monomial absolute coefficient sum is uniformly less than 1/4:
the bare sum is at most 1/96, the norm of T is at most
4(22031+34990+22031)/1889568<1/5, positive interpolation substitutions
do not increase this coefficient sum, and the sum of the resulting
multiplicity factors n^{-4} is at most 81/80. Hence the combined bound
is 1/96+81/400<1/4. This does not use the small-coupling limit to
discard any classical coefficient.

## 4. Stronger obstruction: arbitrary plaquette-only nonlinear matching

The existing compact positive reference
[positive_compact_reference.md](../stage40_20261124/reference/positive_compact_reference.md)
and ordered loop reference
[loop_reference_realization.md](../stage35_followup_20261124/compact/loop_reference_realization.md)
coincide on the present Cartan test fields. Their per-transverse-site
action is
\[
 2\sum_X\sin(tF_X/2)(K_j\sin(tF/2))_X+
       2\sum_X(1-\cos(tF_X/2))^2 .
\]
In their quartic jet the coefficient is
\[
 -\frac1{24}\sum_X F_X^3(K_jF)_X+\frac1{32}\sum_X F_X^4.
\]
For period six and the three real momentum profiles at pi/3, pi,
and 2pi/3, the exact coefficient of sum F^4 required to repair the
reference at j=1 is respectively
\[
 -194989/20000000,\quad -4459838/200533921,\quad
 -337693/16777216.                                         \tag{7}
\]
All are distinct. This is stronger than a constant-flux calculation
(the constant-flux coefficient would be +5/486). It proves that
one onsite curvature fourth power cannot match the classical jet.

In fact an arbitrary g-dependent single-plaquette class-function
completion and arbitrary common stiffness cannot give a uniform
next-step scalar residual. To prove this without assumptions on
derivatives of the added class function, compare the scaled period-six
profiles y=(1,-1,1,-1,1,-1)/2 and
y=(1,-1/2,-1/2,1,-1/2,-1/2)*2/3. Their fluxes are respectively six
nonzero angles of magnitude t, and four of magnitude t and two zero.
Subtract the identity action for each profile, divide by its number
of nonzero fluxes and the common transverse multiplicity, and then
subtract these two normalized evaluations. All single-plaquette
class functions cancel exactly, since the two signs are conjugate in
SU(2); all other planes have identity plaquettes. Site-dependent
plaquette functions, if allowed, also cancel after averaging the
test over all translations. The same argument includes every running
local two-curvature term on this one-plane test.

Write R(t) for the resulting reference difference, and A(t) for the
physical first classical action difference. Their quadratic coefficient
is the same nonzero number (27/119-9/32)/2. The quartic coefficient of
A-R is the difference of the second and third entries of (7), hence
nonzero. Therefore A(t)/R(t) is not constant for sufficiently small
positive t. If the residual log density after subtracting a stiffness
s(g) times the reference and the arbitrary local functions were
bounded uniformly, the finite-volume first-step Laplace limit at
these fixed fields would give g^2 s(g) -> A(t)/R(t) for every such t.
Two different t with distinct ratios contradict this. The argument
also holds on a fixed next-block GOOD chart about identity: take all
periods divisible by three, and t sufficiently small before g tends
to zero. The original forest change is analytic at identity and the
fields approach identity there. This result is limited to the stated
reference family and plaquette-only repair; it does not rule out a
nonlocal nonlinear reference. It extends the separate center-flip and
constant-flux obstructions in PR #53.

## 5. A positive, covariant and uniformly local quartic repair

We give a genuine compact trial action, not an unbounded formal
polynomial in plaquette logarithms. Retain the existing positive
reference S_j^+, whose global bound is S_j^+ >= c S_W with
c=(2/pi)^12/722. Keep the complete original reference Hessian and
all winding paths. For each actual plaquette W based at x let
\[
 f_x=-i(W-W^{-1}),\qquad
 \widetilde f_x=f_x/(1+\ell\,\operatorname{Tr}(f_x^2)/2),
 \quad \ell\ge 1/c .
\]
On real compact fields the matrices are traceless Hermitian, with
norm at most 1/(2 sqrt(ell)) after damping, and no larger than
the original norm before damping. Every plaquette remains in the
compact domain. Damping changes no linear curvature term.

For a fixed orientation plane and either of its two coordinate axes
alpha, let w_alpha(x) be the covariant one-dimensional filter of
tilde f, i.e. the sum over all integer displacements n along alpha of
K_j(n) times tilde f(x+n alpha) transported to x on the actual straight
path. For j>=1 its scalar infinite-line coefficients are
\[
 K_j(n)=\frac{q_j^{|n|}}{\sqrt{1+4A_j^{lin}}},\quad
 q_j=\frac{1+2A_j^{lin}-\sqrt{1+4A_j^{lin}}}{2A_j^{lin}}<1/2.
\]
They are nonnegative and sum to one, as follows by solving the
second-order difference equation for the inverse of I+A_j^{lin}L.
At j=0 use the delta kernel. Keep the entire winding paths on the
torus. Write p_alpha(x) for w_alpha(x-alpha) transported to x by the
single inverse link. All arguments now transform at x.

Evaluate P_j(p_alpha,w_alpha) as the normalized trace of its ordered
matrix monomials p^a w^{4-a}, with no commutativity assumption. Each
trace is real by Hermiticity and cyclicity. Define the directional
correction at the plane and site
\[
 D_\alpha=\tfrac12\operatorname{Tr}P_j(p_\alpha,w_\alpha)
 +\tfrac1{24}\tfrac12\operatorname{Tr}(w_\alpha\widetilde f^3)
 -\tfrac1{32}\tfrac12\operatorname{Tr}(\widetilde f^4).
\]
The new trial reference is S_j^+ + Delta S_j, with
\[
 \Delta S_j=\sum_{x,\mu<\nu}
 \left[D_\mu+D_\nu-\frac{1-81^{-j}}{96}
                       \tfrac12\operatorname{Tr}(\widetilde f^4)\right].
                                                               \tag{8}
\]
Set Delta S_0=0. This preserves gauge covariance, translations and
the original full flat Hessian (all four factors vanish at flat
fields). On a one-axis Cartan test in a plane, the orthogonal in-plane
filter is the identity and p=w=tilde f, so its correction equals
(1-81^{-j})Tr(tilde f^4)/192. It cancels the subtraction in (8).
The other in-plane direction gives exactly (6) minus the old
quartic coefficient. Thus the trial action matches the full
classical one-axis quartic at every finite depth. It is not claimed
to match the entire general non-Abelian four-point tensor.

**Uniform positivity.** The coefficient sum of (8) per plane
is at most 2(1/4+1/24+1/32)+1/96=21/32<1. For each matrix argument
f,p,w the pointwise norm is bounded by 1/(2 sqrt(ell)); its squared
norm sum over x is bounded by sum ||tilde f||^2 by positivity of
the convolution weights, Jensen's inequality and unitarity of
transport. Bound two factors of a quartic monomial by the sup norm,
and the other two by the average of their squared norms. Summing
the exact trace monomials gives
\[
 |\Delta S_j|\le\frac1{4\ell}\sum_p\|\widetilde f_p\|^2
 \le\frac{S_W}{2\ell}.
\]
The last inequality uses ||f||^2=4(1-(Tr W/2)^2)
<=8(1-Tr W/2), equal to twice the local Wilson action upper bound.
Consequently
\[
 S_j^+ +\Delta S_j\ge (c/2) S_W
\]
for all compact fields and all depths.

**Uniform actual analytic support.** At complex right Pauli-coordinate
radius s about any real compact center, the full coefficient envelope
of f is at most 2e^{6s}, with nonconstant part at most
2(e^{6s}-1). The denominator changes from its real value by at most
4ell(e^{12s}-1). Choose
s <= log(1+1/(8ell))/12. Its real constant is >=1, so its inverse
is an absolutely convergent local Neumann series with coefficient
sum <=2. Thus the complete envelope of tilde f is <=4e^{6s}.
For displacement n, the real coefficient of the filter is <=2^{-|n|}
and the conjugating word has coefficient factor <=e^{3s|n|}.
The p argument introduces at most one extra edge. Each factor is
assigned its entire actual path and plaquette, of at most |n|+6
sites; the four supports meet at their base point. Choose positive
a,s with 2a+3s <= log(2)/2 and the preceding inverse-radius bound.
The sum of the separate coefficient envelopes of a factor at
support weight exp(2a|Y|) is bounded by
\[
 B=4e^{9s+12a}\frac{1+2^{-1/2}}{1-2^{-1/2}} .
\]
Products of four factors pay B^4. For a root at any site of their
actual connected union, the number of translated anchors is at most
its size |Y|; |Y|e^{a|Y|}<=e^{2a|Y|}/a pays that root. Thus the
complete rooted analytic norm of Delta S_j is <=6B^4/a uniformly
in depth and volume. Inverse words in this argument are holomorphic
inverse continuations, not complex conjugates of complex coordinates.
The proof bounds separate Taylor coefficient suprema and the actual
winding support, rather than inferring support from matrix endpoint
decay.

**Physical scope:** (8) is a reference change only. In the physical
density the opposite scalar compensator must be retained exactly
(i.e. adding Delta S_j to the action requires adding +Delta S_j/g^2
to the interaction in the exponent). Its real bound does not make
that compensator uniformly small as g decreases. A genuinely
matched full nonlinear scalar action still requires the general
non-Abelian momentum tensor and all higher orders, or an integration
scheme paying the entire scalar mismatch without a uniform residual
supremum. The signed-mass physical source normalization (C14) also
remains open. Therefore C15 is not complete, and this work requests
zero additional points.

## 6. Replay and handoff

Run python -I -B verify_axis_quartic.py. The actual rational replay
covers five one-axis profiles with every original ordered 81-path
product and all fine plaquettes, plus five independent simultaneous
linear history solves through depth four (up to 240 scalar history
coordinates). It checks the filter interpolation, path residuals,
quadratic and quartic coefficients and all numbers in (7) against
the independent solves. The replay verifies the finite identities;
the all-depth and positivity statements are the analytical arguments
above, not extrapolations from those tests.

The task is confined to this new proof directory and Issue #68.
No shared ledger or milestone criterion is edited. The score remains
the already recorded 40/100. The separately attributed reviews and new
calculations are linked at the beginning of this file.

Additional exact replay commands from this directory:

```sh
python3 -I -B check_euler.py
python3 -I -B verify_symbolic_quartic.py
python3 -I -B verify_longitudinal_holonomy.py
python3 -I -B verify_axis_sixth.py
python3 -I -B verify_sixth_full_links.py
python3 -I -B verify_sixth_reference.py
```


## Curved terminal signed continuation

The [reviewed terminal-chart packet](continuation/terminal_chart/README.md) extends the complete signed reference and all original source coefficients to a complex neighborhood containing non-Abelian curved terminal fields at the unchanged common kernel width. The fully integrated marginal is zero-free there. Its total radius and inherited finite-volume coupling conditions remain explicit; retained-Majorana scalar-body control and the complete critical next-input theorem remain open.

## Full history Hessian and the normalized-kernel gap

The [new complete history analysis](continuation/scale_history/README.md) proves a linear bound in the number of levels for the classical inverse and an exact full-coordinate witness showing that this growth is present. The same proof gives a uniform inverse estimate from the sum of force norms over levels to the largest solution norm over levels.

A separate full-operator theorem uses every variance term of the actual normalized 81-path kernel. At a kernel-compatible flat history, its scalar-action Hessian has an explicit positive gap uniform in volume and history depth at each common positive width. In the original Pauli coordinates, the inverse of the actual negative-log scalar-weight Hessian is at most 4,844,652,837 for every width greater than zero and at most one quarter. The starting-reference corollary also covers the complete positive reference and the actual classical variational reference, with their distinct exact constants.

Both the core and the later full-gap theorem have separately attributed mathematical reviews. The winding replay retains deck translations before evaluating holonomies. Original Haar measures, all color coordinates and gauge-orbit factors remain. These are flat-center Hessian theorems; a uniform nonlinear chart, every positive-cut estimate, full compensated interaction and the physical next-input conditions still require proof.
