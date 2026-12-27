# The Haar derivative of the sharp root restriction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Weights §§1, 4](gauge_weight.md)
  **b48862a87ad76d1e70707bb647f582671a73238f**.
* [Current (2)–(4), (13)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Deletions (2)–(5)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Bonds §2](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Startup §§1–4](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Support §§2–3](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Rough (1)–(4)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Probes §§2, 4–6](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Retained (1)–(6)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Force (1)–(7)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Suffix (1)–(2)](overlap_equation_suffix_dec27.md)
  **5fa8743df1527e46395b40f01ea808a230f12692**.
* [Cells (1)–(7)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.


## 1. Surface term

Keep the schedule of Force. Fix period $d$,
spacing $a=a_N$, ratio $M=a_0/a$ and inverse
coupling parameter $y=x_N=x+(11/(3\pi^2))\log M$.
Take the common root restriction $\chi_N(o)$
of Support at original site $o$, one on failure
of at least one of the prescribed faces and
zero otherwise. Use the translates of one
signed-permutation invariant neighborhood of radius at most
$b_N=\lceil(\log y)^2\rceil$ including every
face incident to either link of each site
derivative at $o$. Failure means chord
greater than $t_N=S_N/\sqrt y$ with
$S_N=\exp((\log\log y)^2)$.

Use the derivative $\mathcal X_{\nu i}(o)$
of Current with both links, direction $\nu$
and adjoint color $i$. In Deletions (4) for
the restricted equation, the term from
differentiating $\chi_N$ is the insertion
$$
 -\frac{Z_Ng^2}{2h_Nt_N}
      \sum_{\substack{o\\\mathrm{original\ sites}}}
       f(ao)\gamma^\nu X^i(o)\,\mathcal X_{\nu i}(o)\chi_N(o).
                                                                    \tag{1}
$$
Here $X$ is the centered gluino, $f$ the
smooth spin test, $\gamma$ the Euclidean
Clifford matrix, $h_N$ the slot unit,
$g^2=4/(\beta_N-2\kappa)$ the original
coupling at the Wilson coefficient with
collar slope $\kappa$, and
$Z_N=k_1/(a_N\Lambda_N)$ of Rough.
Use the original Euclidean and adjoint
contractions. The derivative in (1) is
a measure. We need it only at roots where
the other coefficients, after integrating
unused conditional draws, do **not** read
the differentiated bond. The slots in the
matrix element need no separation here.

We give an ordinary one-letter insertion
$U$ below. In the normalized integral at
the indicated roots it replaces (1) with
error at most $C_P a^P$ for each fixed
$P>0$. This holds for a bounded number of
original centered coordinates at arbitrary
sites with Borel coefficients independent
of the differentiated link, their absolute
costs and counts bounded by fixed powers of
$M$. It permits a different numerical subset
of roots for each such term. On restoring
the whole smooth root sum, Force (1)–(2),
Suffix (1)–(2) and Cells (2) hold for the
ordinary $U$, with or without the elementary
incidences of Cells. The estimate in Suffix
(1) can be replaced for this $U$ by
$C_{t,d,\epsilon}\exp(-S_N^{2-\epsilon})$
at fixed output $t$ and $0<\epsilon<1$.

## 2. An ordinary insertion supported on actual failures

Do the two link terms separately. At the
chosen link $e$, write $p$ for any one of
its six incident faces. At fixed other
links the angle $\theta_p\in[0,\pi]$ of
the face is the distance on the unit
three-sphere from the value of the link
making that plaquette the identity. Indeed
the plaquette is formed by isometries of
the link, including possibly inversion.
In polar coordinates about that value, use
$\theta=\theta_p$, direction $\omega$ on
the unit two-sphere and probability area
$d\omega$. The probability Haar element is
$(2/\pi)\sin^2\theta\,d\theta\,d\omega$.
The surface is at
$\alpha=2\arcsin(t_N/2)$.

The derivative of failure has **positive**
normal sign. For each $p$ take
$\delta(\theta_p-\alpha)\mathcal X_{\nu i,e}\theta_p$
times the indicator that every other inspected
face passes, where the link summand
$\mathcal X_{\nu i,e}$ includes its coefficient
in Current (2). Indeed locally differentiate
one minus the product of the pass indicators.
The spheres for distinct incident faces
have distinct centers for almost all other
links, since a link of one staple can vary
freely with the other staple fixed on the
sufficiently large torus. Their intersections
then have zero area on each surface, as is
also seen by the two affine hyperplanes in
four real coordinates. A fixed nonincident
face exactly at threshold occurs on a null
set of the other links. Bounded smooth
approximations of each step with nonnegative
unit-mass approximate derivative in the
outward angle give the stated formula by
polar integration. The directional derivatives
of distance are bounded on these shells.
The weighted matrix elements are smooth in
this link by Weights §4. This proves the
formula in the integrals used here, also
for link-independent Borel coefficients.
The minus sign in (1) comes from (4) of
Deletions, with zero Haar divergence.

Use $K=\lceil y\rceil$ and $\Delta=y^{-B}$
with a sufficiently large **fixed** $B>2$.
For the Legendre polynomial $P_j$ normalized
by $P_j(1)=1$ take
$$
 \begin{aligned}
 K_\Delta(s)&=\frac1\Delta
       \sum_{\substack{0\le j<K\\\mathrm{Legendre\ degrees}}}
                (2j+1)(-1)^j P_j(2s/\Delta-1),\\
 \int_0^\Delta K_\Delta(s) p(s)\,ds&=p(0)
                \quad(\deg p<K),\qquad
 |K_\Delta(s)|\le K^2/\Delta\quad(0\le s\le\Delta).
 \end{aligned}                                                     \tag{2}
$$
The shifted polynomials have squared norm
$\Delta/(2j+1)$ and value $(-1)^j$ at zero.
The value bound follows from $|P_j|\le1$
on $[-1,1]$.

Use only $0<s=\theta-\alpha<\Delta$.
At fixed $\omega$ denote by $U^0$ the link
configuration at $\theta=\alpha$ and use
$U^s$ for the actual configuration. Write
$W_\beta$ for the physical face factor of
Weights with $\beta=\beta_N-2\kappa$. In
(1) replace the surface summand for $p,e$
by the function
$$
 \begin{aligned}
 &{\bf1}_{\{0<s<\Delta\}}\,
   {\bf1}_{\{\mathrm{all\ other\ inspected\ faces\ pass\ at}\ U^0\}}
       (\mathcal X_{\nu i,e}\theta_p)(U^0)\,K_\Delta(s)\\
 &\qquad\qquad{}\cdot
      \frac{\sin^2\alpha}{\sin^2(\alpha+s)}
      \prod_{\substack{q\ni e\\\mathrm{incident\ faces}}}
        \frac{W_\beta(U_q^0)}{W_\beta(U_q^s)} .
 \end{aligned}                                                     \tag{3}
$$
Set it to zero off the indicated tests.
In particular the backward transport is
evaluated on the **projected** link.
The six chords are at most $t_N+\Delta$
along the whole radial segment. Thus
$w$ stays above $w(1)/2$ there eventually.
Bound the logarithmic change in the product
by $C(1+\beta_N)\Delta$ using smoothness
near identity. The sine ratio is at most
one. The value of (3) is bounded by
$C K^2/\Delta$, since $\beta_N\le2y$.

Use the sum of (3) in (1) to obtain $U$.
The representation uses only distances,
radial projection and the actual link
vector field. Site rotations act by
isometries on each link. Link reversal
interchanges the two vector fields with
the signed direction and original transport
of Current. The projection commutes with
these isometries. Equivalently symmetrize
the formula for (1) over the finite signed
frame changes, acting on the original
spin and vector indices. This preserves
the estimates below and the surface being
represented, and uses the same scalar
multipliers in every transported frame.


## 3. Error in original vacuum units

For each fixed word let $T$ be its matrix
element between the empty bra and the
original occupied ket as in Bonds §1.
Include $X^i(o)$ in this word. With
$d\mu$ the original gauge measure and
$\mathcal Z$ the single vacuum, we first
prove, uniformly in the varied link and
for the radial derivative on its segment,
$$
 \mathcal Z^{-1}
    \int_{\mathrm{segments}}
       |\partial_\theta^K T|\,d\mu
   \le C_{d,n}\exp\{C(1+K+n)\log(2+K+n+y)\}.                       \tag{4}
$$
Here $n$ is the original word length,
fixed as $N$ increases. The integration
includes all other bonds. The constant
in the growing exponent can be chosen
independently of any fixed $n$ and of
the degree of the polynomial cost in
§1, for $K\ge n$. Use only segments
above the projected tests in (3).

First, for $m\le 3K$ arbitrary centered
coordinates the bound for their integral
of the absolute value is
$$
            C_d\exp\{C(1+m)\log(2+m+y)\}.                         \tag{5}
$$
We record why growing $m$ is allowed
here. Use Probes §§2, 4–6 with **no**
physical marks, no events and all lengths
zero. In particular there is no use of
the estimate on mixed entries or of
group separation in that note. For
$\varepsilon=10^{-9}$ put radius
$y^{-\varepsilon}/(1+m)$ on each
paired coordinate. Repeated coordinates
give zero in a centered word. The initial
sum of the radii is at most
$y^{-\varepsilon}$. At the initial step
the total cost is at most
$C h_N^2 y^{-\varepsilon}$ by Retained
§2. Even with the fixed cover loss it is
below $y^{-\varepsilon/2}$ eventually.
At unchanged radii sum Retained (3) over
the distinguished label. At each step the
single input uses only its old sum and
the other inputs have the geometric bound
there with hit $y^{-\varepsilon/2}$.
No number of labels multiplies that hit.
The nonscalar total therefore contracts
with $L^{-3+\varepsilon}$ on the late
steps of ratio $L$. The scalar extractions
are summable by the same calculation as
Retained (5) at zero lengths. Finitely
many early steps have fixed bounds with
a small total input. All raw costs here
are for one specified pair or are the tree
sums in Retained (3), independent of $m$.
This is precisely the case of decreased
radii in Probes §4. The restriction on
$y^{1/5}$ used for the separated groups
and for mixed entries is unnecessary.
At the fixed output, color enlargement
and restoration cost at most $C_d e^{Cm}$,
by the pure part of Probes (10).
Selecting the coordinates costs at most
$((1+m)y^\varepsilon)^{m/2}$.
Taking the empty output gives (5).
This argument uses positivity of the
whole paired readings, with every
saturated component included.

For $D$ the massless half-overlap and
$j\ge1$ one has at the specified bond
$$
    \sum_{\substack{k,l\\\mathrm{fermion\ coordinates}}}
       \sup |(\partial_\theta^j D)_{kl}|
                         \le j!\,C^{j+1}.                          \tag{6}
$$
The supremum can include all admissible
backgrounds and all unit radial axes.
Indeed the radial line is a one-parameter
group translate. Its complex variation
by $z$ changes the Hermitian Wilson
matrix by an operator supported at the
two endpoints, of norm at most $C|z|$
for $|z|\le1$, using the analytic inverse
on the reverse hop. Use Weights §1 and
the fixed projection contour in Bonds
§2. For $|z|\le c$ with fixed small $c$,
the resolvent and its conjugates by the
distance weights there have bounded norms
by the Neumann series. Subtract the
unvaried resolvent. By the resolvent
identity the entry of this difference
is bounded by
$C|z|\exp(-c'(\mathrm{dist}(k,e)+\mathrm{dist}(l,e)))$,
with distance to the nearer endpoint.
The contour integral, Cauchy inequality
and the two summable distance factors
give (6). No complex extension of $w$
has been used.

Use $K$ labeled derivatives in the
undivided polynomial of Bonds (3), all
on the **same** angular variable. A set
of $j$ derivatives acting together gives
$\lambda^T C\partial_\theta^jD\lambda/2$
in field order with $\lambda$ the bare
Berezin variable and $C$ the charge
matrix. This is the partition formula
by differentiation of the exponential,
now with repeated argument. Bound the
number of partitions by $K^K$ and the
product of their factorials in (6) by
$K!$. The extra at most $2K$ letters
are uncentered. Restore the fine contacts
of Bonds §2 on all pairs except pairs
of old centered slots. There are at
most $(1+n+2K)^{n+2K}$ partial pairings
by specifying a partner or none at each
position. Each contact has bounded norm.
Use (6) before summing all new endpoints,
then (5) on the remaining centered word
of length at most $n+2K$. The resulting
bound is (4).

In polar coordinates (3) times the
full density restores the surface
weights exactly, leaving
$\int_0^\Delta K_\Delta(s)T(U^s)\,ds$
in place of $T(U^0)$. For the integrated
Taylor remainder take absolute values,
interchange the two integrals and use
(2). Its bound at fixed other links
and axis is
$$
    \frac{K^2\Delta^{K-1}}{(K-1)!}
             \int_0^\Delta |\partial_\theta^K T(U^r)|\,dr .
$$
At each $r$ restore the original gauge
and Haar weights by the same bounded
ratios as in (3). By (4), even including
all polynomial costs $M^{C'}$ in §1,
the logarithm of the error is bounded
above by
$$
 C''+C'\log M+2\log K-B(K-1)\log y
           +C(1+K+n)\log(2+K+n+y).
$$
Take $B>2C+4$. After division by $y\log y$
the upper limit is strictly negative.
Since $\log M=3\pi^2(y-x)/11$ this
proves the error assertion. The angular
interpolation was applied only to the
matrix element, with every independent
coefficient held fixed.

## 4. The restored root sum

On (3) the actual face $p$ fails. All the
hard tests and the value of the multiplier
read only a $b_N+O(1)$ neighborhood of
the root. This is inside the $5b_N$ halo
of an assigned endpoint of $p$ eventually.
Keep these values on that assigned group
in Startup §§3–4, also when other failures
occur at the actual links. No background
derivative of a hard argument is taken.
There is a fixed number of choices of
$p,e$ at each root. The gain
$C_j e^{-c'_j S_N^2}$, for $j=J_N$ of
Step, pays $(C K^2/\Delta)^2$, the
unit factors and all placement powers,
even on a group shared by the two
equal-charge occurrences in Force §3.
Indeed $\log y=o(S_N^\eta)$ for any
fixed $\eta>0$, and $(c'_j)^{-1}$ has
the Step delay. The same division of
the gain as in Force §4 leaves the
required event prices.

For plus output (1) has the single
charge $-1$ of the gauge velocity.
The signed symmetry and the profile
are unchanged, so the first integration
and the reading recursion of Support §2
apply with zero good input. More explicitly,
keep the prefactor $Z_N$ outside the
reading recursion. On the row with this
factor removed the failed component has the
first-step bound $e^{-4S_N^{2-\epsilon}}$
in Rough §2 after the stated losses.
Both lifted current coefficients and
the lifted gauge coefficient cost at
most $e^{-2S_N^{2-\epsilon}}$ by the
recursion there. Restore $Z_N$ in Rough
(1), (4). These estimates give
the asserted marginal bound, with the
physical spectator list empty. There is
no charge-plus relevant reading. Reflect
this argument for the opposite output.

The raw site bound in Force §2 is at most
$C_\delta M^{1/2}\exp(C_\delta y^\delta)$
for each $\delta>0$. Force §§3–4 apply
with the same two charges in the square,
using the shared gain above. The short
part of Suffix §2 keeps the insertion on
its assigned group at the first step.
In the long part the entire inspection
window is within the discarded root
neighborhood of Suffix §3 if it meets
the differentiation boxes. Thus no
derivative falls on (3). Cells §§2–4
use only the resulting estimates, the
marginal just proved and polynomial
value bounds on windows, here of radius
$b_N+O(1)$. This proves all the assertions
on $U$. In particular restoring all roots
is done **before** taking a signed
marginal. For the successful region the
derivative is the negative of (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
