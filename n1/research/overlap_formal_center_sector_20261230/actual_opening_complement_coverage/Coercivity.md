# A lower test for opening from local color densities

Paper calculation for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
Renko6626 and OpenAI Codex (subagent /root/gf2). We give a sufficient
condition for part of the **actual** deleted integral in either parity.
It does not require measuring a derivative of the sign, moving a link
or computing the target moment. The condition still involves the
profiles, their concentration and the hard spectrum. We prove no
general prevalence assertion.

## 1. Setting and precedents

Use main `2132234d97c878a75827fbc268fe8642d228f42d`, with paths
A = [adjoint overlap](../../overlap_adjoint_20261205/) and
F = [D11](../../overlap_d11_nonexact_center_flux_20261226/).
The inputs are A/overlap_spin_regulator_dec25.md 19–65,
F/anchors.md 3–52, F/sources.md 176–207 and
A/overlap_occupied_words_dec24.md 23–35.
Also use the following local suppliers in the same research family.

* Q = `first_quartet_integral`, commit
  `4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`,
  local.md (L1),(L2),(L4) and averages.md (A2)–(A5).
* O = `actual_higher_saturation_budget/Opening.md`, commit
  `16d3c3388c4ee82517a573a7b65eded3f7df2d18`,
  §§1–2, (O6),(O8)–(O10).

[A/quartet_gauge_variation](../../overlap_adjoint_20261205/quartet_gauge_variation.md)
(1) already classifies the **continuum** real rank by color Gram
matrices and (2) gives a Wilson semigroup formula at a neutral exact
crossing. [A/rough_quartet_two_link_opening](../../overlap_adjoint_20261205/rough_quartet_two_link_opening.md)
treats a separated two-link second derivative on a specified thermal
class. Compare also A/two_sided_local_quartet_response.md (1)–(4)
and Q/consequence.md (C8). Here we compare a sum of the finite
**first** responses directly to an on-site color quantity with a
summable error, even with ties and an unmatched left line. An
alternative finite Wilson polynomial test removes the curvature
hypothesis. The last step converts either lower bound to O's actual
one-link coverage at the required scale.

Take $V=N^4$ with equal even sides, periodic fundamental $SU(2)$
links, signed adjoint shifts $T_\mu$ with four AP seams and a fixed
closed binary face field $B$. Use the smooth corrected product
$d\mu_B=\prod_f W_\beta((-1)^{B_f} U_f)\,dU=g_B\,dU$ on probability
Haar. Take $H=\Gamma H_0$ mass-one Hermitian Wilson,
$P=(1+\operatorname{sign}H)/2$, $Q_+=(1+\Gamma)/2$, and
$D=Q_+P+(1-Q_+)(1-P)$. One Majorana, positive exponent,
$C=\mathrm{spinJ}^{-1}\Gamma$, $\operatorname{Pf}C=1$.
Use O's $h\in\{0,1\}$ (binary period Pfaffian),
$r=h+2$, $s=\sigma_r$ for ordered massless heights once per skew pair,
$H_j=\prod_{i>j}\sigma_i$, $z_h=\int[m^h]\operatorname{Pf}(C[D+m(1-D)])d\mu_B$.
The ordered scalar budgets are sufficient tests, with no replacement
of F's signed source atoms or mixed factors and no division at zero.

Work on $\mathcal D=\{g_B H_r>0,\ |\nu|=2h,\ s<1/2\}$ as in O.
Let $S,T$ be the right line and left space in Q's tall map, with
the prescribed measurable selection. Use isometries $U,Z$ onto the
two spaces, **ordered here by projection**. $U$ lies in $P$ and
$Z$ in $Q_+$. Thus $(U,Z)$ spans $(S,T)$ when the Wilson space
is smaller or equal, $(T,S)$ otherwise. Use paired columns under
$\mathrm{spinJ}$ times conjugation. Put $A_U=\|U\|_{\rm HS}$,
$A_Z=\|Z\|_{\rm HS}$, the square roots of complex column counts.
The principal planes give
$$
 \|Q_+ U\|=\|P Z\|=s,\quad
 \|D U\|,\|D Z\|\le s,\quad
 P Z=U(U^\dagger Z).
$$
This uses the extra zero directions when the dimensions differ.

A mark $e=(x,\mu,a)$ varies the link on the right along
$-i\sigma_a^{\rm Pauli}/2$, so the real adjoint infinitesimal is
$J_a v=\mathbf e_a\times v$. Derivatives are in the raw angle.
A fixed common rescaling of the Lie axes just rescales the derivative
and the associated constants. Write
$$
 L_e=Z^\dagger\dot P_e U,\qquad d_e=\|L_e\|
          =\|L_e\|_{\rm HS}/\sqrt2 .                              \tag{C1}
$$
These are Q's first Schur response in norm. Indeed $[\dot P,P]U=\dot P U$,
so parallel transport differentiates the restriction to this block
or its adjoint. The two off-diagonal Schur factors vanish at zero.
Quaternionic symmetry gives two equal singular values counting
zeros, since the smaller complex side has dimension two.

## 2. A summed color test with explicit error

Write $U_-=(1-Q_+)U$. At each site take the positive color matrices
$G_U(x)$ and $G_Z(x)$ by summing $v v^\dagger$ over all color columns
$v\in\mathbb C^3$ obtained by fixing a spin coordinate and frame
column of $U_-(x)$ and $Z(x)$ respectively. They are real by pairing
with $\mathrm{spinJ}$ conjugates. For a set of sites $X$ let
$$
 J_X=\sum_{x\in X}
 \sqrt{\operatorname{tr}G_U(x)\operatorname{tr}G_Z(x)
          -\operatorname{tr}(G_U(x)G_Z(x))},\qquad
 d(x)=\Big(\sum_{\mu,a}d_{x\mu a}^2\Big)^{1/2}.
$$
Both are invariant under basis choices within the selected spaces.
The color quantity vanishes at a site precisely when one profile
vanishes or the two matrices are supported on the same real line.
This follows by normalizing nonzero matrices to trace one and using
the top eigenvalue bound. More quantitatively, if either normalized
matrix has top eigenvalue $\le1-\delta$, that site contributes at
least $\sqrt{\delta\operatorname{tr}G_U\operatorname{tr}G_Z}$.

For any stack $Y$ let
$g_Y^2=\sum_\mu\|(T_\mu-1)Y\|_{\rm HS}^2$ and put
$$
 \begin{aligned}
 E={}&24s A_U A_Z+3(A_Z g_U+A_U g_Z)\\
 &+6\sqrt2\big[A_Z(2s A_U+2g_U)+A_U(2s A_Z+2g_Z)\big].
 \end{aligned}
$$
Our first comparison is
$$
 \boxed{\displaystyle
 \left|\sum_{x\in X} d(x)-\tfrac12 J_X\right|
           \le E/(2\sqrt2) .}                                     \tag{C2}
$$
It has no factor for the number of sites. A curvature-only
substitution for each $g_Y$ ($Y=U,Z$) is
$$
 g_Y^2\le28s^2 A_Y^2+2\operatorname{Tr} Y^\dagger W Y,               \tag{C3}
$$
where $W(x)$ is thirty times the maximum adjoint plaquette chord
among faces with a vertex within four steps of $x$. This is
[A/plaquette_low_mode_count](../../overlap_adjoint_20261205/plaquette_low_mode_count.md)
(2)–(3) applied columnwise. The proof there uses unitarity and the
face commutator only. The four signs are flat and center corrections
disappear in the adjoint. This retains the local form bound used in
F/sources.md 334–363.

**Proof.** For arbitrary stacks $Y,V'$ sum over all twelve marks
per site to obtain
$$
 \sum_e\|(V')^\dagger\dot H_e Y\|_{\rm HS}
       \le12\|V'\|_{\rm HS}\|Y\|_{\rm HS},\qquad
 \sum_e\|(V')^\dagger\dot P_e Y\|_{\rm HS}
       \le6\sqrt2\|V'\|_{\rm HS}\|Y\|_{\rm HS}.                    \tag{C4}
$$
For fixed color axis, on each directed hop put the complementary
spin projector $(1\mp\gamma_\mu)/2$ on the input and on the output
test after multiplication by $\Gamma$. These factors commute with
the color maps of norm one. Summing squares over the two directions
of each axis uses complementary projections at every site.
Cauchy–Schwarz costs $4\|V'\|_{\rm HS}\|Y\|_{\rm HS}$, then sum
over three color axes. For the second inequality differentiate the
sign resolvent, with $R_t=(H-it)^{-1}$,
$$
 \dot P_e=-\frac1{2\pi}\int_{\mathbb R} R_t\dot H_e R_t\,dt .
$$
Apply the first inequality to the transformed stacks and integrate
$(1/2+t^2)^{-1}/(2\pi)$, using the Wilson support gap.

Differentiating $PH=HP$ and using $PU=U$ gives
$$
 2L_e=Z^\dagger\dot H_e U-(P Z)^\dagger\dot H_e U
       -Z^\dagger\dot P_e(H-1)U+((H+1)Z)^\dagger\dot P_e U .
$$
Replacing the first $U$ on the right by $U_-$ in the first term
costs at most $12s A_U A_Z$ summed over marks, and the second
term costs at most the same. Since
$H_0=-1+\sum_\mu \mathrm{inc}_\mu$ and
$\mathrm{inc}_\mu^\dagger\mathrm{inc}_\mu=2-T_\mu-T_\mu^\dagger$,
$$
 \|(H-1)U\|_{\rm HS}\le 2s A_U+2g_U,\qquad
 \|(H+1)Z\|_{\rm HS}\le 2g_Z.
$$
Thus (C4) pays the indicated terms of $E$ (with slack).

Write $O_e$ for the signed adjoint hop from $y=x+\hat\mu$ to $x$,
and $J_{ea}=O_e J_a O_e^T$. The scalar Wilson hopping drops out
between opposite chiralities. The two directed terms of
$Z^\dagger\dot H_e U_-$ are
$$
 \tfrac12 Z_x^\dagger\gamma_\mu J_{ea}(O_e U_{-,y})
 +\tfrac12 (O_e Z_y)^\dagger\gamma_\mu J_{ea} U_{-,x}.
$$
The plus between them uses the derivative of the **inverse** on
the backward hop and the minus in the Wilson difference. Replacing
the transported neighbors by their values at $x$ gives
$C_e=Z_x^\dagger\gamma_\mu J_{ea} U_{-,x}$.
The summed cost is at most $3(A_Z g_U+A_U g_Z)$ by
Cauchy–Schwarz in sites and directions and the three axes.
This proves $\sum_e\|2L_e-C_e\|_{\rm HS}\le E$.

At each $\mu$ the three $J_{ea}$ are an orthogonal change of the
three cross-product axes. The four Weyl blocks of $\gamma_\mu$
are a complex orthogonal basis of two-by-two matrices, each of
squared Hilbert–Schmidt norm two. Indeed the chiral trace of
$\gamma_\mu\gamma_\nu$ vanishes for distinct indices by conjugating
by $\gamma_\mu\gamma_\rho$ for a third index $\rho$. Parseval
in the spin indices and
$\sum_a|v^\dagger J_a u|^2=|v|^2|u|^2-|v^T u|^2$
give exactly
$$
 \sum_{\mu,a}\|C_e\|_{\rm HS}^2
   =2(\operatorname{tr}G_U\operatorname{tr}G_Z
                              -\operatorname{tr}(G_U G_Z)).
$$
Here reality of the summed color matrices handles the transpose.
The reverse triangle inequality in each outgoing group and (C1)
now prove (C2). This estimate does not infer response from a
Wilson gap alone.

**Local version.** Write $X_l$ for the graph $l$-neighborhood.
For any integer $l\ge2$ the right side of (C2) can instead be taken as
$$
 C\left(s+l^{-1}+
  \sqrt{\sum_{Y=U,Z}\operatorname{Tr}Y^\dagger
                    \mathbf1_{X_{2l}} W Y}\right).                 \tag{C5}
$$
To see this, truncate $(H-1)U,(H+1)Z$ in the commutator terms to
$X_l$. The tails in (C4), when summed just on marks based in $X$,
cost $C e^{-c l}$. Indeed the resolvent from outside $X_l$ to
$X_1$ has this extra factor in operator norm by the exponential
row and column sums from the gap (conjugate by a small exponential
distance weight as in Q/local 125–146). Apply the directed-hop
Cauchy–Schwarz proof to the restricted endpoints. Inside $X_l$
the gradient and increment terms are controlled using
$\chi(x)=\max(0,1-\operatorname{dist}(x,X_{l+1})/(l-1))$ and the
gradients of $\chi Y$, since $\chi=1$ on $X_{l+1}$. The form (3)
of the same low-mode paper bounds these by the square root of
$28\|D\chi Y\|_{\rm HS}^2+2\operatorname{Tr}Y^\dagger\chi^2 W Y$.
Here $\|D\chi Y\|_{\rm HS}\le C(s+1/l)$ by commuting the cutoff
through $D$ using its exponentially summable kernel with one
distance factor. This proves (C5) without a condition on distant
curvature.

## 3. Alternative test on arbitrarily rough supported fields

A finite-range polynomial in Wilson hops on the two supplied
profiles eliminates the gradient error. Define $Z_0=Z-U(U^\dagger Z)$,
$U_b=(1-H/7)^b U$ and $Z_a=(1+H/7)^a Z_0$.
For integer $m\ge1$ use
$$
 C^{[m]}_e=\frac1{14}\sum_{n=0}^{m-1}2^{-n}\sum_{a=0}^n
  {n\choose a} Z_a^\dagger\dot H_e U_{n-a},\qquad
 J_X^{[m]}=\frac1{\sqrt2}\sum_{x\in X}
       \Big(\sum_{\mu,a}\|C^{[m]}_{x\mu a}\|_{\rm HS}^2\Big)^{1/2}.
$$
The differentiated stencil here consists only of the two elementary
hops. The notation $a$ in the binomial sum is independent of the
mark axis. Once the frames and their mutual overlap are given, only
radius $m$ about each site enters. Put $\rho=1-1/(7\sqrt2)$. Then
$$
 \boxed{\displaystyle
 \left|\sum_{x\in X}d(x)-J_X^{[m]}\right|
       \le 6 A_U A_Z\rho^m .}                                     \tag{C6}
$$
Indeed the spectrum of $|H|$ lies in $[1/\sqrt2,7]$ by the Wilson
gap and $\|H_0\|\le3+4$ (four hopping sums of complementary
projections times unitary shifts). On $Z_0$ the Wilson sign is
negative, and on $U$ it is positive. Across eigenvalues $y<0<x$
the divided difference of the positive projection is $1/(x-y)$.
Its geometric expansion in $1-(x-y)/14$ gives the displayed
series by the binomial formula. Both transformed stacks have norm
at most their original Hilbert–Schmidt norm times $\rho$ to the
respective power. By (C4) the error summed over **all** marks
is bounded by $12 A_U A_Z\rho^m/[14(1-\rho)]$ before the
$1/\sqrt2$ factor. This proves (C6), including degeneracies inside
each sign. A fixed accuracy for the total response costs fixed
range, independently of volume and of the smallest hard height.

## 4. A lower bound for O's actual score

Fix $j=h+1$ or $r=h+2$, target $w=w_j$ of O §5
($w_{h+1}=\lambda^{h+1}$ and $w_r=\lambda^{r/2}$),
$\tau=L'w$ with deterministic $L'\ge1$ and $\tau$ below O's
opening cutoff. Use the singleton grid $\{\tau\}$, a fixed order
$p\ge1$ in the menu and O's weights
$$
 a_e=\|K_e S\|_{\rm HS},\qquad b_e=\|K_e T\|_{\rm HS},\qquad
 K_e(x)=\exp[-\kappa\operatorname{dist}(x,e)].
$$
In these norms the spaces denote orthogonal projections.
For a site set $X$ let $I$ contain all twelve outgoing marks per
site. Require every link of $I$ to be allowed, e.g. its affected
faces lie in the prescribed fixed compact inner collar. Take
$$
 R_e=1+\sqrt\beta+\|G^{-1}K_e\|_{\rm HS}+\|K_e G^{-1}\|_{\rm HS}
$$
with $G$ Q's hard block. Use the extra radius term of Q/averages
65–83 if using variable collars. For the hard right projection
$P^g_\tau$ on $[\tau/(2L),2L\tau]$ of O, set
$$
 Y_f=\|K_f P^g_\tau\|_{\rm HS}^2,\qquad
 D_e=\sum_{f:Y_f\ge c_0 a_e^2/4}Y_f .
$$
The constant $c_0$ here is the fixed number in (O3), unrelated to
the vacuum. For $\sum_{x\in X}d(x)$ choose any displayed lower
test, or take their maximum with zero.
$$
 \mathcal J_X= \tfrac12 J_X-E/(2\sqrt2),\qquad
 \tfrac12 J_X-\text{error in (C5)},\qquad
 J_X^{[m]}-6 A_U A_Z\rho^m .
$$
With constants depending only on the fixed opening convention and
order, put
$$
 \begin{aligned}
 \mathcal B_X&=C_p\sum_{e\in I}
   \min\{a_e b_e,(a_e b_e)^{1/(p+1)}(\tau R_e)^{p/(p+1)}\},\\
 \mathcal D_X&=C\sum_{e\in I:D_e>M} a_e b_e,\qquad
 F_X=[\mathcal J_X-\mathcal B_X-\mathcal D_X]_+.
 \end{aligned}
$$
Then on $\mathcal D$ with $s\le w$,
$$
 \boxed{\displaystyle B_{M,L'}(w)\ge c F_X^2.}                     \tag{C7}
$$
This holds simultaneously over the choices of $X$ and $m$. The
constants in the penalties are sufficiently large, fixed by
Q (L4) and (A3). There is no small-denominator assumption in
(C2) or (C6). The actual hard inverse cost enters (C7).

Indeed Q (L4) gives $d_e\le C a_e b_e$. Keeping only the first
Taylor coefficient in the order-$p$ test (A3) gives
$$
 q_e\ge c_p d_e^{(p+1)/p}/[(a_e b_e)^{1/p} R_e].
$$
Thus $\mathcal B_X$ pays $\sum d_e$ over all marks with $q_e<\tau$.
The penalty $\mathcal D_X$ pays all marks failing the competition test.
Since $\sum_{e\in I}d_e\ge\sum_{x\in X}d(x)$, the remaining marks
contribute at least $F_X$. Their sum of $d_e$ is bounded by
$C(\sum_{\rm remaining}a_e^2)^{1/2}(\sum_e b_e^2)^{1/2}$.
The second sum is uniformly bounded by exponential summability and
bounded soft rank. Every remaining mark contributes $a_e^2$ to O's
score, proving (C7).

In particular take the supremum $F_*$ of these $F_X$ at each field,
putting zero off $\mathcal D$. This is measurable by finite site
choices and countably many polynomial orders $m$, with fixed
derivative menu. Invoking O (O8) gives the undivided bound
$$
 \boxed{\displaystyle
 \lambda^j\int_{s\le w} H_j F_*^2\,d\mu_B
          \le C_p\frac{1+M}{(L')^2} z_h .}                         \tag{C8}
$$
No assumption of a positive odd denominator occurs. On any
measurable part of the low event where $F_*\ge\delta>0$, this
costs $C_p(1+M)/(L'\delta)^2$ in units of $z_h$. A weighted fraction
$\ge c(1+M)/(L'\delta)^2$ of a proposed region with this property
suffices for (O9) there. If the full rescaled low budget divided by
$z_h>0$ diverges with fixed $M,L'$, (C8) instead forces $F_*\to0$
in probability under the corresponding normalized **low deleted**
law. This is a statement about that tilt, with all soft masses
computed on the original field.

### A version with only concentration, color and spectral inequalities

Here is one way to use the criterion on a family of fields without
evaluating any Taylor coefficient, stencil powers or response
directions. Take $L'=1$, $M$ fixed and suppose that one can select
$X$ of size $n\ge1$ with allowed marks, and

1. $\sum_X\sqrt{\operatorname{tr}G_U\operatorname{tr}G_Z}\ge b>0$,
   with $\operatorname{tr}(G_U G_Z)\le(1-\delta)
   \operatorname{tr}G_U\operatorname{tr}G_Z$ there, $\delta>0$ fixed.
2. The curvature sum in (C5) is $o(1)$ for some $l\to\infty$, or
   the two global gradient norms are $o(1)$. Take $w\to0$.
3. $w\sum_{e\in I} R_e=o(1)$. For example local hard inverse norms
   $O(1+\sqrt\beta)$ on the compact collar suffice if
   $n=o(1/[w(1+\sqrt\beta)])$.
4. For some $\xi>0$ with $n\xi=o(1)$,
   $\sum_{f:Y_f\ge c_0\xi/4}Y_f\le M$.

Then $B_{M,1}(w)\ge c b^2\delta$ eventually. Indeed
$\mathcal J_X\ge b\sqrt\delta/2-o(1)$ and Hölder gives
$\mathcal B_X\le C_p(w\sum_I R_e)^{p/(p+1)}$ since
$\sum a_e b_e\le C$. Marks with $D_e>M$ have $a_e^2<\xi$ by (O10)
so $\mathcal D_X\le C\sqrt{n\xi}$. A hard band of bounded rank
works with a suitable $M$. Alternatively if the diagonal trace
is $O(m_0/V)$ at rank $m_0=o(V/n)$, exponential summability gives
the test with $M=0$ by taking $\xi$ slightly above the largest
scaled $Y_f$. The conditions need not be imposed on the full
support. Their failure on some fields, including wholly spread
states, is consistent with this implication.

This complements the upper obstruction of Q (C8). Small response
on any allowed, concentrated, low-cost part now requires small
**common** soft mass there, near alignment on its overlap, or a
significant error term. In the last case the polynomial test
(C6) remains available. A gap for the Wilson sign, or concentration
of just one line, does not imply these lower hypotheses. The
index-protected extra-zero component outside $\mathcal D$ still
needs separate treatment for $j=r$. Nothing here compares different
flux integrals, estimates the likelihood of the four conditions,
or supplies the missing global (O9).

## 5. A lower bound on real fields with no effective opening

Here is a check that a large summed response, even distributed
over a positive fraction of the links, can be insufficient. Use
`actual_one_link_opening_coverage` at
`f307b2962259547cec44d6081b84733c9f452b2d`, Flat.md §1 and
Local.md (L3),(L6)–(L8). Take its zero-flux commuting constant links,
four equal detunings $1/N$, and the entire fundamental chord
$\ell^2$ ball of radius $R=o(1)$ around that flat field. This
includes $R=\kappa_0/\sqrt\beta$ at logarithmic coupling. Uniformly
in the ball and in the selected singular line,
$$
 \sum_x d(x)\ge 1/\sqrt2-o(1),\qquad
 \max_e d_e\le C/V.                                                \tag{C9}
$$
In particular at least $cV$ **distinct links** have some axis with
$d_e\ge c/V$. Yet no mark reaches the target for any fixed menu
when $V(1+\sqrt\beta)w\to\infty$, by Local (L8).

To prove the lower bound first work at the flat field. Its two
charged waves have height $s_F\asymp N^{-2}$. At either charge the
Wilson positive projection in the chiral splitting is
$$
 \begin{pmatrix}
 s_F^2 I & \pm i s_F\sqrt{1-s_F^2}\,A\\
 \mp i s_F\sqrt{1-s_F^2}\,A^\dagger &(1-s_F^2)I
 \end{pmatrix},
$$
where $A$ is the unitary Weyl symbol in the common sine direction,
by Flat §1. Take any paired Wilson-positive isometry $U_F$ for one
line in these waves and $Z_F=Q_+U_F/s_F$. In each fiber $Z_F$ is
obtained from $(U_F)_-$ by $A$ on spin and a quarter turn $J$ in
the real charged color plane, divided by $\sqrt{1-s_F^2}$.
Indeed $J$ acts by $\pm i$ on the two charge eigenvectors.
Thus $G_Z=J G_U J^T/(1-s_F^2)$ on this plane. There
$\operatorname{tr}G_U=2(1-s_F^2)/V$ by constant wave modulus
and orthogonal colors. For a real symmetric two-by-two matrix
$G$, $JGJ^T=(\operatorname{tr}G)I-G$. Therefore
$\operatorname{tr}(G_U G_Z)=2\det(G_U)/(1-s_F^2)
\le2(1-s_F^2)/V^2$, giving $J_{\rm all}\ge\sqrt{2(1-s_F^2)}$.
This argument does not fix a preferred charge at the tie.

Throughout the ball the index is zero, all four soft heights are
$s_F+O(R/N^2)$ and the hard gap is at least $1/(2N)$. Choose
$Z=Q_+U/s$ in the actual soft group. Let $P_f$ be the flat Wilson
positive projection and $P_w$ the full eight-dimensional flat wave
projection. They commute, and $P_w$ commutes with $Q_+$.
By Local (L6) and the equal-rank projection estimate there,
$\|(1-P_w)U\|_{\rm HS}+\|(1-P_w)Z\|_{\rm HS}\le CR/N$ and
the site supremum norms are at most $C/N^2$. Moreover
$\|(1-P_f)U\|_{\rm HS}\le CR/N^2$ by
$P-P_f=\Gamma(D-D_F)$ and Local (L3).
Project $U$ to $P_f P_w$ and polar-normalize the two columns to
obtain $U_F$. The normalizing factor differs from identity by
$O(R^2/N^2)$ by the squared leakage. Hence
$\|U-U_F\|_{\rm HS}\le CR/N$ and
$\|Q_+ U_F-P_w Q_+U\|_{\rm HS}\le CR/N^2$.
After division by $s_F$ and use of the height comparison this gives
$\|Z-Z_F\|_{\rm HS}\le CR$. The map to $J_{\rm all}$ is Lipschitz
in these two frame norms on bounded stacks, by the on-site
Parseval identity in §2, the reverse triangle inequality and
Cauchy–Schwarz in sites (use fixed cross-product axes in that
identity). Since $\sup W\le C R$, (C2)–(C3) give the asserted
lower bound. The upper bound follows from Q (L4) with the actual
site supremum bounds. Summing the per-link caps proves the count.
Every strict ball of positive radius here has positive Haar and
deleted mass. No lower estimate of its fraction of the whole
deleted law follows.

### 5.1. Persistence on the alternating fields and their full link neighborhoods

Take the field $B_*$ of [Bloch](Bloch.md) (B1) at zero external
flux and the flat field there with the same detuning. Write
$\epsilon=\beta^{-1/2}$, $\theta=\beta^{-1/3}$. Throughout the
fundamental chord **supremum** ball of radius $\kappa\theta/N$
around $B_*$, for $\kappa$ sufficiently small and $N,\beta$
large, we have
$$
 \sum_x d(x)\ge 1/\sqrt2-C\kappa-o(1).                             \tag{C10}
$$
Here $\kappa$ is a ball constant, independent of the localization
exponent in §4. This is uniform over the ties, does not use an
inverse bound in the site supremum norm and holds for the actual
positive-density fields. By the site supremum bound in
[Rough](Rough.md) on this ball, (C10) again implies at least $cV$
distinct links with some $d_e\ge c/V$ while the fixed-menu opening
scales are bounded by $C_p/[V(1+\sqrt\beta)]$.

**Proof.** In each of the two exceptional wave pairs of (B5) use
the isometry $W_\epsilon$ of Bloch §2. It intertwines chirality,
since $D^\dagger D=(D+D^\dagger)/2$ commutes with $\Gamma$,
as does the first-wave projection. The pair of isometries
intertwines the paired antiunitary too. In fact conjugation of the
AP wave interchanges the two exceptional orbits, preserving which
wave is first, and the formula for $W_\epsilon$ is equivariant
under this exchange and spin conjugation. Smoothness gives an
$O(\epsilon)$ difference from inclusion in operator norm.

Construct a comparison matrix $D_*$ by keeping $D(B_*)$ except on
these two identified twelve-dimensional low blocks. There replace
$D_{\rm lo}(\epsilon,p,\alpha)$ by $D_{\rm lo}(0,p,\alpha)$ in the
$W_\epsilon$ coordinates. This preserves normality and both spin
symmetries. Let $A$ be the isometry from the rank-eight flat
charged space $P_w$ in §5 to these two blocks induced by the
same $W_\epsilon$, with $A^\dagger$ mapping back into $P_w$.
Thus $AA^\dagger$ reduces $D_*$ and $A^\dagger D_*=D_F A^\dagger$.
The complementary gap is at least $c/N$ by (B4)–(B5) and the
other flat first-wave colors. For the actual operator $D$ put
$\Delta=\epsilon^2+\kappa\theta$. Then
$$
 \|D-D_*\|\le C\Delta/N,\qquad
 \|P_f A^\dagger-A^\dagger P\|\le C\Delta/N .
$$
Indeed (B4) applies at momenta $O(1/N)$, and changing the links
in the ball costs $O(\kappa\theta/N)$ by the finite stencil and
the sign resolvent. For the second inequality use
$P=(1+\Gamma(2D-1))/2$ and chirality intertwining.
The actual group of heights near zero is separated from the
rest, with all four skew heights $s_F+O(\Delta/N)$, positive since
$s_F\asymp\theta/N$ and $\Delta/\theta=\kappa+o(1)$. The strict
collar and zero index persist by contracting the small errors.

For each of the eight soft eigenvectors of $D$, the eigenvalue
equation projected off $AA^\dagger$ and the shifted hard inverse
of $D_*$ give leakage $O(\Delta)$. The same holds for $U,Z$ in
Hilbert–Schmidt norm since both lie in this group. Choose
$Z=Q_+U/s$. Set $B_1=P_f A^\dagger U$ and normalize its columns
by $U_F=B_1(B_1^\dagger B_1)^{-1/2}$. Both projections preserve
the pairing in this construction. We have
$$
 \|B_1-A^\dagger U\|_{\rm HS}\le C\Delta/N,\quad
 \|1-B_1^\dagger B_1\|\le C\Delta^2,\quad
 Q_+B_1=s A^\dagger Z+O(\Delta/N).
$$
The middle estimate adds squared losses from the two projections.
Crucially $\|Q_+B_1\|\le s_F$, since $B_1$ is in the flat
Wilson-positive charged plane. Thus normalization costs only
$O(\Delta^2)$ in $Z_F=Q_+U_F/s_F$. It follows that
$$
 \|U-U_F\|_{\rm HS}\le C(\epsilon+\Delta),\qquad
 \|Z-Z_F\|_{\rm HS}\le C(\epsilon+\Delta/\theta).
$$
Here we used the $O(\epsilon)$ distance of $A$ from inclusion,
the leakage, and $|s-s_F|/s_F\le C\Delta/\theta$. Comparing the
unnormalized positive chiral components only to precision
$O(\epsilon)$ would not suffice. The flat argument in §5 applies
to any such $U_F$ at this new equal detuning, and
$\sup W\le C(\epsilon+\kappa\theta/N)$. Lipschitz continuity of
$J_{\rm all}$ and (C2)–(C3) prove (C10).

## 6. Exact checks

Run `python3 -I -B coercivity_checks.py` with SymPy. The Clifford
frame is one explicit realization of the Weyl identities. The
checks concern finite algebra, independently of asymptotic or
gauge-integral estimates.

The local run produced

```text
Weyl and adjoint completeness, 24 signed hop pairs passed
Color Gram comparisons 24
Projection sign, 16 spectral pairs through order 20 passed
Opening threshold comparisons 288
Detuned Wilson lines and color quarter turn passed
```
