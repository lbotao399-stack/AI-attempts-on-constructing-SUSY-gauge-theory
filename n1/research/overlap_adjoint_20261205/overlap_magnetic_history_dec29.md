# Matching the stationary graph on the magnetic patch

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap C16–C17, U03 and U14. Li Botao, operator.
OpenAI Codex GPT-6 /root, derivation and formalization, 29 December 2026 UTC.
Input `6ee5a2038812bce0b781bab5b3d7a113ee52cf5d`. [Replay](MagneticHistory/README.md).

Use [Stationary §3](overlap_occupied_stationary_dec24.md)
(blob `be6db9289afcec35ad04616a858153b785a437dd`),
[Rectangular (3)–(8)](overlap_occupied_determinant_dec24.md)
(blob `99ccc444c8cc938df7160bc6f07061d8c77ef898`) and
[Ends (8)](overlap_occupied_ends_dec24.md)
(blob `3c27ff60b3809220492baf75556549295d15ff1b`).
The November source is [Lemma 119.1, pp. 961–965 and Theorem 8.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The coefficients are fitted at periodic spin. The magnetic reading uses
the transition functions of [Reference](overlap_magnetic_reference_dec28.md).
The four antiperiodic axes of the physical theory remain fixed.

## 1. What the induction uses

Take the fine and coarse sides $Ln,n$. For each step supply the
stationary field $V$, its tree derivative $A_{\rm tr}$, the two
projections and rectangular columns of Rectangular (3), continuous
at the identity along link curves. Supply the inverse at the free point,
with the free ends $E_p^\dagger,E_h$ and color-diagonal $E_h$.
The tree derivative takes gauge differences to gauge differences.
On ordinary plaquettes its curl is the given coarse curl row $\Psi$.
[InputEstimates](MagneticHistory/RegisteredHistory.lean) takes the
bounds of §§3–4 below.

Write $G_{s+1,1},G_{s+1,2}$ for the two incoming rows and $G_{s,1},G_{s,2}$
for the outgoing rows. In the transferred graph $Y(G)$ evaluate the
incoming row at $V$. In the coarse graph use the actual coarse projection
$H$ and write $C_s(G)=(1-H)GH$. For the two residuals
$$
 Y(0),\qquad Y(G_{s+1,1})-C_s(G_{s,1})
$$
[OriginalTaylor](MagneticHistory/StationaryTaylor.lean) takes site
covariance along real link variations. It takes the first Taylor
coefficient of the first residual and the expansion of the second
through degree two, **allowing a linear term** in the true Lie link
coordinate. Their ordered degree-one and degree-two link arrays satisfy
Stationary (4). No inverse along the varying fields, graph derivative,
vanishing linear coefficient of the second residual, gauge identity for
either Taylor array or bound on the output graph is a hypothesis.

The conclusion concerns every history with these data. It does not
construct the stationary minimizer or establish the analytic input
bounds for the interacting measure.

## 2. The two projected matches

For fine projection $P$ and displacement $C_{\rm gr}=(1-P)GP$,
extend the rectangular column by zero on the unused spaces. In
[FreeCompressionLimit](MagneticHistory/FreeCompressionLimit.lean)
the extended column $A$ and its domain projection are
$$
 A=\big[\,A_F(P+C_{\rm gr}),\ A_G(1-H)\,\big],
 \qquad R=\operatorname{diag}(P,1-H),\qquad AR=A,\quad R^2=R.
$$
At the free point let $A(0)^{-1}$ be the inverse with image in
$\operatorname{ran}R(0)$. Then
$$
 AA(0)^{-1}\longrightarrow 1,\qquad
 A(0)^{-1} A+1-R\longrightarrow 1.
$$
Both determinants tend to one. On their common invertible neighborhood
take
$$
 \binom K T=R A(0)^{-1}(A A(0)^{-1})^{-1}.
$$
Multiplication on the left by $A$ gives one. Also
$$
 (A(0)^{-1} A+1-R)
 \left(\binom K T A-R\right)=A(0)^{-1}A-A(0)^{-1}A=0.
$$
Thus $\binom K T A=R$ and both rows converge to the free rows.
This argument uses the same two determinants for each choice of input
graph tending to zero. See [MovingInverse](MagneticHistory/MovingInverse.lean).

For two graphs $G,F$ at fixed links attach subscripts $G,F$ to
the two inverse rows. Use $T_F A_F(P+(1-P)FP)=0$ and
$T_F A_G T_G=T_G$. Multiplying $A(G)\binom{K_G}{T_G}=1$
by $T_F$ gives
$$
 T_G-T_F=T_F A_F(1-P)(F-G)P K_G.
$$
Here $A_F,A_G$ retain the fine and coarse column meanings of Rectangular.
Since $Y(F)=-T_F A_G H$,
$$
 Y(F)-Y(G)=T_F A_F(1-P)(F-G)P K_G A_G H.                 \tag{1}
$$
In [RectangularLimit](MagneticHistory/RectangularLimit.lean)
the two ends in (1) belong to different inverse rows even at nonzero
links. Only after taking the limit do they become the free ends.

Let $t$ be the real curve parameter and $B$ the velocity of the
Lie link coordinate at the identity. For degree $k=1,2$ take $G=0$
or $G=G_{s+1,1}$, respectively, and $F=G+G_{s+1,k}$. The limit of
$t^{-k}$ times (1) is precisely
$$
 E_p^\dagger [G_{s+1}]_k(A_{\rm tr}B) E_h .
$$
Indeed the ordered product has $k$ circulation factors. Each divided
by $t$ tends to its linear circulation, including a winding.
Transporters at zero contribute their **identity entries**.
On a fixed finite torus the maximum of the divided plaquette and period
chords is eventually bounded. Conjugation preserves the matrix norm.
Thus the absolute sum in §3 dominates the whole differentiated series
by a constant to the power $k$ times that sum.
[OrderedDerivatives](MagneticHistory/OrderedDerivatives.lean) takes
this limit without differentiating a formal infinite product.

For the unmatched degree-$k$ coefficient, the site rotation
$t\phi$ changes $B$ into
$B(x,i)+\phi(x)-\phi(x+e_i)$ and its endpoint matrices tend to one.
Every real color velocity occurs. For the components $x_0,x_1,x_2$
of that velocity [SiteCovariance](MagneticHistory/SiteCovariance.lean)
uses the off-diagonal Cayley curve at $t(x_1+i x_0)/2$ times
$\operatorname{diag}(e^{itx_2},e^{-itx_2})$. Its derivative is
$$
 \begin{pmatrix}i x_2&x_1+i x_0\\-x_1+i x_0&-i x_2\end{pmatrix}.
$$
For complex $B,\phi$ evaluate the same gauge identity on their real
parts plus $r$ times their imaginary parts. For a polynomial of degree
at most two,
$$
 p(i)=2p(0)+\frac{-1+i}{2}p(1)+\frac{-1-i}{2}p(-1).
$$
[GaugeContinuation](MagneticHistory/GaugeContinuation.lean) proves
this on the ordered monomials and sums the absolutely convergent
series. It is the whole coefficient that can be put in axial gauge.

At degree one the outgoing leading term is the unmatched coefficient
plus (1) at degree one. The sum belongs to the limiting
complementary-to-occupied block because each moving residual belongs
to its moving block. Projection therefore reproduces the leading
coefficient. Subtracting the actual lower graph gives
$$
 \lim_{t\to0}t^{-1}\big[Y(G_{s+1,1})-C_s(G_{s,1})\big]=0.
$$
The divided quadratic remainder tends to its quadratic coefficient.
Multiplication by $t$ and the preceding limit give zero for the
linear functional on every real link velocity. It vanishes also
on the actual Lie link coordinates of the curve.
[QuadraticCancellation](MagneticHistory/QuadraticCancellation.lean)
thus permits the same gauge argument at degree two. Applying (1)
again and projecting after matching gives
$$
 \lim_{t\to0}t^{-2}
 \big[Y(G_{s+1,1}+G_{s+1,2})-C_s(G_{s,1}+G_{s,2})\big]=0.       \tag{2}
$$
No interchange of the two orders of subtraction is used.

## 3. The inherited norm

For the distance $d$ on each periodic grid use the smallest maximum
absolute integer coordinate of a displacement. An ordinary slot
has radius $d(u,p)$ from the first endpoint $u$ to its plaquette
site $p$. A period slot has radius the full side. For the second
endpoint $v$, add $d(u,v)$ and the radii of the $k$ ordered slots
to obtain $m$. Take the larger of the two absolute sums at a fixed
endpoint with weight $(1+m)e^{am}$, leaving the original anchor
unchanged when summing backwards. [GraphIteration](MagneticHistory/GraphIteration.lean)
implements both sums over countable rosters. Its initial roster is empty.

For a common translation of the block cells let $r$ be the four
remainders modulo $L$ of a fine site and $u$ the coarse offset from
its parent. For each free end [EndEnvelope](MagneticHistory/EndpointCosts.lean)
uses a nonnegative entrywise bound $f(r,u)$ with
$$
 \sup_r\sum_{\substack{u\\\text{coarse offsets}}}
 f(r,u)e^{6c d(u,0)}\le B L^{-3/2},\qquad c>0.
$$
Here $B$ is the end bound, distinct from the link argument of §2.
For each ordinary slot use
$$
 \sum_{\substack{q\\\text{curl labels}}}
 |\Psi(p,q)|e^{2c d(\mathrm{parent}(p),q)}\le C L^{-2}.
$$
In this expression $q$ in $d$ denotes the output site of the label.
For $0<a\le \min(1,c)$ and $r\ge0$,
$$
 (1+r)e^{ar}\le(1+c^{-1})e^{2cr}.
$$
At fixed fine end there are twelve spin and color choices per offset.
At fixed coarse end there are in addition $L^4$ remainders.
Consequently the two end bounds with the weight at **three** times
the displacement are
$$
 12(1+c^{-1})B L^{-3/2},\qquad
 12(1+c^{-1})B L^{5/2}.
$$
[PeriodicRadius](MagneticHistory/PeriodicRadius.lean) divides an
integer lift before reducing modulo $n$. The distance of the parents
is at most $1+d/L$. Hence at most three unit remainders occur and
the first coarse displacement appears at most three times.
The ordinary inherited operator costs at most
$$
 [12(1+c^{-1})B]^2\,4e^{3a}[(1+c^{-1})C]^k L^{1-2k}.           \tag{3}
$$
The reverse sum uses exactly the opposite order of the free ends.

For a pointwise bound $D$ on $A_{\rm tr}$, a fine period uses
$Ln$ links. Each of the $12n^4$ coarse arguments has a rooted
axial expansion with absolute sum at most $136(1+n)^2$.
The period circulation kills the lifted site gradient. Thus
[PeriodResponse](MagneticHistory/PeriodResponse.lean) constructs
the period row with absolute sum at most
$$
 LnD\,12n^4\,136(1+n)^2\le 1632LD(1+n)^7.
$$
If one input winds, the incoming radius sum is at least $Ln$ and
the output length is at most $3n$. This part costs at most
$$
 [12(1+c^{-1})B]^2 L e^{-a(L-3)n}
 \big[(1632LD+C)(1+n)^7\big]^k.                               \tag{4}
$$
[InheritedCoefficients](MagneticHistory/InheritedCoefficients.lean)
takes the maximum of (3) and (4) **before** summing over input terms.
Each term belongs to one class. Choose $L=3^j>3$ with
$$
 8 e^3[12(1+c^{-1})B]^2[(1+c^{-1})C]^k\le L,
 \qquad k=1,2 .
$$
Then (3) is at most $1/2$. After choosing the generated rates
and the period bound, increase the minimum $n$ until (4) is at
most $1/2$ for both rates. This order is formalized in
[choose_scale](MagneticHistory/GraphIteration.lean).

## 4. Creation and iteration

At distance $r$ from the anchor, the closed axial contour consists of
the approach, the link and the reversed return. Lift its displacement,
remove the full turns and fill the remaining equal-endpoint paths by
adjacent exchanges and opposite-step cancellations.
[exact_axial](MagneticHistory/AxialExpansion.lean) gives at most
$136(1+r)^2$ terms of modulus at most one and radius at most $8(1+r)$.
In particular a turn cannot be replaced by an ordinary plaquette.

Here $c$ is the generated rate before taking the minimum with the free
rate and one. For the ordered link coefficients of degree $k$ require
Stationary (4) with exponent $21c$ and forward absolute bound $M/3$.
Restoring the endpoint transporter uses the three possible input
colors, giving $M$. In an inherited entry the same restoration
is made in the color-diagonal hole end **before** its sum. The free
identity entry selects the original color. Its offset envelope is
unchanged. [ColorRestoration](MagneticHistory/ColorRestoration.lean)
proves the coefficient identity for each marked term, including
the prior identity entries of its transporters.

The axial cost at one link is bounded by
$$
 136(1+r)^2e^{16c(1+r)}
 \le 136(1+c^{-1})^2 e^{16c} e^{20cr}.
$$
The remaining exponential $e^{-cd(u,v)}$ controls the opposite endpoint.
The four coordinate tail sums in
[GeneratedCosts](MagneticHistory/GeneratedCosts.lean) therefore give
the following common bound $B_k$ in either direction,
$$
 B_k=(1+c^{-1})[136(1+c^{-1})^2 e^{16c}]^k M\,
 12\left(\sum_{\substack{z\in\mathbb Z\\\text{coordinate offsets}}}
 e^{-c|z|/4}\right)^4 .
$$
The quadratic input is required only after the incoming and outgoing
degree-one sums are at most $2B_1$. With the norm of §3 this yields
$$
 \begin{aligned}
 G_{N,k}&=0,\\
 \|G_{s,k}\|_a &\le B_k+\tfrac12\|G_{s+1,k}\|_a
                  \le 2B_k,\qquad k=1,2 .
 \end{aligned}
$$
The same generated rate works at all depths for each degree.
The terminal sum uses their minimum.

## 5. The terminal reading

[TaylorHistory.fitted](MagneticHistory/FittedMagneticPatch.lean)
gives (2) on every prefix and the bound $2B_1+2B_2$ on the terminal
sum. [Blocking.raw_at](MagneticHistory/GraphIteration.lean) evaluates
the very same roster on the magnetic links with the physical transport
factors. [fitted_terminal](MagneticHistory/FittedMagneticPatch.lean)
uses its spin average. Under reality of the projected unaveraged
graph, [history_raw_graph](MagneticHistory/StationaryIntake.lean)
identifies the two projected graphs. No extra stationary matrix is
fitted to the magnetic field.

For the original terminal grids of [Limit §1](overlap_magnetic_limit_dec29.md),
the missing projection converges with the bound of
[fitted_terminal](MagneticHistory/FittedMagneticPatch.lean), uniformly
in the history depth. For any lower bound on the test mesh size,
[fitted_patch](MagneticHistory/FittedMagneticPatch.lean) fixes a mesh
side $m>2$ and two separated cells before the scale and history.
The real part of their continuum paired reading is greater than
$m^{-8}$. On the admitted patch the real part of each terminal
paired reading, even after a complex error of modulus at most
$m^{-8}/4$, is greater than $m^{-8}/2$.

This is a test of the auxiliary four-mode sector. The Haar measure
of the shrinking patch gives no cutoff-independent lower bound on
the interacting normalized marked integral. The physical application
still requires the stationary inputs of §1, the scalar and all
remaining source estimates on one trajectory and the transfer from
periodic to physical boundary conditions.
