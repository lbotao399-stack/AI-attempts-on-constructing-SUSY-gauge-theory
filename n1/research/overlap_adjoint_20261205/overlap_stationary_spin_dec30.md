# Spin change along a stationary occupied history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04 and U16.
[Input 62496c520](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/62496c52042af2db01df9e668d476e93558a40d8).
[Lean verification](StationarySpin/README.md).

Use the ordered degree-one and degree-two rows of
[Stationary §§1,3](overlap_occupied_stationary_dec24.md).
In [Spin change §§2–5](overlap_signed_change_dec30.md) we now
evaluate the incoming graph at each fine field. The coefficients
are common to the two spin choices. The first incoming graph is
zero. Later incoming graphs are obtained from the same recursion.

## 1. The cost of one curvature

For a fundamental loop $U\in SU(2)$ the three real components of
[$k(U)$](NativeGrid/LieSlot.lean) are
$(\operatorname{Im}U_{01},\operatorname{Re}U_{01},\operatorname{Im}U_{00})$.
By unitarity and the adjoint trace identity,
$$
 \sum_{\substack{i=0,1,2\\\mathrm{color\ basis}}} k(U)_i^2
 =1-(\operatorname{Re}U_{00})^2
 =\tfrac14(3-\operatorname{Re}\operatorname{Tr}\operatorname{Ad}U).
$$
Take any transport $g\in SU(2)$. On each color basis vector at
spin zero, unitarity of the color lift gives the second line below.
Under the elementary loop bound of Spin change,
$$
 \begin{aligned}
 8\sum_{\substack{i=0,1,2\\\mathrm{color\ basis}}}k(gUg^{-1})_i^2
 &=2(3-\operatorname{Re}\operatorname{Tr}\operatorname{Ad}U)\\
 &=\sum_{\substack{i=0,1,2\\\mathrm{color\ basis}}}
    \|(1-\mathrm{colorLift}(\operatorname{Ad}U))e_{(i,0)}\|^2
 \le 3\varepsilon^2 .
 \end{aligned}                                                     \tag{1}
$$
Thus each elementary slot has modulus at most $\varepsilon$ for
either central lift. For a period loop the first identity gives
the bound one. See [Curvature](StationarySpin/StationarySpinCurvature.lean).

Use the [periodic value](MagneticHistory/OrderedDerivatives.lean)
of an ordered term. Its coefficient multiplies the ordered list of
adjoint transport entries and the product of marked
[loop components](MagneticHistory/LinkDifferential.lean). Each
transport entry has modulus at most one. For endpoints $x,y$ the
[chain radius](MagneticHistory/PeriodicRadius.lean) is their periodic
maximum distance plus the sum of the mark radii from $x$, with
radius $n$ for each winding mark on period $n$. Use the
[row bound](MagneticHistory/CurvatureRows.lean) at exponent $\alpha>0$.
Each term contributes
$$
 |\mathrm{coeff}|\,(1+\mathrm{chainRadius})e^{\alpha\,\mathrm{chainRadius}}
$$
in both directed sums. Let $\mathrm{ceiling}$ bound the sum of
the two degrees' bounds. Assume $e^{-\alpha n/2}\le\varepsilon$.
Since the degree is positive, inspect the first mark. For an
elementary mark use (1). For a winding mark use
$1\le\varepsilon e^{\alpha n/2}\le\varepsilon e^{\alpha\,\mathrm{chainRadius}/2}$.
Consequently
$$
 e^{\alpha\,\mathrm{chainRadius}/2}|\mathrm{value}|
 \le\varepsilon\,|\mathrm{coeff}|\,(1+\mathrm{chainRadius})
                  e^{\alpha\,\mathrm{chainRadius}}.                   \tag{2}
$$

## 2. The incoming graph

At every label separately take any integer displacement $r$ from
$x$ to $y$ with $|r|_1\le4\,\mathrm{boxDist}(x,y)$. This includes
all shortest choices. Multiply the periodic value by the spin
phase $\mathrm{phase}(\chi,x,r)$ of
[Spin change §1](overlap_signed_change_dec30.md). With periodic
signs the sum is exactly the two periodic rows. The gauge links
remain periodic in both evaluations.

Take the fine distance $d$, rate $a=b/L^3\le\alpha/8$, and
$f(x)=a\max(0,n/2-d(c,x))$ at center $c$. After the rooted frame
change of Spin change §1, either the phases cancel in the difference
or
$$
 f(x)+f(y)\le a|r|_1\le \tfrac{\alpha}{2}\,\mathrm{chainRadius}.
$$
Also $ad(x,y)\le a|r|_1$. Sum (2) in both directions. The ordinary
bound with weight $e^{ad(x,y)}$ is $\mathrm{ceiling}\,\varepsilon$,
and the difference bound with weight $e^{f(x)+f(y)}$ is
$2\,\mathrm{ceiling}\,\varepsilon$. See
[Endpoints](StationarySpin/StationarySpinEndpoints.lean).

For spin signs in $\{1,-1\}$ the rooted frame is real. In
[spinAverage](NativeGrid/StationaryCharge.lean) the conjugated
term permutes spin labels at fixed sites and has unit sign factors.
Both bounds survive the [average](StationarySpin/StationarySpinAverage.lean).
Use this average on the degree-one plus degree-two sum $G_s$
before projection with the occupied $P=P_M$ of width $M$.
The [averaged graph](StationarySpin/StationarySpinRows.lean)
$$
 C_s=(1-P)\,\mathrm{spinAverage}(G_s)\,P,\qquad
 PC_s=0,\qquad C_sP=C_s
$$
is quaternionically real and equals $(1-P)G_sP$ whenever the latter
is already quaternionically real. With $a\le\mathrm{nativeRate}$,
[Projection](StationarySpin/StationarySpinProjection.lean) gives
ordinary bound $\mathrm{projectionSize}^2\,\mathrm{ceiling}\,\varepsilon$.
Subtract the products by changing the three factors one at a time.
The two outside terms each cost
$\mathrm{projectionSize}\,\mathrm{projectionChange}\,\mathrm{ceiling}\,\varepsilon$.
The middle term costs twice the ordinary bound. Thus the constant
$G$ required in Spin change §2 is
$$
 G=2\,\mathrm{projectionSize}
        (\mathrm{projectionSize}+\mathrm{projectionChange})
        \,\mathrm{ceiling}\,\varepsilon .                            \tag{3}
$$

## 3. The same recursion at every step

For the [primary history](MagneticHistory/RegisteredHistory.lean)
assume the primitive input estimates at each step on its actual
incoming rows. These include the particle and hole bounds, curl
and link response bounds, and the linear and quadratic jet bounds.
Use a fixed scale $\sigma$ of [Graph iteration](MagneticHistory/GraphIteration.lean)
with odd block side $L=\sigma.L>3$. At each transfer the directed
cost for degree one is at most $\sigma.g.\mathrm{price}(1)$ plus
half its incoming cost. The degree-two estimate on the resulting
linear rows is $\sigma.h.\mathrm{price}(2)$ plus half its own
incoming cost. From the zero initial rows, take
$$
 \begin{aligned}
 \alpha&=\min(\sigma.g.\mathrm{rate}(\sigma.f),\sigma.h.\mathrm{rate}(\sigma.f)),\\
 \mathrm{ceiling}&=2\sigma.g.\mathrm{price}(1)+2\sigma.h.\mathrm{price}(2).
 \end{aligned}
$$
Lowering either exponent to the common minimum can only lower its
sum. For depth $N$ and final period $m$ the step at coarse period
$mL^j$, $0\le j<N$, has already undergone $N-j-1$ transfers on
its fine side. The [order proof](StationarySpin/StationarySpinOrder.lean)
uses precisely the coefficient lists at that index. Its entering
side and the two widths are
$$
 n=mL^{j+1},\qquad M=L^{N-j-1},\qquad LM=L^{N-j}.
$$
Indeed the half-width $k$ starts at zero and becomes
$(L-1)/2+Lk$, so $2k+1$ is multiplied by $L$. Shortest endpoint
lifts furnish a schedule for every such history.

Put $\delta=(1+\mathrm{projectionSize}^2\,\mathrm{ceiling})\varepsilon$.
Use the cell threshold at $\min(\mathrm{nativeRate},\alpha)$ and
divide its smallness threshold by $1+\mathrm{projectionSize}^2\,\mathrm{ceiling}$.
This gives $b,\tau>0$ for
$$
 0<\varepsilon,\qquad \varepsilon L^{56}\le\tau,\qquad
 e^{-\alpha m/2}\le\varepsilon .
$$
The last condition holds for every sufficiently large $m$ at fixed
$\varepsilon$. Impose the two loop bounds and the coarse to straight
bound at $\varepsilon$ on each adjacent field pair. Use any common
waves $|z_j-1|\le\delta$. The graph bound in §2 is at most $\delta$.
The smaller strip gives $a\le\alpha/8$ and still supplies the native
cell estimates. For a step of coarse period $m$, the two occupied
roots $\lambda,\lambda'$ are strictly positive and
$$
 |\log\lambda-\log\lambda'|
 \le 3(L^4+1)m^4\,\mathrm{logChange}(L,b,\mathrm{inverseConstant},G)
                 e^{-amL} .                                       \tag{4}
$$
Here (3) enters [Spin change §3](overlap_signed_change_dec30.md).
[Step](StationarySpin/StationarySpinStep.lean) also proves (4) for
any single pair of bounded rows and matching odd widths.

## 4. The two normalized integrals

For the common simultaneous regular fields use the product of the
link Haar measures restricted to that set. Let $g$ be any continuous
nonnegative function of the full history positive at the identity.
At the finest field $U_N$ use the original gauge density
$$
 \mathrm{gaugeDensity}_\beta(U_N)
 =\prod_{\substack{x,\ \mu<\nu\\\mathrm{fine\ plaquettes}}}
    e^{(\beta/2)\operatorname{Re}\operatorname{Tr}U_{x,\mu\nu}}\,
    \mathrm{collar}(U_{x,\mu\nu}).
$$
Here $U_{x,\mu\nu}$ is the oriented fundamental plaquette.
The collar is the Haar integral of the two cutoff bumps in the
[finite overlap law](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L55-L70).
This common factor times $g$ is positive on a neighborhood of
the identity inside the regular set, which has positive product
Haar mass. Its integral is finite by compactness. The ordered rows
are [continuous](StationarySpin/StationarySpinContinuity.lean)
by the summable coefficient bound and the unit bounds on all
transport and loop slots. The same holds for the projected graphs
and then the positive occupied roots.

Multiply the common factor times $g$ by the product of the roots
for each spin choice to get $X,Y$. Write $P,Q$ here for their
respective integrals. Both are strictly positive. Sum (4) over
coarse periods $mL^j$ for all $j\ge0$, calling the sum $d_m$ as in
[Spin change (3)](overlap_signed_change_dec30.md). Applying its
§5 to the [finite products](StationarySpin/StationarySpinIntegration.lean)
gives, uniformly in $N$,
$$
 \int\left|\frac X P-\frac Y Q\right|
 \le 2\frac{e^{d_m}-1}{e^{d_m}+1}
 \ \longrightarrow\ 0\qquad(m\longrightarrow\infty).                \tag{5}
$$
[History](StationarySpin/StationarySpinHistory.lean) also proves
(5) for any measure on these fields and common nonnegative integrable
factor with positive integral. No uniform lower bound on $P,Q$ is
needed.

The primitive estimates are hypotheses. This comparison of values
does not prove the stationary Taylor identities, their physical
matching or a derivative bound. The remaining spin-dependent
factors, marked insertions and rough histories are still required
for the physical ratio. No magnetic sector substitution or physical
gap follows.
