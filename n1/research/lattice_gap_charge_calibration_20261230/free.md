# Two explicit separated free tests for (21)

## 1. Conventions and supports

Use the [free functional](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L67-L130),
the two currents in [Theorem 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L616-L649),
and the [field order and one-letter fluxes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md#L45-L127).
Write $C$ for [the literal U01 matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L75-L84).
With $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ this is
$\mathrm{diag}(-E,E)$ by [`chargeSpin_literal`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u02_original_denominator_20261228/ActualU2ChargeOrientation.lean#L42-L48).
For the time-first vector $x$ we use the lattice slots $(x_1,x_2,x_3,x_0)$,
as in [`Trajectory.pos`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L54-L58).
For the rest of this note the label 4 means time in the lattice order.

Let $t^\mu$ be the plus-to-minus block of $\gamma_\mu C^{-1}$.
[`FrameChange`](ChargeCalibration/FrameChange.lean) proves $C^{-1}=-C$,
$t^4_{12}=-1$ (zero-based `literalT 0 0 1`), and, in time-first order,
$t^\mu E=$ [`GoT.tm μ`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/GoT/Defs.lean#L41-L54).
The matrix $\gamma_4\gamma_2$ in the [older probe](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/check_overlap_supercharge_action_dec25.py#L18-L26)
is $-C$. That probe uses the corresponding inverse throughout.
We change the reflection, covariance and translation matrices together
when checking both conventions. A separate [erratum](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/54b281ad0786a17e715625423fbc78caedd06356/n1/research/referee_source_errata_20261230/PR2174-old-target-opposite-C-cross-frame-erratum-dec30.md) concerns
a comparison with the target frame. No regulator comparison is used here.

Choose nonnegative, nonzero smooth bumps $g,g'$ of radius $\rho=1/32$
around $e_4/4,-e_4/4$ respectively. Put $p$ equal to the pushforward
of $g(u)g'(v)\,du\,dv$ under $x=u-v$. Its mass $M_g>0$ is the product
of their integrals. On its support $x_4\ge d_*=1/2-2\rho>0$ and
$|x|\le R_*=1/2+2\rho$. For the nested fluxes take cutoffs $f_2,f,f_1$
about the first center, one inside and zero outside, with transition
annuli $(2,3)\rho,(4,5)\rho,(6,7)\rho$ respectively. All differentiated
profiles are separated from the bumps and from one another. They fit in
the unit ball. Any fixed positive rescaling needed to price a template
in a unit test norm is undone in its coefficient. A cutoff used in a
Ward identity is kept equal to one near the specified support.

[`Separation`](ChargeCalibration/Smear.lean) allows any nonzero finite
positive measure with the stated bounds for some $d_*,R_*>0$. The bump
construction and integration by parts below are written arguments. There
is a gap to the singular diagonal throughout.

## 2. Differentiated bilinear

In the order [`B₁ = X₁·X₂`, `B₂ = X₃·X₄`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_supercharge_action_dec25.md#L410-L415)
the cross block for one color is $K=-\kappa\sum x_\mu t^\mu/|x|^4$.
The same-chirality contractions vanish. Wick expansion in the order
$1,2,3,4$ gives $-K_{11}K_{22}+K_{12}K_{21}$ for each of the three
matching colors. Since $\det(\sum x_\mu t^\mu)=|x|^2$ we obtain
$$
 \langle B_1(u)B_2(v)\rangle_0=-3\kappa^2 |x|^{-6}.
$$
This determines the nonzero multiple used in the
[action argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_supercharge_action_dec25.md#L462-L475).
The derivative in the first variable of the radial part along $\mu$ is
$-6x_\mu/|x|^8$. The real part after contraction with $t^\mu_{12}$
and summation is $6x_4/|x|^8$. Thus the reading
$$
 Z_0=-\sum_\mu t^\mu_{12}\langle B_1(\partial_\mu g)B_2(g')\rangle_0
 \quad\text{satisfies}\quad |Z_0|\ge 18\kappa^2 M_g d_*/R_*^8 .
$$
[`WickPair`](ChargeCalibration/WickPair.lean) proves the Wick polynomial
calculation and determinant. [`FreeKernel`](ChargeCalibration/FreeKernel.lean)
computes the actual directional derivative. [`testZ_floor`](ChargeCalibration/SmearedPair.lean)
proves the integral inequality including the coefficient.

## 3. Divergence of the second current

Use $T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X$ and
$W=\bar T_{4,\dot 2}(g')$. The first row uses the output component 1.
The free divergence of $S_\mu=\gamma(F)\cdot\gamma_\mu X$ vanishes
off the diagonal by the Bianchi, Maxwell and Dirac equations
([short distance, (22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L629-L649)).
Here is a direct computation for $T$ with this $W$.

Write $r=|x|$, $n=x/r$ and $P=I-2nn^t$, $Q=I-4nn^t$. Differentiating
the photon covariance gives $-\partial_a\partial_b r^{-2}=2Q_{ab}/r^4$.
Antisymmetrizing in both pairs gives
$$
 \langle F_{\mu j}(u) F_{l k}(v)\rangle_0
   =4\kappa' r^{-4}(P_{\mu l} P_{jk}-P_{\mu k} P_{jl}).
$$
Indeed the fourth-degree terms in $n$ cancel. The sum of its $\mu$
derivatives is zero by harmonicity of $r^{-2}$ and commutation of partials.
The derivative of the fermion kernel is
$-\kappa r^{-4}G_\mu C^{-1}$ with $G_\mu=\gamma_\mu-4n_\mu X_n$,
$X_n=\sum n_j\gamma_j$. The divergence against the other current is
therefore $12\kappa\kappa' r^{-8}$ times
$$
 \sum_{\mu,j,k}(P_{\mu l}P_{jk}-P_{\mu k}P_{jl})
                   \gamma_j G_\mu C\gamma_k^t .
$$
There is one spin contraction, and the color contraction gives 3. We
have used $-C^{-1}=C$. The left/right Weyl projections can be taken at
the output since the gamma matrices reverse chirality.

Group the finite sums by each product of two $P$ entries. This gives
exactly [`wickCurrent`](ChargeCalibration/WickCurrent.lean) with
$A_j=(P\gamma)_j=\gamma_j-2n_j X_n$ and
$Y_j=(PG)_j=\gamma_j+2n_j X_n$. Moving $C$ past the transpose leaves
$$
 \left[\sum_j \gamma_j Y_l A_j - A_l\sum_j Y_j\gamma_j\right]C^{-1}.
$$
Clifford gives $X_n^2=1$, $X_n\gamma_l+\gamma_l X_n=2n_l$
and $\sum_j\gamma_j Y_l\gamma_j=-2Y_l$.
Thus $X_nY_lX_n=4n_l X_n-\gamma_l$. The first sum is
$-2Y_l-2X_nY_lX_n=-12n_l X_n$. In the second term
$\sum_jY_j\gamma_j=6$. The bracket is exactly $-6\gamma_l$.
This proves the separated divergence formula
$$
 \sum_\mu\partial_{u_\mu}\langle T_\mu(u)\bar T_l(v)^t\rangle_0
       =-72\kappa\kappa' r^{-8} t^l .
$$
With $l=4$ and the indicated spin entry the derivative is positive.
Moving the derivative to the test contributes a minus sign. In particular
$$
 T_0=\sum_\mu\langle T_{\mu,1}(\partial_\mu g)\,\bar T_{4,\dot2}(g')\rangle_0,
 \qquad -\Re T_0\ge72\kappa\kappa' M_g/R_*^8 .
$$
The finite reduction from the grouped Wick sum, Clifford steps and
[smearing bound](ChargeCalibration/SmearedCurrent.lean) are in Lean.
The continuum propagators, differentiation giving $P,Q$ and the
free-field interpretation of this sum are as above.

## 4. Matching the nested test

With $B=B_1$, spectator $B_2(g')$ and these annuli the free counterpart
of [Physical charges (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md#L145-L162)
has value $c_0 Z_0$. Here we use [the free derivation and its
anticommutator (3)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md#L64-L127)
and [the two orders on the scalars (26)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_supercharge_action_dec25.md#L517-L548).
In field order the outer difference implements the sum of the two
graded orders. Moving the inner odd current through the other odd
current accounts for the reversed sign of the inner surface.
The letter actions give $c_1=2\pi^2\kappa$, $c_2=-4\pi^2\kappa'$,
hence $c_0=-2c_1c_2=16\pi^4\kappa\kappa'$.
The [original physical values](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md#L47-L58)
are $\kappa=\kappa'=1/\pi^2$. [`reference`](ChargeCalibration/FreeInput.lean)
constructs the two nonzero entries and computes $c_0=16$.
The mixed free entries $ST,TS,TT$ are finite because each product is
separated on compact supports. We need no particular value or sign for them.
The free derivation lemma itself and the identification of these seven
tests in the interacting theory are outside the Lean calculation.
