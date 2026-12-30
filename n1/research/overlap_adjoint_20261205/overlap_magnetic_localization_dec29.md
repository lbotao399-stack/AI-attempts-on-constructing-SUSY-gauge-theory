# Localization of the magnetic insertion on the original history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17 and Xu U03–U04, U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input 8a6e0936](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8a6e0936422afb677b513e803338af8a642f0d0b).
[Lean sources and replay](MagneticLocalization/README.md).

Keep the two cells $f,g$ of mesh side $m>2$ in
[Comparison (8)](overlap_magnetic_comparison_dec29.md), terminal side $n$,
and the periodic auxiliary torus P with magnetic seam in plane 12.
The ratio $L$ is the common power of three and $N$ the depth.
The uncorrected row is $B$, the replacement $T$.
Under the two-label bounds in §4 we obtain the integrated error
with the factor $L^{-15u/16}$ for a change at level $u$ counted
from the terminal side. The unmarked interaction is a separate input.

## 1. Placement and support

Index the actual matrices in order of integration, with sides
$n_0=nL^N$, $n_N=n$, $n_i=L n_{i+1}$. At each placement the
first three offsets are fixed, the fourth runs over a full box,
and the path uses the selected axis order of
[Fermion §2](overlap_magnetic_fermion_dec29.md).
For a coarse site $x$ and fine endpoint $y$, the sum of the four
centered offsets is an integral vector of maximum norm at most
$2(L-1)$. In each coordinate reduction modulo $n_i$ therefore gives
an integer translate of $y/n_i$ within
$2(n_{i+1}^{-1}-n_i^{-1})$ of $x/n_{i+1}$.
The translates add under products, including at the seam.
[LocalMesh](MagneticLocalization/LocalMesh.lean) and
[LocalFour](MagneticLocalization/LocalFour.lean) prove this with
the actual path displacements.

For the corrected samples use [Rotation (4)](overlap_window_rotation_dec29.md).
Group the sites at side $n_{i+1}$ by a second placement of odd
width $R$ dividing $n_{i+1}$. With one transport per child,
the normalized gather on width $R$ has coefficient $R^{-2}$
times the adjoint color matrix and spin identity. Its product
with its adjoint is one by the partition and unitarity.
Let $J$ be the adjoint of the product of the two gathers,
in order $R,L$. For a stencil column $X$ on the same blocks
and within each chirality, [LocalTurn](MagneticLocalization/LocalTurn.lean)
and [LocalStencil](MagneticLocalization/LocalStencil.lean) give
$$
\begin{aligned}
 J^\dagger J&=1,&
 \Delta&=X-J(J^\dagger X),& J^\dagger\Delta&=0,\\
 W&=\Delta J^\dagger-J\Delta^\dagger,&
 W^\dagger&=-W,& WJ&=\Delta,\\
 U&=(1-W/2)^{-1}(1+W/2),&
 (1-W/2)(UJ-J)&=\Delta .
\end{aligned}                                                       \tag{1}
$$
Indeed both products $(1\pm W/2)(1\pm W/2)^\dagger$ are
$1+WW^\dagger/4>0$. This proves invertibility and $UU^\dagger=1$.
The inverse preserves the blocks by commuting with their projections.
The row uses $U^\dagger$ on its right. Setting $X=0$ on a failed
block leaves that block unchanged. Every constant $X=JY$ gives the
same identity there. The stencil and transports can vary with the draw.

The common parent places each fine endpoint within
$2(R/n_{i+1}-1/n_i)$ of its parent. Thus the additional reach on a
rotated sample is at most $4R/n_{i+1}$. Suppose each additional
reach is at most $A(N-i)/n_{i+1}$, $A\ge0$. Since
$2L(N-i)\ge3(N-i+1)$ for $i<N$,
$$
 \frac{A(N-i)}{n_{i+1}}
 \le \frac{3A(N-i)}{n_{i+1}}-\frac{3A(N-i+1)}{n_i}.
$$
Summing this and the original reach gives
$$
  2(n^{-1}-n_0^{-1})+3A/n-3A(N+1)/n_0\le(2+3A)/n .                \tag{2}
$$
A sitewise chiral match adds zero. Averages retain the same support.
For $\delta=m^{-8}/8$, uniform continuity on the closed unit
neighborhood of the unit cube, periodicity and finiteness of the
set of cells give a positive radius such that every terminal sample
at least $\delta$ has all microscopic samples within that radius
at least $\delta/2$. This is the condition `interiorSafe` at (2).
It holds eventually for any reach bounded by a fixed multiple of
$(1+\mathrm{blockRadius}(x))/n$ at $n\ge\mathrm{targetSide}(x)$
by `mesh_buffer_late`. At a fixed terminal side it is checked
before taking the cutoff limit.

## 2. Cost at the bare mass unit

Use $z_i$ for the fitted wave in [Fermion (1)](overlap_magnetic_fermion_dec29.md).
Each placement has squared row norm $e^{z_i}/L$.
A right unitary preserves this, and a left matrix $D$ with
$DD^\dagger=d\,1$ gives $d e^{z_i}/L$. For an additional sitewise
match use its squared operator norm as a further factor.
The same upper bounds hold after averaging by convexity.
For a resulting squared bound $s_i$ and terminal unit
column in spin component $0$ on a site-color line $j$, [LocalProduct](MagneticLocalization/LocalProduct.lean)
and [LocalBound](MagneticLocalization/LocalBound.lean) give
$$
 \|T_j\|^2\le\prod_{\substack{0\le i<N\\\mathrm{steps}}}s_i .
$$
Pair numbers levels from the terminal side. In the next two formulas
use the eigenvalues in integration order, reversing the finite list
when necessary. The product is unchanged. Suppose the positive scalar-line
eigenvalues $\lambda_i$ of [Pair (2)](../mass_gap_20261227/gap_twisted_pair_dec27.md)
and real wave readings $w_i$ and errors $q_i$ satisfy
$$
 s_i L\lambda_i\le e^{w_{i+1}-w_i+q_i},\qquad
 w_N-w_0+\sum_{\substack{0\le i<N\\\mathrm{steps}}}q_i\le B_0 .
$$
With $a_0,h$ the fixed terminal spacing and source factor,
the original coefficient $c$ then gives
$$
 \|T_j\|^2\le \frac{e^{B_0}}{L^N\prod_{\substack{0\le i<N\\\mathrm{steps}}}\lambda_i}
 =\frac{e^{B_0}}{a_0^4h^{-2}}\,c .                                  \tag{3}
$$
The budget $B_0$ may depend on $u$. It must be uniform on the chosen
cutoffs and A periods at that $u$. No sign is dropped from the wave
or the scalar-line calibration.

## 3. One probability measure and four signed readings

For a history ending at the field $V$, denote its earlier draws
by $z$. Start with the one-point measure and weight one. At a
step from $U$ to $V$ with tag $t$, enlarge the reference measure
by the Haar probability of $U$ and counting measure on the finite
tags. The enlarged density at $(V,U,t,z)$ is the old density at
$(U,z)$ times the nonnegative mass $w_t(U,V)$ of
[Fermion (2)](overlap_magnetic_fermion_dec29.md).
[LocalTrace](MagneticLocalization/LocalTrace.lean) proves by Tonelli
and the finite tag sum that integration gives `Paths.take` for
every measurable nonnegative test. At the end include Haar
probability on $V$. By [LocalProbability](MagneticLocalization/LocalProbability.lean)
the resulting $\mu$ satisfies, for the microscopic field $U_0$,
$$
 \mu(1)=1,\qquad (U_0)_*\mu=\mathrm{Haar}.
$$
For the second identity apply `Schedule.original_links` to the
indicator of each Borel event. Both ordered products are measurable
on this same space when their tagged factors are entrywise measurable.
The original factors satisfy this by the draw definition and continuity.
The spin-blind original pullback is exactly the adjoint product by
`Schedule.initial_rows`.

Write $G=e^{-u_0^P}\mathrm{twistedGauge}(\beta,U_0)$ for the
compensated gauge density, $\Psi$ for the microscopic occupied ket,
$\Omega_+$ for the filled plus ket, $J$ now for the charge partner,
and $a^\dagger$ for exterior insertion. For line families $X,Y$
chosen independently from $B,T$, set
$$
 I(X,Y)=40\int G
 \sum_{\substack{i,j\\\mathrm{terminal\ lines}}}
 \operatorname{Re}\langle\Omega_+,
   a^\dagger(X_i)a^\dagger(JY_i)a^\dagger(B_j)a^\dagger(JB_j)
    \Psi\rangle\,d\mu .
$$
This uses one unchanged probe. At each cutoff, the absolute value
of a matrix element is at most
$\|X_i\|\|Y_i\|\|B_j\|^2$ by the exterior operator bound and
the two unit kets. The microscopic gauge factor is bounded by
$e^{-u_0^P}e^{6\beta n_0^4}$. Together with the product estimates
these bounds prove Bochner integrability. They are used only at
finite cutoff. By [LocalEntry](MagneticLocalization/LocalEntry.lean)
and [LocalDifference](MagneticLocalization/LocalDifference.lean),
$$
\begin{aligned}
  I(B,B)-I(T,B)-[I(B,T)-I(T,T)]
   &=40\int G\sum_{\substack{i,j\\\mathrm{terminal\ lines}}}
      P(B_i-T_i,B_j)\,d\mu \ \ge0 .                                \tag{4}
\end{aligned}
$$
Here $P$ is the original paired reading in Comparison §1.
The subtraction is over real scalars. The equality also holds
after applying `ENNReal.ofReal` to the whole difference, with
the right hand side given by the original nested integral of
`observedLoss`. Applying it term by term would discard signs.

## 4. Two measured labels

First isolate the principal two-root count from
[Joined (4)](overlap_window_joined_dec28.md). For fixed placements
$q,r$, let $E_q(i,x)$ be the child $x$ of site $i$ in placement
$q$, including the integral translate modulo the side. For a
cost array $c(x,y)$ with row sums at most $C$, the original
squared sampling weight before the wave is $L^{-5}$. Hence
$$
\begin{aligned}
 \sum_{\substack{j\\\mathrm{coarse\ sites}}}
 L^{-5}\sum_{\substack{x,y\\\mathrm{child\ offsets}}}
 c(E_q(i,x),E_r(j,y))
 &=
 L^{-5}\sum_{\substack{x\\\mathrm{child\ offsets}}}
 \sum_{\substack{z\\\mathrm{fine\ sites}}}c(E_q(i,x),z)
 \ \le L^{-1} C .
\end{aligned}                                                       \tag{5}
$$
The equality uses the bijection $(j,y)\mapsto E_r(j,y)$.
Averaging in both placements preserves the bound, including equal
sites. [LocalRate](MagneticLocalization/LocalRate.lean) proves
(5) and the conversion with the slack $L^{1/32}$.

Now count levels $k=0,\ldots,N$ from the terminal side as in
[Carry §5](overlap_window_carry_dec29.md). Write
$r=L^{-1/32}\in(0,1)$ for the decay rate and
$Z=e^{-u_0^P}\mathcal Z_P$ for the compensated vacuum integral.
Use indices $i,j\in\{0,1\}$ for the original and changed
assignments respectively in either slot. For four entries $F$
write $\Delta F=F_{00}-F_{10}-(F_{01}-F_{11})$.
The following are the **hypotheses** of
[`jointFlow`](MagneticLocalization/LocalJoint.lean) for (4).

* In seminormed additive groups let $x_k^i,y_k^j$ be the two
  single coefficients and $D_k^{ij}$ their joined coefficient.
  For a change level $u\le N$, take $D_N^{ij}=0$. At $0\le k<N$
  use the exact recursion
  $$
   D_k^{ij}=\mathcal L_k^{ij}D_{k+1}^{ij}
             +\mathcal B_k^{ij}(x_{k+1}^i,y_{k+1}^j).
  $$
  The maps are additive and biadditive, respectively, and independent
  of $i,j$ for $k<u$. On each of the four choices assume
  $$
   \|\mathcal L_k^{ij}D\|\le r^{31}\|D\|,\qquad
   r^k\|\mathcal B_k^{ij}(x,y)\|\le C\|x\|\|y\| .
  $$
* For $u\le k\le N$ the single norms are at most $C$.
  For $0\le k\le u$ both single differences have norm at most
  $C(r^{24})^{u-k}$.
* The actual four integrals in §3 are
  $I_{ij}=\mathcal L D_0^{ij}+\mathcal B(x_0^i,y_0^j)$ with
  common additive and biadditive evaluations bounded by
  $ZC\|D\|$ and $ZC\|x\|\|y\|$, respectively.
  The constant $C\ge0$ is uniform in $N,u$ and the selected A periods.

The first linear estimate needs the bounds on the full interaction
and on the correction terms in addition to (5).
The hypotheses allow joined contributions at every level.
In particular $D_u$ need not factor.

For $k\ge u$, the quantity $r^k\|D_k^{ij}\|$ is bounded above by
$r^{30}$ times the next quantity plus $C^3$. Thus at $u$
$$
 r^u\|\Delta D_u\|\le 4C^3/(1-r^{30}).
$$
For $k<u$ subtract before estimating. Biadditivity gives
$$
 \Delta D_k=\mathcal L_k\Delta D_{k+1}
   +\mathcal B_k(x_{k+1}^0-x_{k+1}^1,y_{k+1}^0-y_{k+1}^1).
$$
With $d=u-k$ it follows that
$$
\begin{aligned}
 r^k\|\Delta D_k\|
 &\le r^{30}\,r^{k+1}\|\Delta D_{k+1}\|+C^3(r^{48})^{d-1}\\
 &\le (r^{30})^d\left(
       \frac{4C^3}{1-r^{30}}+
       \frac{C^3}{r^{30}}
       \sum_{\substack{0\le s<d\\\mathrm{step\ distances}}}
            (r^{18})^s\right).
\end{aligned}
$$
The same subtraction at the final reading gives
$$
 0\le\Delta I\le Z C\left(
   \frac{4C^3}{1-r^{30}}+
   \frac{C^3}{r^{30}(1-r^{18})}+C^2\right)
       (r^{30})^u,\qquad ((r^{30})^u)^{16}=L^{-15u}.              \tag{6}
$$
Both single differences are used in the forcing term. This keeps
the geometric sum bounded even at the indicated endpoint exponent.

## 5. Order of limits

[`localStages.select`](MagneticLocalization/LocalSwitch.lean)
requires arbitrarily large $u$ with a common $C$ in §4.
For each such $u$ take $A,B_0$ in (2)–(3) and the support buffer
independently of cutoff and A period. On a recurrent set in the
cutoff-first filter take a Taylor history of the prescribed ratio
and depth with the unmarked estimate of Comparison §3 on almost
every point of the magnetic patch and a common final noise cap.
Use §4 on this same history. For any $\epsilon>0$ choose $u$
first so that the coefficient of $Z$ in (6) is at most
$\epsilon$. Then (2)–(4) and (6) give Comparison (8) with
$$
   K=e^{B_0}/(a_0^4h^{-2}),\qquad t=\delta/2 .
$$
Consequently `canSwitch` holds, the exact row premise of
[`gap_of_switched_rows`](MagneticComparison/CompareSector.lean).

This proves the implication with the stated inputs. Constructing
the fitted histories with the calibrated rotations, the interacting
single and joined coefficients and bounds for **P**, and the unmarked
estimate remains open here. [Tight (2)](overlap_window_tight_dec29.md)
concerns the increasing antiperiodic schedule on A. Its transfer
to the fixed magnetic schedule is not assumed. The common physical
A/P tests, reconstructed sector, fields, charges, currents, stress
and expansion estimates of the [U1 criterion](../mass_gap_formal_20261227/COMPLETION.md)
also remain required.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
