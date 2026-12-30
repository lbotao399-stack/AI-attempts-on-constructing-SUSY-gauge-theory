# Finite stationary rows and a signed error estimate for the magnetic quotient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C16–C17, U03, U14 and U15.
Li Botao, operator. OpenAI Codex GPT-6 /root, derivation and formalization,
29 December 2026 UTC. Input `79c4060ca55a74f74ebcfd7c6167781ded0637db`.
[Lean replay](MagneticRegistration/README.md).

## 1. Finite support after restoring color

Fix the stationary field, free ends, curl and response bounds,
covariance and Taylor coefficients of [History §1](overlap_magnetic_history_dec29.md).
Use its side $n$ after $N$ steps, rate $a>0$ and ceiling $2B_1+2B_2$.
The input is the same rectangular stationary expansion of
[Stationary §3](overlap_occupied_stationary_dec24.md) with the
November [Lemma 119.1 and Theorem 8.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

For each ordered pair of spin, site and color endpoints $i,j$,
replace the scalar coefficient of a rooted term by one.
This leaves its transporter, radius and ordered loop slots intact.
[RestoredTransfer](MagneticRegistration/RestoredTransfer.lean)
gives the following count at every step.

* At depth zero both lists are empty.
* A generated slot has a site, direction and color in the
  [axial list](MagneticHistory/GeneratedCosts.lean) and one of
  $136(1+n)^2$ positions per link.
* An inherited slot is based at the site of $i$ by the prescribed
  axial route to the output site. The remaining labels are the
  site, one of three colors and either an ordered pair of distinct
  axes or a signed step. Indeed [slotKey_exact](MagneticRegistration/RestoredSlots.lean)
  reconstructs the original rebased slot, including its orientation.

The last color attachment has three choices. The radius is fixed by
the ordered row at these endpoints. Hence [HistoryCard](MagneticRegistration/HistoryCard.lean)
gives
$$
\begin{aligned}
 \mathrm{slotCount}(n)&=12n^4\,136(1+n)^2+3n^4(4\cdot3+8),\\
 \#\mathrm{paths}(i,j)&\le
 3\big(\mathrm{slotCount}(n)+\mathrm{slotCount}(n)^2\big).
\end{aligned}
$$
The bound is independent of $N$. No restriction on the number of
histories giving the same path is needed.

For one resulting pattern $p$ of radius $r$ let $z_l$ be the
original coefficient of the term labelled by $l$. Since
$(1+r)e^{ar}\ge1$, the endpoint estimates imply absolute convergence.
[CollectPath](MagneticRegistration/CollectPath.lean) gives
$$
\begin{aligned}
 \left|\sum_{\substack{l:\,\mathrm{pattern}(l)=p\\\mathrm{terms}}}z_l\right|
 (1+r)e^{ar}
 &\le \sum_{\substack{l:\,\mathrm{pattern}(l)=p\\\mathrm{terms}}}
 |z_l|(1+r)e^{ar},\\
 \mathrm{eval}(\mathrm{collectPath}(p),A)
 &=\sum_{\substack{l:\,\mathrm{pattern}(l)=p\\\mathrm{terms}}}
       \mathrm{eval}(l,A).
\end{aligned}
$$
Here the second line denotes the scalar reading. It holds for every
link array $A$. Summing first over $p$ and then over either free endpoint
proves both bounds of [ConnectedRows](NativeGrid/ConnectedRows.lean).
[ConnectedHistory](MagneticRegistration/ConnectedHistory.lean) gives
equality of the raw matrices, hence of their spin averages. Both
periodic Taylor matches persist. The finite rows are the same for
the vacuum patch of radius $n^{-2}$ and the magnetic patch of radius
$n^{-4}$.

## 2. Joint limit of the finite projection and the magnetic pole

Let $F$ be the occupied projection of the marked band at any sampling
width. [HistoryBands](MagneticRegistration/HistoryBands.lean)
identifies $F$ with the terminal graph of the restored history.
For the projection $P$ of [Regular §1](overlap_magnetic_regular_dec29.md),
let $c$ be the bound in [Limit (1)](overlap_magnetic_limit_dec29.md)
with the history cost, explicitly
$$
 c=\mathrm{readRate}\big(s,\mathrm{totalPrice}(D,
       \mathrm{historyPrice}(s,\sigma.\mathrm{provider}))\big)/n .
$$
Here $s,D$ are the magnetic choice and its loop bound, and $\sigma$
is the scale of [History §4](overlap_magnetic_history_dec29.md).
For any square integrable column $Y$ take the unique weak solution
$X$ of $(\gamma^\mu\nabla_\mu-\zeta)X=Y$ on the magnetic unit cube,
$0<|\zeta|<\epsilon/96$, with $\epsilon$ the reference perturbation.
[RegularDisk](MagneticRegular/RegularDisk.lean) gives
$$
 PY+\zeta PX=0,\qquad
 (\epsilon/96-|\zeta|)\|X-PX\|\le\|Y-PY\|\le\|Y\|.
$$
Thus [ResidueEstimate](MagneticRegistration/ResidueEstimate.lean) gives
$$
\begin{aligned}
 \mathrm{modeProjection}(F)Y+\zeta X
   &=(\mathrm{modeProjection}(F)-P)Y+\zeta(X-PX),\\
 \|\mathrm{modeProjection}(F)Y+\zeta X\|
   &\le\left(c+\frac{|\zeta|}{\epsilon/96-|\zeta|}\right)\|Y\|.
\end{aligned}
$$
Both errors tend to zero jointly, uniformly in the depth, sampling
width and admitted histories. [RegisteredPatch](MagneticRegistration/RegisteredPatch.lean)
also fixes the same two separated mesh cells of [History §5](overlap_magnetic_history_dec29.md)
before choosing the scale. Their two limiting columns have unique smooth
representatives in the rank-four weak kernel. The signed reading on
the finite marked band exceeds $m^{-8}/2$ in real part even after
a complex error of modulus at most $m^{-8}/4$ for this mesh side $m$.
The bound $\epsilon/96$ concerns the auxiliary magnetic Dirac operator.

## 3. Signed errors with the original microscopic divisor

Use the two nonnegative microscopic densities of
[Source §4](overlap_magnetic_source_dec28.md) with their common
compensation $e^{-u_0^P}$. Index the steps from the microscopic
side at $0$ to the terminal side at $N$. At each step take the same
nonnegative [kernel](MagneticSource/BareBond.lean) $w_i(U,V)$
for both densities, with $\int w_i(U,V)\,dV=1$ in product Haar
measure. For a terminal patch $E$ pull back its indicator by
$$
 p_N=\mathbf1_E,\qquad
 p_i(U)=\int w_i(U,V)p_{i+1}(V)\,dV,\qquad 0\le p_i\le1 .
$$
Write $g_i$ for any measurable integrable real step densities,
starting at the compensated marked density $g_0$. Intermediate
signs are unrestricted. The local difference at the next side is
$$
 g_{i+1}(V)-\int g_i(U)w_i(U,V)\,dU .
$$
Its integral against $p_{i+1}$ is exactly the difference between
the two consecutive readings. Indeed the absolute double integral
in the second term is at most $\int |g_i|$. By
[HistoryTelescoping](MagneticRegistration/HistoryTelescoping.lean),
$$
 \int_E g_N-\int p_0g_0
 =\sum_{\substack{0\le i<N\\\mathrm{steps}}}
   \int p_{i+1}(V)
     \left[g_{i+1}(V)-\int g_i(U)w_i(U,V)\,dU\right]dV .
 \tag{1}
$$
The right side is `patchLoss`. The same formula holds for the
vacuum sequence $f_i$. For the whole space all $p_i$ equal one.
[PatchCorrections](MagneticRegistration/PatchCorrections.lean)
retains the sign of both corrections in the quotient.

On the marked patch assume the [normalized short list, word bounds,
stationary exponent and exact representation](MagneticRegistration/HistoryColumns.lean)
for $g_N$ in one ordered frame almost everywhere. This is
`pairRows` of [MatchedIntegrals](MagneticRegistration/MatchedIntegrals.lean).
It gives $g_N\ge\mathrm{margin}(S)$ there, with the terminal data $S$
of [Source (6)](overlap_magnetic_source_dec28.md). On the vacuum
patch the corresponding `emptyRows` gives the second lower bound
in that equation. Since the initial densities are nonnegative, each
compensated microscopic integral is bounded below by its respective
right side in Source (6) minus its signed correction (1). This
proves [matched_quotient](MagneticRegistration/MatchedQuotient.lean)
when the vacuum correction is below its floor, the corrected vacuum
integral is at most $S.\mathrm{upper}$, and the marked correction is at
most $1-\delta$ times its floor for $\delta>0$.

## 4. Removing the vacuum expansion from the lower bound

On the [fine sides](MagneticSector/WideThreshold.lean) with
`fineTime`, both original integrals are positive. Use $Z_0=e^{-u_0^P}\mathcal Z_P$
and positive numbers $Z_i$ on the later levels. Only $Z_N\le S.\mathrm{upper}$
is used at the terminal end. Apply (1) to $g_i/Z_i$.
For a signed integrable difference $f$ on one side,
[PositiveExcess](MagneticRegistration/PositiveExcess.lean) gives
$$
 \max_{0\le p\le1}\int pf
 =\int\max(f,0)=\frac{\int|f|+\int f}{2},
 \qquad p=\mathbf1_{\{f>0\}}\ \text{attains the maximum}.
$$
Take $E$ to be the marked patch. Then
[relative_floor](MagneticRegistration/DividedPair.lean) yields
$$
\begin{aligned}
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 &\ge \frac{\mu(E)\,\mathrm{margin}(S)}{Z_N}\\
 &\quad-\sum_{\substack{0\le i<N\\\mathrm{steps}}}
 \int \max\left(
 \frac{g_{i+1}(V)}{Z_{i+1}}-
 \int\frac{g_i(U)}{Z_i}w_i(U,V)\,dU,\ 0\right)dV .
\end{aligned}
 \tag{2}
$$
Here $f,g$ in $\mathcal Z_P(f,g)$ are the two original probe profiles,
and $\mu$ is terminal product Haar measure. For $S.\mathrm{volume}$
the uniform lower bound on $\mu(E)$, if the sum in (2) is at most
$(1-\delta)S.\mathrm{volume}\,\mathrm{margin}(S)/S.\mathrm{upper}$,
[relative_threshold](MagneticRegistration/RelativeThreshold.lean) gives
$$
 \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
 \ge \delta\,\frac{S.\mathrm{volume}\,\mathrm{margin}(S)}{S.\mathrm{upper}}>0 .
$$
The division uses a scalar per level. The microscopic vacuum and marked
densities have disjoint support and are never divided pointwise.

The interacting stationary inputs, the marked representation and
the uniform bound on the sum in (2) still have to be proved on one
trajectory. A choice of $Z_i$ alone gives no such bound. The transfer
from the magnetic torus to the physical four-axis antiperiodic
prescription and the physical Hamiltonian gap remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
