# Opening the first restored quartet in the original gauge integral

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· supplier to [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· adjoint overlap D11 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex.
[Source pins](pins.json) · [scope, review and replay](receipt.md).

**The full lower bound remains open.** We prove an integral bound
on the part where changing one link can open the first quartet at
a measurable scale. The interval, its sign and the selected derivative
can depend on the starting field. The cost depends on the local
hard inverse and on which hard modes enter the opened band.
There is no required global next gap. We also give a direct physical
test at this degree which avoids bounding the entire deletion.

## Target and scope

In each class put $r=h+2$, $u=(a\rho^2)^{r/2}$,
$H_j=\prod_{i>j}\sigma_i$, $Z_j=\int H_j\,d\mu_B$,
$\nu_j=H_j\,d\mu_B/Z_j$ whenever defined and $z_h=Z_h$.
At this first restored quartet the duplicate slots of
low_rank_pressure/ranks (R7) give
$$
 \mathbb E_{\nu_r}\sigma_r^2=z_h/Z_r .
$$
The target $\mathbb E_{\nu_r}\sigma_r^2\ge c u^2$ is exactly uniform
boundedness of $u^2 Z_r/z_h$. This is a sufficient scalar input
for the low ordinary lists at $2r$ sources by low_list/lists (6).
It is stronger in form than the physical estimates using fixed
clover or polar profiles. We make no necessity claim for this scalar.

| Result | What is proved |
| --- | --- |
| [Local map](local.md) (L1)–(L6) | The restriction between Wilson and chiral projections, oriented from the smaller space, is a tall quaternionic matrix. Its full complex column volume is $c_h$ on minimal index. Removing one right line gives $H_r$. A real link change controls both this complementary determinant and the small Schur column. |
| [Haar averages](averages.md) (A1)–(A7) | One maximal-average estimate covers field-dependent intervals. Endpoint spectral projections pay for all marks together. Only modes in a fixed annulus enter (L3)'s count. There is an adaptive prefix version with no summation over opening scales. |
| [Consequences](consequence.md) (C1)–(C8) | $u^2\int H_r\mathcal R_m\,d\mu_B\le C z_h$ with explicit bounded weight. A positive quantile (C2) would finish the scalar. The last-index shell (Q1) at $r$ has no crowding cost. The response-weighted deletion costs at most an ordinary count mean, hence $O(1+V\beta^{-4-1/100000})$ in these units using the cited pressure. |
| [Exact physical block](block.md) (B1)–(B12) | One transported width-three block compares the full deleted integrals within fixed factors at $r$ and the entire clipped integral after rescaling its budget. An index-density insertion isolates the protected integral in both descriptions. The gauge fiber is retained. |
| [Signed coefficients](signed.md) (S1)–(S3) and [grouped lists](twist.md) (G1) | At $2r$ ordinary slots the variation bound is equivalent to bounding one positive integral supremum using $r$ physical pairs. Its kernel term survives where $c_h=0$. The change from the low to full positive test costs at most $C_d(a\rho^2)^{h/2}(1+\log\beta)\beta^{-7/120}$ on square roots. |

For example, the first-order amplitude on an interior collar is
$c\,\|T\dot F_0 S\|^2/(a_e b_e R_e)$ in the notation of (L2).
Here $S$ is the removed line, $T$ its left space including the
excess null rows, and $a_e,b_e$ are their local weighted sizes.
The scale $R_e$ pays for the true gauge curvature and the two
local inverse norms of the hard block. The derivative can vanish
while a higher Schur coefficient still contributes. Formula (A3)
makes this quantitative for any fixed finite menu of orders.

Two obstacles are real. The extra index-protected kernel occurs
on positive-measure sets in every class under the pinned smooth
index inputs. In seven even classes there are also open sets
arbitrarily poorly covered by the one-link test even at minimal
index. We give no asymptotic probability lower bound on either
event. Neither constitutes a counterexample to the desired
**average**. The specific missing inputs are (C2), or a substitute
covering the poorly responsive portion including the protected
term in (B12), or independently an upper bound on the integral
of $Y$ in twist.md for the physical problem. Remaining higher ranks,
the unbounded source hierarchy and all continuum and volume
conclusions are outside this result.

## Regulator and units

Use the pinned main `2132234d97c878a75827fbc268fe8642d228f42d`.
Let $V=N^4$, $N=32\cdot3^i$, $a^{-1}=32\cdot3^j$,
$d=aN=3^{i-j}$ fixed, sufficiently large for the chosen compact
physical lift. First refine with $\beta/\log N$ bounded above
and below by positive constants. Keep the original fitted target
where applicable. No external-sector fit is chosen.
Set $\rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$,
$w=a\beta^{-1/40}$ and $\lambda=a\rho^2$ in estimates.
In Berezin expressions $\lambda$ instead denotes the integration
variable. In local.md and averages.md $s$ denotes $\sigma_r$.
Elsewhere $s$ counts kernel skew pairs.

Use periodic fundamental $SU(2)$ links on four equal even axes.
For a closed binary face field $B$ with periods $b_{\alpha\gamma}$,
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\qquad
 d\mu_B=g_B\,dU,\qquad g_B=\prod_p W_\beta((-1)^{B_p}U_p),
$$
$$
 W_\beta(X)=\exp(\beta\operatorname{Tr}X/2)
   \int f(Y)f(X^{-1}Y)\,dY,\qquad
 f(Y)=\mathbf1_{t<1}\exp[-1/(1-t)],\quad
 t=240^2(2-\operatorname{Tr}Y),
$$
with $f=0$ for $t\ge1$, ordinary fundamental trace and probability Haar.
Keep the entire support in each class at zero angle. There are 36
even and 28 odd labels. Compensating link signs and a coboundary
change preserve the corrected faces and adjoint operator, with
spectators pulled back. Fundamental holonomies, flat representative
choices and flux labels are distinct. No relative class weight is
computed. Spin cuts move by a site sign also acting on rows.

Use the mass-one Hermitian Wilson matrix $H_W$ with signed adjoint
hops, all four AP seams, chirality $\Gamma$ and spin $J_{\rm spin}$,
$$
 D=(1+\Gamma\,\mathrm{sign}H_W)/2,\quad C=J_{\rm spin}^{-1}\Gamma,\quad
 D_m=D+m(1-D),\quad p(m)=\operatorname{Pf}(CD_m),\quad c_j=[m^j]p(m).
$$
One Majorana has positive exponent $\lambda^T CD_m\lambda/2$
and ordered site, spin and real adjoint color slots. Thus
$\operatorname{Pf}C=1$. Count the ordered singular values of $D$
once per skew pair, $K=6V$ entries. The index
$\nu=\operatorname{Tr}\Gamma(1-D)$ satisfies
$s=\dim_{\mathbb C}\ker D/2\equiv\nu/2\equiv h\bmod 2$.
The polynomial has $h$ forced mass slots and $3V-h$ factors
$\sigma^2+(1-\sigma^2)m^2$, with $h$ leftover unit slots.
In particular $c_h=H_h$ and $z_h>0$ past F/anchors' onset.
For $h=1$ the original vacuum at zero mass is identically zero.
The insertion measure is $d\mu_B/z_h$ on undivided coefficients.
No positive sea mass is used.

For the physical tests take unit $C^1$ spin profiles on a fixed
compact support inside the F/sources lift. Use the six corrected
four-leaf clovers $Y=(F_p^i/g)$, $g^2=4/\beta$, and
$P_{\rm pol}=(YY^T)^{-1/2}Y$ at full rank, zero otherwise.
Set $v_{x,\alpha,c}=a^2 f_\alpha(ax)h_{I,p,c}(x)$ for a column of
either array. Odd sources go on the left, equation rows
$F_i D_m=a^{-1/2}v_i^T D_m$ first, ordinary $\sqrt a\,v_j^T$ second.
The prescribed equation correction is
$\exp(-\xi^TF D_m C^{-1}F^T\xi/2)$, leaving the common mixed
exponential with entries $v_i^TC^{-1}v_j$ and the ordinary polynomial.
Our new test concerns just its ordinary factor. With
$CD=Q(\bigoplus_j \sigma_j J)Q^T$, $J_{12}=1=-J_{21}$, the term on
$r$ selected skew pairs $I$ is
$(-a)^r\det Q\,\det(V_{\rm selected}\bar Q_I)\prod_{j\notin I}\sigma_j$
for undilated rows of the ordinary stack. In field order multiply
by another $(-1)^r$. Keep every kernel direction. Group identical
height lists before variation, including repeated marks. The low
list threshold is $w$.

## Reading and replay

A denotes `n1/research/overlap_adjoint_20261205` and F denotes
`n1/research/overlap_d11_nonexact_center_flux_20261226` at the main pin.
P, L and R respectively denote the read-only pfaffian, low_list
and low_rank_pressure lanes listed in [receipt.md](receipt.md).
No branch needs another lane installed to run the finite checks.
With Lean 4.19.0 or 4.32.0 and Python with SymPy 1.14.0, run
`python3 -I -B replay.py` here. The exact archive contains the
incremental Git bundle and its SHA-256. The finite Lean proofs
and exact checks cover the statements specified in the receipt.
The integral estimates and analytic bridges are proved on paper.
