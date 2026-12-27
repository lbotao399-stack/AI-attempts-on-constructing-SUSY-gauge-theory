# Independent review of the short smear on the full energy column

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the 15 modules. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.
I previously reviewed [D3](formal_local_review_dec27.md)
**3ccecc611eb9acfaffa77db34756f4d0b2a53e6b**.

**D4 ACCEPT** under the direct replacement provision of
[scope §4](README.md), proof-input blob
**faf13da650e029654be286947188adbac441bc83**.
Proof **b861ff272878c7f5121363e73bce8288b78eccd2**,
tree **726044cef55f156f96d1e1fe8209e25d0ea7ab95**,
parent **51a7771af59b0ac58b00a91508f44b005a9c5887**.
Frozen [rubric](rubric.tsv)
**82da808023e967273f0b10f2032060d2ddfa1826**, D4, weight 3,
“Establish the cone-supported density and short-smear approximation with the uniform norm.”
[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
D.3, TeX lines 2004–2069 and C.1, lines 1704–1768, especially
1730–1740 on time smears at fixed spatial positions.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [LiftEdge](XuGap/LiftEdge.lean) | 952f3d6100dc4c7d38a8c7a865b969c0564c2bd7 | 2 |
| [LiftContinuation](XuGap/LiftContinuation.lean) | 18ee75a6f98d1c5a3446451350c0e6fc3e3df990 | 2 |
| [LiftFlow](XuGap/LiftFlow.lean) | 44875b06b29e260e2972cbd783eb9c51043499ba | 4 |
| [LiftBand](XuGap/LiftBand.lean) | 1a027a9e405ef4b40baeed3f77030938dfe5c2af | 5 |
| [LiftSeries](XuGap/LiftSeries.lean) | c67c375de65831835edbb93db6fc82d69a1b5c02 | 9 |
| [LiftAverage](XuGap/LiftAverage.lean) | 99b8c1851209a75472e52a597b5eaa6fb02ae6f8 | 6 |
| [LiftLocal](XuGap/LiftLocal.lean) | 6c67bef68ad888c621653a17f0a3f020cbe65333 | 4 |
| [LiftDensity](XuGap/LiftDensity.lean) | add6e9202da16d2c37c4882547fcb87e25a239b7 | 3 |
| [LiftFamily](XuGap/LiftFamily.lean) | 47a98249c11e0cfc1db26a8edc7256f5a15e4022 | 3 |
| [LiftUniform](XuGap/LiftUniform.lean) | ac90030934f983487e901d657c0752ba0ba21feb | 3 |
| [LiftSpectrum](XuGap/LiftSpectrum.lean) | 70d8275b83b2e624b83fcf30e616b49d3aaf9a92 | 3 |
| [LiftColumn](XuGap/LiftColumn.lean) | 06194e4e39d1769aabca79fe9491c9e0e86754b3 | 6 |
| [LiftRecover](XuGap/LiftRecover.lean) | 46da04ea559d5a6adba12b890fab0f58c906a29e | 3 |
| [LiftVacuum](XuGap/LiftVacuum.lean) | 51839bc66eab647ccb46d8feb65b84ad9a5b6a53 | 5 |
| [LiftShort](XuGap/LiftShort.lean) | 7a93644d291b854f0e829e1c27828dc030e0e769 | 2 |
| [Entry point](XuGap.lean) | 3d409f697e422886419061e3390df09cfb733bb5 | imports |

The direct local predecessors are
[TimeApproximation](XuGap/TimeApproximation.lean)
**c07ca7c1ea8993e325d916d078889ebccc31b19a**,
[CompactProduct](XuGap/CompactProduct.lean)
**e1a13174343052c74a666dc95d3ef294f3a5472b** and
[ShortTime](XuGap/ShortTime.lean)
**340d1b4190e961d98ead1cb131590cb8586490b9**.
I checked the diff, imports, proof and source pins and nine package
revisions in the [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**.
I ran the input and report checks of the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
All 60 distinct theorem reports match the successful lift-build.log,
SHA-256 **d4553ce63ae434525c9ece2b55ba412830b363d50f554cacf3ba6f0995322e90**.
Only propext, Classical.choice and Quot.sound occur. The author handles
the fresh replays separately.

## The required density

Xu uses four-dimensional Schwartz density modulo tests missing the
translated forward cone to obtain a single short smear on the entire
output of $X_i(f)P_1$. The formal proof obtains this approximation
directly in the supremum of column operator norms. It uses the one-sided
energy transfer of the cone and C.1 time smearing at a fixed spatial
point. It does not assert the standalone four-dimensional test-space
density theorem. This replacement supplies all three estimates needed
after the density argument in D.3, including the full adjoint vacuum
limit, with a fixed factor two for recovery of the original compression.

For scale $i$ take $V_i=P_1$ and $Y_{ij}=P_{j+1}X_iP_{j+1}$ in the
corresponding units. The output energies obey $0\le E\le1$ or $j<E\le j+1$
for integers $j\ge1$. This endpoint choice includes energy one
exactly once. The original polynomial bound with constant $C_0$
and exponent $b$ gives, for an integer $m\ge\max(0,b)$,

$$
\|Y_{ij}\|\le C_0(2+j)^b\le 2^m C_0(1+j)^m .
$$

Use this last constant as $C$ in LiftGrowth. Each bounded block
generator $H_j$ can be extended by its interval midpoint on the
complement, as in [UnitBlocks](XuGap/UnitBlocks.lean). Suppressing
the scale index and writing $\mathrm i$ for the imaginary unit, the
transfer generator on an operator $Z$ is

$$
A_j Z=\mathrm i(H_jZ-ZH_0),\qquad
\|A_j-\mathrm i j\,1\|\le1,\quad
(j-1)\|Z\|\le\|A_jZ\|\le(j+1)\|Z\| .
$$

Input energy at most
one and output energy nonnegative give transfer at least $-1$.
The high blocks have the positive imaginary generator sign.

## Continuation in the common norm

For time test $g$, let $u_j(g,t)$ be the translated, smeared block
in LowerTransfer.part. For $j\le2$ use $1+j\le3$ and direct
convolution. For $j\ge2$ use $1+j\le3(j-1)$ and integrate by parts
$m+3$ times with [SchwartzBlock](XuGap/SchwartzBlock.lean).
Writing $L(g)$ for liftCost with its factor $3^{m+3}$, this gives

$$
(1+j)\|u_j(g,t)\|\le \frac{L(g)}{(1+j)^2},\qquad
\left\|\sum_{\substack{j\ge0\\\mathrm{output\ bands}}}u_j(g,t)\right\|
\le 2L(g).
$$

For $\operatorname{Im}z\ge0$, the orbit of each smeared block
extends by the operator exponential. On $|z|\le R$,

$$
\begin{aligned}
\|e^{zA_j}\|&\le e^{-j\operatorname{Im}z}e^{|z|}\le e^R,\\
\|A_je^{zA_j}u_j(g,0)\|&\le e^R L(g)(1+j)^{-2}.
\end{aligned}
$$

The extra moment makes the derivative series summable up to the
real boundary. LiftContinuation uses the convex half-disk to
dominate difference quotients. This justifies differentiation at the
edge without assuming boundary analyticity.

Take the quotient by the norm closure of the range of time smears
supported in $[-r,r]$. For a normalized smooth bump with outer
radius $\rho<r$, its translates have zero quotient for $|t|<r-\rho$.
The boundary derivative vanishes there by the real slopes. Extension
by zero below the interval is holomorphic across it. The identity
theorem and boundary continuity propagate vanishing to every real
translate. Fubini at each block and the summable norm bound exchange
the two time tests. Thus averages of the translated $g$ against
these bumps belong to the closed range. Shrinking $\rho$ gives the
column for $g$ by norm continuity.

LiftFamily places all scale indices in the bounded-function Banach
space with the supremum norm. Its coordinate generator obeys the same
interval bound. The exponential solves the differential equation in
that norm, and coordinate evaluation recovers every original block,
integral and sum. Hence the **same** $f$ works for every scale,
even for an uncountable index set. The limiting filter in the
vacuum assertion is unchanged.

## Support, normalization and adjoint

shortSupport gives a compact smooth time test supported in the closed
segment $[-r,r]$. For an open spacetime ball of radius $\eta$, one may
take $r=\eta/2$ to leave room for the shrinking original support and
a slight enlargement. C.1 permits this fixed-position use. There is
no unit-mass condition on the approximant $f$.

The reference test $g$ of short_compression is a fixed nonnegative
bump of integral one with outer radius at most $1/4$. Conjugation on
the unit band changes $Y_{i0}$ by at most $2|t|\,\|Y_{i0}\|$.
Thus its average differs by at most half the original norm.
The high output pieces are killed by left multiplication by $V_i$.
Consequently for $B=2L(g)$, fixed before $r,\epsilon>0$, the proof gives

$$
\begin{aligned}
\|(X_i(g)-X_i(f))V_i\|&<\epsilon,\\
\|X_i(f)V_i\|&\le B+\epsilon,\\
\|Y_{i0}\|&\le 2\big(\epsilon+\|V_i X_i(f)V_i\|\big).
\end{aligned}
$$

No seminorm of the short test enters $B$. For the adjoint use
$\overline{f(t)}$ at the same time and $Y_{ij}^\dagger$ before
selecting the output piece. In the physical realization,

$$
Y_{ij}^\dagger\Omega=P_{j+1}X_i^\dagger\Omega,\qquad
X_i(f)^\dagger\Omega=X_i^\dagger(\bar f)\Omega .
$$

Taking the adjoint of the input-restricted column alone would instead
insert $V_i$ on this output. LiftVacuum uses the full adjoint field
column. Its $j$th term has norm at most
$\|f\|_1\|Y_{ij}^\dagger\Omega\|$, tending to zero at fixed $j$.
The majorant $L(\bar f)\|\Omega\|(1+j)^{-2}$ is summable for this
fixed test. Dominated convergence gives the full limit.

## Independent controls and remaining scope

With Python and SymPy 1.14.0, seed 305122704, I checked 32 complex
operator and transfer tables at energies $0,1/2,\ldots,4$.
The reconstructed column and full adjoint vacuum matched direct
matrix multiplication. Projecting the adjoint output to the unit band,
conjugating the frequency response without reversal, starring a
preselected output block or omitting test conjugation each failed
all 32 cases. I also checked 575 exact interval pairs and 650
polynomial, moment and tail inequalities. These finite controls
test the conventions. The infinite series and uniform quantifiers
are justified by the arguments above.

D4 alone qualifies. LiftCuts and LiftGrowth express the band data
used in the proof. Their abstract fields alone do not identify an
arbitrary family of tables with one physical local field. A1, A2
and H1 must realize the spectral decomposition, two-sided
compressions and the equality of these columns with the field and
adjoint smears. Local bounded approximation on the smooth vectors
and vacuum, including affiliation or the spatial regularization
needed for that application, remains in D5. Application to the
rescaled tensor remains in D6. This review assigns no construction
credit and proves no mass gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 20:17:49 UTC.
