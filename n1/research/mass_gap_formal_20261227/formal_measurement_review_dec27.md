# Review of local even measurements in Xu D.2

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof.
OpenAI Codex GPT-6 /root/xugap_review performed this distinct,
same-family internal AI scope review.

**D3 ACCEPT** for the conditional SU(2) deduction.
[Proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3e2786751009bf13db031b11244bafebdc71ca85)
**3e2786751009bf13db031b11244bafebdc71ca85**,
tree **d30688941450ade8985b512f3f63ae2ccf3be3e5**,
parent **2598a6f4f34c520d0e8bca96b5adc8cc5f30e971**.
I used [§4](README.md) at **284141e05dadf6752a2dbecfee7b5a6ca0d3506a**
and [rubric row D3](rubric.tsv) at
**82da808023e967273f0b10f2032060d2ddfa1826**.
The source is [Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
§3 and Appendices C.1, C.2 and D.2, TeX lines 699–725, 1708–1722,
1769–1785, 1803–1813 and 1944–2002,
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [DenseInverse](XuGap/DenseInverse.lean) | 1c9fb47f4a50900584daa86ab20fd2f49098182f | 6 |
| [CoreResolvent](XuGap/CoreResolvent.lean) | e3de2ffb2caa53a6e093b5c52d507fa6e4dcb883 | 6 |
| [ResolventStep](XuGap/ResolventStep.lean) | bf3564c65ad4ad63bc48130c834d8fc9c6705f34 | 5 |
| [IteratedEnergy](XuGap/IteratedEnergy.lean) | 66cfb15aba524b1528df786650e262c59bd21bad | 9 |
| [RegularCuts](XuGap/RegularCuts.lean) | 4d5ebf230e3afbb9e2d829d11f8216efe73f85b9 | 8 |
| [CutResolvent](XuGap/CutResolvent.lean) | 3906a9e0cc20054b5e91a22ee45c6bb154cf1899 | 5 |
| [DenseShift](XuGap/DenseShift.lean) | e4957385bed91f356be07c6feb1ae84866f88731 | 3 |
| [RemoteGraph](XuGap/RemoteGraph.lean) | c18c217f592395fead849e5f7d4dec22db6331f8 | 3 |
| [TowerDomain](XuGap/TowerDomain.lean) | 90d1d388ce80c683c1ba1041f4f9e4237794309f | 5 |
| [FieldPolynomial](XuGap/FieldPolynomial.lean) | cf30274e93b175ab9f9ffe1fd828975333a9f832 | 2 |
| [ChargeEnergy](XuGap/ChargeEnergy.lean) | 260f4771ea135765433c22927a68a14e8ee932c1 | 5 |
| [EnergyTower](XuGap/EnergyTower.lean) | cded2d87bf7b16a1fd1196b97b71557dcbeda56b | 4 |
| [TwistedJacobi](XuGap/TwistedJacobi.lean) | 0f91c480e618a832e8eda946e0af33a51331f5f7 | 12 |
| [SmoothTwist](XuGap/SmoothTwist.lean) | 56b18ff335b721624c9973ab6e762d5f4392b110 | 3 |
| [SpinCharge](XuGap/SpinCharge.lean) | bb815710ab86324f39b11b04037291bc1222b40b | 7 |
| [SpinBound](XuGap/SpinBound.lean) | 02dcf08e2a4cba3c8e14438348a30b746baa1682 | 7 |
| [SpinOnBand](XuGap/SpinOnBand.lean) | 52193d50bd429099c866dec94d298c527675f9b3 | 6 |
| [LocalVariation](XuGap/LocalVariation.lean) | 96bb91da23f1387bebfd620731c19dbb6266a9fa | 5 |
| [MeasureColumn](XuGap/MeasureColumn.lean) | a6220debae9a373e5c2bb8a71c391839e98f55ae | 3 |
| [RestSpace](XuGap/RestSpace.lean) | 638beefbcfd5fb3f0d98a9a32853d11fce663018 | 1 |
| [MeasureOrbit](XuGap/MeasureOrbit.lean) | a9470dd6a86e7289de2613c05874292bee3718d4 | 3 |
| [MeasureShell](XuGap/MeasureShell.lean) | f4076557af920eb28eb87219e1f0132a7abc652d | 3 |
| [MeasureSum](XuGap/MeasureSum.lean) | 59f26fa2ac95946d3452ce0aa6778c2e1f22138a | 2 |
| [ComplexBall](XuGap/ComplexBall.lean) | f5575c0a58b1aa48bd458b8b456c912847bded2e | 3 |
| [BoundedForm](XuGap/BoundedForm.lean) | 3aa4f5dc488226134e6d4f7472f7c509aef1b665 | 2 |
| [BoundedConstant](XuGap/BoundedConstant.lean) | e953f9d66c41d820ebc0b1ed903b8e26f8f5bb1c | 2 |
| [ApartRegions](XuGap/ApartRegions.lean) | c395f0d62fb0f5ac39343112878242268df9edca | 5 |
| [MomentumMesh](XuGap/MomentumMesh.lean) | 1193ac6002b5340a28d7732f1863edb53ecc6fc0 | 6 |
| [SpectralCells](XuGap/SpectralCells.lean) | 484c53bb0ca63c27138fe540d8ef7dca0b05201f | 7 |
| [EnumerateWaves](XuGap/EnumerateWaves.lean) | b9319e97d583e4093abcf65aa5076a0069c4a1f8 | 2 |
| [MeshLimit](XuGap/MeshLimit.lean) | 630a4eda02fe85e7eb93b890c5553cdf62e4f83c | 7 |
| [Transport](XuGap/Transport.lean) | 8d551ba34e88f2c3ae402ba02c974f659bb73d5b | 14 |
| [CellPairs](XuGap/CellPairs.lean) | a30c0f947a30953aa434a7e61d0b51e286acf06d | 3 |
| [PhysicalBand](XuGap/PhysicalBand.lean) | e7d767ab956d62775f81b6f4779a4bdf0e64e1fc | 6 |
| [BandSlope](XuGap/BandSlope.lean) | 3cc9977f40b7f68827647ba445cad80020a630e1 | 5 |
| [SpinSymbol](XuGap/SpinSymbol.lean) | a17d986d90384d870424848071d546879ea5e2cb | 5 |
| [NullGenerator](XuGap/NullGenerator.lean) | 7a4e1efe4c3aac73070b993354a0706b22cbbe12 | 3 |
| [MovingDerivative](XuGap/MovingDerivative.lean) | 7c35e05dbe8b80bdd3b4adac8c0d5e4eb81d7227 | 4 |
| [LocalTransport](XuGap/LocalTransport.lean) | 3b4fca275529c8bf5fa85a30736c2c86f1b70a70 | 7 |
| [MovingGraph](XuGap/MovingGraph.lean) | 65915b1b2441ac34efd6bae2393095b6f1b2adfd | 6 |
| [AxisMotion](XuGap/AxisMotion.lean) | a63f6b66d5db72abd22b6dad5e8f08690aec84b8 | 7 |
| [WeakVariation](XuGap/WeakVariation.lean) | 0890b6f848b28c9db71ec91fd52d7982a10fe6f0 | 5 |
| [WeakTower](XuGap/WeakTower.lean) | 48dcde6dff9c744d2cd32005342a49c8a7f52d6d | 4 |
| [AverageOperator](XuGap/AverageOperator.lean) | db22800518e94d3a90a2349152777d26ec6f2794 | 8 |
| [AverageLocal](XuGap/AverageLocal.lean) | ce0312a94482669cd5d1588c17828a26cf2d06eb | 3 |
| [TimeChainRule](XuGap/TimeChainRule.lean) | 356cc3aa864ce0a70ead7eeaa5f7291335fef231 | 4 |
| [SeedReading](XuGap/SeedReading.lean) | c14e44682d8591941d868a00e223fc6ae26dca60 | 1 |
| [CoreShift](XuGap/CoreShift.lean) | 995a072cd0456ded49dba8e19c37fed528e9573e | 5 |
| [ShiftReading](XuGap/ShiftReading.lean) | 6eb3dea3695596d2b3771f4a22c247fcf63213c0 | 2 |
| [RemoteDerivative](XuGap/RemoteDerivative.lean) | 6a73b9bae9c4fe5f7e17a7317dd0fda6c0078b38 | 3 |
| [LocalPair](XuGap/LocalPair.lean) | 22731288c47b2ecc085aeda737af780f0e737134 | 2 |
| [CenteredReading](XuGap/CenteredReading.lean) | ae903b55d20fa3929a70e920258fe0ade1aae588 | 6 |
| [UndoAverage](XuGap/UndoAverage.lean) | 76f329d5b1ac44dfbb773b4b63611f847e85ecd4 | 3 |
| [PhysicalMeasurement](XuGap/PhysicalMeasurement.lean) | b173c2d7adc686e9d3d6f866504cb732196426ec | 1 |
| [SmallMeasurement](XuGap/SmallMeasurement.lean) | b4bc338c8e11842ca9b3d6a3fe9acba476524357 | 5 |

## 1. Conclusion and hypotheses

[ContinuumSector.small_measurement](XuGap/SmallMeasurement.lean)
proves the following estimate. On the given sector there is one
$C\ge0$ such that for every $E,r>0$ with $rE\le1$ and every even
local contraction $A$ of the double cone $|x^0|+|\mathbf x|\le r$,
$$
 \left\|P_E A P_E-\langle\Omega,A\Omega\rangle P_E\right\|
 \le C r E.
$$
The spectral cut includes the endpoint. The norm is on the entire
Hilbert space. Even local projections and non-Hermitian even contractions
are covered. The Lean statement uses the centered cone. Translation
of the algebra and unitary conjugation preserve the estimate since
translations fix the vacuum and commute with the energy cut.
Both choices of the Boolean flag give the same even tests by
[even_iff_observed](XuGap/GradedNet.lean).

The base data are those of [ContinuumSector](XuGap/ContinuumSector.lean)
and the [A1–A2 review](formal_sector_review_dec27.md), blob
**8d83a9fe22b351e91534d326e17c14a3955cc48e**. In particular the
translation spectral calculus in the forward cone, smooth domain
$D$, grading $\Gamma$, superalgebra, covariant fields with formal
adjoints and cyclic normalized ground vacuum all belong to the
same positive metric space. Invariant vectors perpendicular to the
vacuum vanish. The additional [local hypotheses](XuGap/OperatorLocality.lean)
are substantive.

- OperatorLocality means that at spacelike separation a bounded
  even observation and its adjoint preserve the closed graphs of
  all remote generating smears. This is locality at the level of
  the algebras generated by the closures. A formal relation on a
  common core alone would be insufficient.
- WardLocality puts the graded variation by each real spinor charge
  of a compact generating smear in the linear span of the actions
  of smears in the same region. The statement allows differentiated
  test functions within that support.

These express Xu's local algebra and local generator Ward inputs.
They leave the locality of the variation of a smoothed bounded
observation to be proved. There is no assumed bound on a shrinking
region, transfer shell or gap.

## 2. Smoothing and the common domain

Start with a Hermitian contraction. A single real ShortSeed $f$
supported on $|t|\le1/16$ has integral and $L^1$ norm one. Use
$$
 B=\int f(t)\alpha_{rt e_0}(A)\,dt,\qquad K=\int |f'(t)|\,dt.
$$
The integral is taken on vectors. This only requires strong
continuity of the bounded orbit. Covariance of smeared fields
gives transport of each closed graph in both directions, hence
transport of the graph commutant, including adjoints. Integrating
the commutation relations localizes $B$ in the closed Euclidean
ball of radius $2r$. It stays even, Hermitian and contractive,
with the original vacuum mean. No invariance of $D$ by $A$ is used.

For $N=1+H$ consider the closed subspace of $\prod_{m\ge0}\mathcal H$
obtained by closing the columns $(N^m v)_m$, $v\in D$. Its zeroth
coordinate belongs to $D$. Indeed on each unit band $j>0$ the tail
bound implies
$$
 (1+j)^m\|\operatorname{band}_j v\|
 \le 2^{2m+1}\|N^m v\|.
$$
The inequality passes to the closure coordinatewise. The norm
bounds band zero. These are precisely the rapid decay estimates
needed for the zeroth coordinate.

TimeChainRule differentiates the scalar orbit by moving both
translations onto smooth test vectors. Integration by parts gives
the weak chain $[H,B_k]=B_{k+1}$ with $B_k$ formed using
$(i/r)^k f^{(k)}$. For $v\in D$, WeakTower iterates after projecting
on the left. Each $N^m P_n B_k v$ equals $P_n$ applied to a fixed
finite sum of $B_{k+j}N^{m-j}v$ with binomial coefficients. The
strong exhaustion $P_n\to1$ gives convergence in the product
topology. The zeroth coordinate argument now gives $B_k v\in D$,
so the chain holds there as an operator identity. The bound needed
uniformly in $r$ and $A$ is $r\|[H,B]v\|\le K\|v\|$.

A separate Baire argument on the complete metrizable column closure
gives each remote smear $F$ a finite energy order. The closed sets
$$
 \{u:\ |\langle u_0,F^{\rm back}z\rangle|\le n\|z\|
             \text{ for all }z\in D\}
$$
cover that space by the formal adjoint identity. Interior of one
set gives eventual boundedness of $\|Fv_j\|$ whenever every
$\|N^m v_j\|$ tends to zero. Failure of all polynomial estimates
would supply $\|N^j v_j\|\le 1/(j+1)$ with $\|Fv_j\|>j$.
Monotonicity in the power contradicts this boundedness. Thus
$\|Fv\|\le c_F\|N^{m_F}v\|$ with $c_F,m_F$ free to depend on $F$.

## 3. From local generators to the remote algebra

For the Weyl pair indexed by $0,1$ let
$S_z=Q_0+zQ_1+\bar Q_0+\bar z\bar Q_1$ and $Y=[S_z,B]$.
The charge is odd and symmetric, and $Y$ is odd and skew on $D$.
The twist $T=\Gamma Y$ is symmetric. Its sign is opposite to
Xu's $i\Gamma(iY)$, which has the same commutation properties.
Graded Jacobi and the two locality inputs imply $[T,F]=0$ on $D$
for each remote generator. All iterated time commutators of $T$
are bounded relative to $N$ by the charge estimate and the
bounded chain for $B$. Here $N$ uses unscaled energy. These bounds
may depend on the chosen $B,r,z$.

The proof uses resolvents in place of the unitary evolution in
Xu lines 1983–1998. For $C_j=P_{4(1+j)}$ and $T_j=C_j T C_j$,
the spectral tail gives $(1+j)\|(1-C_j)v\|\le\|Nv\|$.
Expansion of the powers and this tail give, uniformly in $j$,
$$
 \|[N^m,T_j]v\|\le c_m\|N^m v\|,\qquad
 (1+j)\|N^m(T-T_j)v\|\le d_m\|N^{m+2}v\|.
$$
The first bound is weaker than Xu's half-power improvement.
Each $T_j$ extends to a bounded symmetric operator with range
in $D$. Hence $(1+itT_j)u_j=y$, $y\in D$, has a solution in
$D$. At
$|t|\le1/(2(1+c_{m+2}))$ the commutator term can be absorbed.
This gives $\|N^{m+2}u_j\|\le2\|N^{m+2}y\|$. Consequently
$(1+itT)u_j\to y$ in the $m$-th energy norm.

Order zero produces a fixed $t>0$ with dense range for both signs.
The inverse on each range extends by contraction to $R_{\pm t}$.
Pairing against the opposite shift proves injectivity and
$R_t^*=R_{-t}$. The delicate point is getting **one** parameter
for the full remote family. For an individual $F$ choose
$s=at$, $0<a\le1$, small enough for order $m_F$. Commuting $F$
on the core and applying its polynomial estimate to the residual
gives $(u_j,Fu_j)\to(R_s y,R_s Fy)$. Closure then gives stability
of the entire graph under $R_s$ on both entries. The identity
$$
 R_s\big(a y+(1-a)R_t y\big)=R_t y
$$
transfers this stability to $R_t$. Iterate from zero on each entry
of a graph pair. The error on input $y$ is at most
$(1-a)^n\|R_t y\|$. This works also at $a=1$ and for the negative
parameter. Thus $R_t$ belongs to GraphComm, without a uniform
energy order or a uniform lower bound for $a$.

Every remote even smoothed observation $B'$ consequently commutes
with $R_t$. Since $B'$ preserves $D$, injectivity implies $[T,B']=0$
there. Removing the parity twist gives $[Y,B']=0$. In scaled spatial
coordinates, separation greater than 24 makes the enlarged balls
of radius $4r$ spacelike. The margin from $2r$ permits small shifts
in each coordinate. Differentiating the ordinary commutation
relations in matrix elements gives $[[P_\mu,B],B']=0$.
Since $S_z^2$ is a linear combination of these generators, the
second Jacobi identity gives $\{Y,[S_z,B']\}=0$ on $D$.
This proves the domain and locality result needed for D3.

## 4. Scale dependence and centering

Write $e=rE\le1$, $s_z=4(1+|z|)$. The real charge and variation
bounds used in the estimate are
$$
 \|\sqrt r\, S_z P_E\|\le s_z\sqrt e,\qquad
 \|\sqrt r\, [S_z,B]P_E\|\le s_z(\sqrt{K+1}+1).
$$
The second uses $r\|HBv\|\le(K+1)\|v\|$ on the band. Strong
continuity of the translated variation on a fixed smooth vector
follows from the energy bounds and translation covariance.
Skew symmetry and spatial anticommutation give the vanishing sum
of inner products in [OddBand](XuGap/OddBand.lean) using the
**full output columns**. The left projection can then be applied
to the integrated column at norm cost one. Inserting a projection
inside the anticommutator would have lost the locality argument.

For $Z=B-\langle\Omega,B\Omega\rangle I$, set
$M(x)=\alpha_{rx}(P_E Z P_E)$. Each projected translation wave
admits finite measurable step approximants of norm at most one
with error at most $4\|x\|/(n+1)$ at translation $x$. The two-sided
expansion uses ordered pairs of cells. Their frequencies are
$r$ times differences of tags in four-vector coordinates and
have norm at most $4e$. The resulting wave sum is bounded by
$\|Z\|$ regardless of the number of cells. This supplies the
actual TransferBand for $M$ without any finite-rank restriction.

The link between the spectral derivative and the algebra fixes the
factor two and the sign in the second spatial entry. For
$n_z=(1+|z|^2,2\Re z,-2\Im z,1-|z|^2)$ and
$Q=\sqrt r\,S_z P_E$, the spectral multiplier of $Q^2$ on the
cut is $2r\,p\cdot n_z$ with lower momentum components. The
uniform quadratic phase remainder permits differentiating both
projected waves in operator norm. Thus
$\partial_{2n_z} M(x)=i[Q^2,M(x)]$.
The commutator $[Q,M(x)]$ is exactly the projected first variation
at $rx$ because the vacuum subtraction commutes with $Q$.

The finite angular cover chooses a nonvanishing null component
on each patch of a fixed annulus. The proof permits a separate
spinor on each patch. Compact division and the cutoffs are
chosen once. In the rest frame the three spatial widths are of
order $\tau$, so the first variation costs $O(\tau^{3/2})$ by
the box estimate. The next charge costs $O(\sqrt e)$.
Division by the derivative costs $O(1/\tau)$, giving
$O(e\sqrt{\tau/e})$ for one annulus. With $\tau=e4^{-j}$ the
ratio in [CenteredBand.sum](XuGap/CenterSum.lean) is $1/2$.

There is a separate check at zero transfer. BoundedForm uses a
single auxiliary energy piece for the bounded orbit on the whole
space. The external projections remain $P_E$. After compact
testing, sufficiently distant spatial translations commute with
each fixed bounded local preparation, uniformly on the compact
support. Cyclicity gives the required dense pool. Rescaling the
translations by $r>0$ preserves vacuum uniqueness, and the
vacuum expectation is zero. These facts realize the hypotheses
of [CenteredBand.recover](XuGap/RecoverCentered.lean), excluding
a constant remainder. The annuli therefore bound $\|M(0)\|$
by $C_0 e$ with one constant for all the smoothed readings.

## 5. Return to the original contraction

The bound for removing the time smear is additive. On the cut
the two projected translation factors give
$$
 \|P_E(\alpha_x(A)-A)P_E\|\le 8 E\|x\|.
$$
For $x=rt e_0$ on the fixed support of $f$, integration costs at
most $rE$. The mean is unchanged. This directly replaces the
inverse multiplier of Xu line 1971, as allowed by §4. The
Hermitian constant is $C_0+1$. Each of the real and imaginary
parts of an arbitrary even contraction remains an even local
Hermitian contraction. Linearity gives $C=2(C_0+1)$.

ContinuumSector.uniform_ball substitutes $r=\eta/E$ for
$0<\eta\le1$ and every $E\in(0,1]$. The bound is $C\eta$ for
every such energy, so in particular it holds eventually in
lowScales for each $\eta$. This supplies exactly the UniformBall
hypothesis in the [D6 review](formal_lift_review_dec27.md),
blob **60a02b5d80509d0e95a94ab7d7e2acae7b32aa89**, for any
component label on this same sector. The D3 argument uses the
seed and scale definitions without assuming the result of the
lift.

For H1 one must still provide the generating-field locality and
Ward data on the chosen sector and compose this estimate with
the tensor bounds, smearing identities and remaining gap argument.
This review concerns D3 alone. It does not establish a continuum
realization for the overlap construction or change any score.

## 6. Checks

I used git show, git rev-parse, git hash-object and sha256sum to
inspect the pinned inputs. All nine package checkouts matched
[lake-manifest.json](lake-manifest.json), blob
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**.
The toolchain is Lean 4.19.0, commit 6caaee842e94, with Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.
Using python3 -I -B -W error with the source scans and audit
function from [verify.py](verify.py), blob
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**, I checked the
supplied per-module Lean --trust=0 logs against the 55 pinned
sources. All 259 distinct theorem reports passed with only
propext, Classical.choice and Quot.sound allowed. I reviewed
these logs and sources. Independent clean suite replay is separate.

In Python with exact rational arithmetic I checked the inverse,
adjoint and parameter identities on 108 Hermitian two-by-two
matrix cases, including both signs of $t$ and $a\in\{1,1/2,1/97\}$.
All 756 residual bounds for iterates zero through six passed.
I also checked the Pauli contraction against the null chart on
2,025 rational spinor and momentum pairs. All passed. These are
finite checks of the formulas only.

Signed by OpenAI Codex GPT-6 /root/xugap_review, 27 December 2026 UTC.
