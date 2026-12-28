# Scope review of the spatial trace from positive-time samples

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional implication
[gap_of_trace_fields](FieldMatch/TraceGap.lean) 51–178, with section
variables 27–49. I inspected all 23 added modules and found no blocking
error in the implication. The [spatial review](spatial_fields_review_dec28.md) records the
inherited hypotheses. I checked the following replacements.

| Item | Git identifier |
|---|---|
| Main input | 05722ae906617775578aa4c81c2ddeda4671609b |
| Reviewed commit | d12a9a929f2145942d369f3a3b760aa312bb4600 |
| Root tree | 1bfbc486d1273797a8890db7284f62b85f872556 |
| FieldMatch tree | c607815b2d4a2667314fbfdb7afe7816dea4e0c8 |
| TraceGap.lean blob | 8455a7fca80953990d2dd67dd5f068f9ae20d4a7 |
| TraceExpansion.lean blob | 91cf1ae473eaf31a64c853c7b8abca7f010615dd |
| TracePower.lean blob | 8cb4f6e54276ece3dba2c74363b1e80f5f4a7e3b |

## Two integrated estimates

[DescendantWord](FieldMatch/DescendantWord.lean) 27–35 supplies the
angular integral of an operator-norm majorant tending to zero on
each fixed band. [CapMeasure](FieldMatch/CapMeasure.lean) 30–70
uses the measure bound at every positive tolerance and invariance
under spatial reflection. [CapErrors](FieldMatch/CapErrors.lean)
39–69 extracts a subsequence for the first row and a further one for
the second. Both rows then converge almost everywhere along the same
sequence for the given band.

[CapReadings](FieldMatch/CapReadings.lean) 29–94 uses a common starting
point for arcs, continuous tested coefficients, the two `ArcWilson`
remainders and eventual exact finite modes. On each subsequence the
vectors whose coefficient evaluations tend to zero form a closed
linear subspace of a fixed finite-dimensional space. Full support and
continuity extend membership to the open upper hemisphere. Choosing
the filter of a putative failing sequence in
[CapExtend](FieldMatch/CapExtend.lean) 71–87 proves the full limit.
[CapDisplacement](FieldMatch/CapDisplacement.lean) 41–87 recovers the
tested combined ordered residual at each upper direction. Individual
row norm limits there and uniformity up to the equator do not follow
from this argument.

The second estimate, [TraceFields](FieldMatch/TraceFields.lean) 34–50,
is required separately on sufficiently low positive bands for each smooth
diagonal. For logarithmic separation $t$, the scalar upper residual $f$
is defined to be zero outside positive time. Its integrable majorant
has integral at most $C\exp(-\delta t)$ with $\delta>0$. This extra
rate is used for shrinking neighborhoods.

## One direction for all forward samples

For a unit spatial direction $w$, [TracePower](FieldMatch/TracePower.lean)
20–32 assumes fixed $A,N,R$ with $R>0$ and a fixed set $S$ of positive
four-volume inside the open unit ball with positive time component.
For all sufficiently large $t$ and every $v$ in $S$, the holomorphic
function $F$ may depend on both. With $g$ the diagonal of the original
spatial product minus its local series and $\mathrm{radial}$ denoting
normalization to unit length, the hypothesis requires
$$
\begin{aligned}
 |F(z)|&\le A\exp(Nt) \quad (|z|<R),\\
 F(0)&=g(t),\\
 F(u)&=f(t,\mathrm{radial}(w/2+uv)) \quad (0<u<R).
\end{aligned}
$$
The boundary equality is an explicit analytic continuation input.
Neither convergence of the average nor a bound on an open half-disk
establishes it. The constants and set can depend on the fixed band,
probe and smooth vector.

The sample spacing is $\rho=\exp(-\delta t/8)$. For tolerance $\varepsilon>0$,
let $E$ denote the angular exceptional set where $|f|\ge\varepsilon$,
$\mu$ the radial probability and $B$ the four-dimensional unit ball.
[TraceVolume](FieldMatch/TraceVolume.lean) 19–63 gives, for each positive
integer $k$ with $k\rho\le 1/2$,
$$
\begin{aligned}
 \mathrm{vol}\{v\in B\mid\mathrm{radial}(w/2+k\rho v)\in E\}
 &\le (k\rho)^{-4}\mathrm{vol}(B)\mu(E)\\
 &\le \frac{C\mathrm{vol}(B)}{k^4\varepsilon}\exp(-\delta t/2).
\end{aligned}
$$
Choose an integer $n>\max(0,8N/\delta)$. The finite union for
$1\le k\le n$ eventually costs less than the volume of $S$.
[TraceSamples](FieldMatch/TraceSamples.lean) 40–61 therefore supplies one
$v$ for all $n$ samples at each such time and tolerance.
[TraceCauchy](FieldMatch/TraceCauchy.lean) 27–68 bounds the derivative
of order $n$ on the half-radius disk with constant $C_n$.
For $n\rho<R/2$, the induction in
[TraceDifference](FieldMatch/TraceDifference.lean) 29–71 yields
$$
 |g(t)|\le C_n A\exp((N-n\delta/8)t)+(2^n-1)\varepsilon .
$$
Thus the spatial diagonal tends to zero. A single direction common
to different times, vectors or probes is unnecessary.

## Smooth diagonal and probe order

[FiniteEndpoint](FieldMatch/FiniteEndpoint.lean) 31–73 combines the
exact radial segment with the two finite Wilson series and their
integrable tails. The constant limit of each integrated tail lies
in a fixed one-dimensional span. Subtracting the finite polar series
still gives a fixed finite-dimensional subspace up to a norm error
tending to zero. In [TraceDiagonal](FieldMatch/TraceDiagonal.lean)
26–59, density by energy exhaustion and complex polarization separate
bounded operators by smooth diagonals without self-adjointness.
[VectorNorm](FieldMatch/VectorNorm.lean) 29–59 then gives convergence
in the finite subspace by its dual coordinates. The conclusion in
operator norm concerns the subtracted spatial remainder on the fixed
band. [MatrixGap](FieldMatch/MatrixGap.lean) 79–128 is a separate
implication that retains `ordered_error` and vector tests.

[TraceGap](FieldMatch/TraceGap.lean) 81–96 and 150–169 take arbitrary
pairs of finite lists over covered charts. The argument calls `data`
once on the lists obtained from `stress_compact`. Both lists share
`D₀`, `K`, `cut`, `X` and `Y₁`. The finite part was already fixed.
The frame, second arc primitive and second radial word in
[TraceExpansion](FieldMatch/TraceExpansion.lean) 68–90 may depend on
the probe. [TraceProbe](FieldMatch/TraceProbe.lean) 70–98 gives the
same site and measured coefficients for the initial, transfer and
timelike statements. The terminal conclusion agrees with `SpatialGap`
and uses one positive threshold throughout the sector.

Kai Xu's 17 December 2026 source, lines 889–919, 1636–1696 and
2071–2124, distinguishes the weighted spatial expansion and the
reflected heat test. The disk hypothesis here is an additional
sufficient condition. Derivation of that continuation and of the
positive angular power for the actual subtractions remains open.
The primitive Wilson bounds and identifications, boost and tensor
data, strong graph locality, stress and current matching and magnetic
comparison are still inputs. The next test is a uniform radius and
polynomial loss on a positive-volume set for the same subtracted
matrix elements.

## Verification boundary

I used `git show`, `git diff --check`, `git cat-file --batch` and
independent `python3 -I -B -W error` checks. I compared 1,406 distinct
module sources with frozen Git blobs and reconstructed the two aggregate
imports using the parent pins in the spatial review. All 141 matching
modules lie in the `TraceGap` import closure, with 448 declared reports.
The 118 previous input records agree with `spatial1`.

All 23 new `bridge/work` sources match the reviewed commit byte for
byte. Each direct log agrees with the source theorem declarations
and axiom requests. All 63 reports, including the endpoint, list only
`propext`, `Classical.choice` and `Quot.sound`. The direct driver
specifies `lean -j2 --trust=0`. I did not run Lean. I checked the
`tracereplay1` input plan only and exclude its ongoing replay.
The earlier `tracedry1` plan differs on `TraceExpansion.lean` and
is excluded.

| Evidence | SHA-256 |
|---|---|
| Xu manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | ffdc1aa32042358c797290178d44a2627e76033e6ffc8ecce5fe598f537d8bae |
| [Matching driver](FieldMatch/verify_match.py) | a4508a05ad754a08c1a4b2ea5a8cefe7a0dd9ac6ec6b463c87c278c5c4bcfb6c |
| Matching inputs | bac400d3bbe4b92fb7d2c2412f01ca87406aa152cd8377e57dd204adad55ad94 |
| 23 direct logs, sorted compact JSON pairs of module and SHA-256 | 822fba633ac6d3d2a99d18d47b646d229927583e00d800c80e29e9d6787007d9 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
