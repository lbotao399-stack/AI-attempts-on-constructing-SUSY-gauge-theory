# Scientific scope review of the interior spin action and physical gap implication

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [physical_equator_planes](FieldMatch/TubeEquator.lean)
67–77 and the removal of every separate boundary alternative from
[gap_of_interior_fields](FieldMatch/InteriorGap.lean) 52–139.
I read the nine new Spin, 29 Tube and two Interior modules.
The result applies to the matched physical fields with the premises below.
It awards no construction credit and leaves unconditional U1 open.

| Item | Git identifier |
|---|---|
| Main input | 5c54c7ddc3f663f297e5451ba18e58b2b7d9425a |
| Reviewed commit | 078fee5d5a5a153d2c3a57f550bddc8934f1efe5 |
| Root tree | 95cf163b9f49c26a336f681453e991e199d01c2e |
| FieldMatch tree | 7224f7fa00c9389035c501ce68292fd6456ae02e |
| SpinCarry.lean | 0bee5d544a4104bb8a52da426fef008e34f09947 |
| SpinSmooth.lean | 54b9442942ba4c940ae40eed09653092ec9d5668 |
| TubeProduct.lean | f4c0b61859a1428d33d01679fb5a5bfaafeca308 |
| TubeCovariance.lean | addef2b13034bbbeca8c5a8344d17c63e9c23b9c |
| TubePlanes.lean | bd8629178a0a9a34d624f1401ef179a30c387d96 |
| TubeIdentity.lean | 8d4d0588b9d2976e58e434f724483ab1b6585458 |
| TubeClosed.lean | 5258d78473d4ad703586398043378533c92b9bdc |
| TubeEquator.lean | 0daacbfc57e71eb1df2ad21031ec3ab07bb83e4d |
| InteriorExpansion.lean | 8b87245d05d5c5d900570f83f2b2d8290d4e4621 |
| InteriorGap.lean | 6afab8511960a62c71b3015f3937ac340f7c5723 |

## Spectral cuts and spin differentiation

For the physical energy cut $P_d$, $0<d<\eta$, choose $d<b<e<\eta$.
[SpinSupport](FieldMatch/SpinSupport.lean) 32–77 uses joint continuity
on $[0,d]\times\overline B_d(0)$ containing the cut forward spectrum.
[SpinCarry](FieldMatch/SpinCarry.lean) 37–60 transfers this control by
`projection_transform` and `shared_cut` to the given action $T$.
For $g$ near the identity and each vector $x$,
$$
 P_b T(g)P_dx=T(g)P_dx.
$$
[SpinGrid](FieldMatch/SpinGrid.lean) uses the closed determinant-one
locus in matrix space. [SpinBump](FieldMatch/SpinBump.lean) and
[SpinDensity](FieldMatch/SpinDensity.lean) 30–60 localize a nonnegative
smooth bump there with Haar integral one. Strong continuity yields
a sequence of averages $u_i$ approaching $P_dx$ in norm. The single
outer band $e$ works for the entire sequence. For each bounded $X$,
$$
 \langle u_i,Xu_i\rangle\longrightarrow\langle P_dx,XP_dx\rangle .
$$

For an arc $c$ through the identity with slope $A$, left invariance
moves $T(c(s))$ onto the translated bump $f(c(s)^{-1}g)$.
Its derivative at zero is $df_g[-Ag]$. The derivative is supported
inside the original support. [SpinDominated](FieldMatch/SpinDominated.lean)
42–63 bounds the derivatives for $|s|<1$ by a constant on the compact
product of $c([-1,1])$ with the pulled back support and zero outside.
[SpinSmooth](FieldMatch/SpinSmooth.lean) 30–66 therefore keeps the
derivative in the same class of test vectors. No derivative of a sharp
cut or arbitrary Hilbert vector enters.

## The tube, operator order and covariance

A tube variable $z$ is a continuous real-linear complex-valued functional
on four-momenta $p$. The space of these functionals is complex.
On the future cone the product norm is $p_0$. Where
$\Re z(p)\le k-r\|p\|$ with $r>0$, for $\|w\|\le r/2$,
[TubeRemainder](FieldMatch/TubeRemainder.lean) 40–70 gives
$$
 |e^{z(p)+w(p)}-e^{z(p)}-w(p)e^{z(p)}|
 \le 24 e^k\|w\|^2/r^2 .
$$
The same bound holds in operator norm after spectral integration
with the support indicator. The exterior factors $P_de^{-z/2}$
in spectral calculus are entire. For real $t$ and $v_0>0$,
[TubePull](FieldMatch/TubePull.lean) 75–104 gives the ordered argument
$$
 \mathrm{tubeRay}(t,v)(p)=-e^{-t}(v_0p_0+i\,\mathbf v\cdot\mathbf p).
$$
Its damping rate is $e^{-t}v_0>0$.

[TubeSplit](FieldMatch/TubeSplit.lean) and
[TubeFields](FieldMatch/TubeFields.lean) split the middle exponential
in half and extract a fixed positive heat time $\delta$ locally from
each half. For either leg [TubeLegs](FieldMatch/TubeLegs.lean) 46–87
uses nested field cuts and the polynomial bound $A(1+E)^k$ at energy
$E$. The eventual norm increment from $n$ to any $E\in[n,n+1]$ is
bounded by $A(3n)^ke^{-\delta n}$, summable in $n$.
The fixed heat legs leave a complex differentiable product.
[TubeProduct](FieldMatch/TubeProduct.lean) 40–68 recovers the two
ordered terms of `separated_mixed` by uniqueness of the norm limit.
This step requires positive Euclidean time.

[TubePoint](FieldMatch/TubePoint.lean) and
[TubeIntertwining](FieldMatch/TubeIntertwining.lean) compare a single
field between finite-energy vectors. Both transformed vectors have
finite cuts, so one sufficiently large intermediate cut contains
all four. The exterior symbols agree on the simultaneous supports.
Moving a multiplier to the first vector conjugates its symbol.
[TubeCovariance](FieldMatch/TubeCovariance.lean) 33–75 takes the
limits, extends the free test by density and combines the two legs
by unitarity. The external vectors and their transforms still have
to lie in their prescribed bands. General boosts need not commute
with $P_d$. [spinMatch](FieldMatch/MatchWeights.lean) 33–35 supplies
a lift with matrix $(h^{-1})^{\mathsf T}$ for each $h$. Equality of
scaled translation phases gives the dual pairing. A continuous
selection of lifts is unnecessary.

## Six planes and coefficient closure

With the [source Pauli matrix](../mass_gap_formal_20261227/LocalBounds/SpinGroup.lean)
$P(v)$, the [pullback](../mass_gap_formal_20261227/LocalBounds/SpinAction.lean)
has differential $A^\dagger P(v)+P(v)A$ at the identity.
[TubePaths](FieldMatch/TubePaths.lean) realizes the traceless slope
$A=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)$ by
a determinant-one arc. For the coordinate vectors $e_i$,
[TubePlanes](FieldMatch/TubePlanes.lean) gives
$$
 \mathrm{tubeVelocity}(A,t,v)=k\,\mathrm{tubeRay}(t,v_i e_j-v_j e_i).
$$

| Plane $ij$ | $(a,b,c)$ | $k$ |
|---|---|---|
| 01 | $(0,1,1)$ | $-2i$ |
| 02 | $(0,-i,i)$ | $-2i$ |
| 03 | $(1,0,0)$ | $-2i$ |
| 12 | $(i,0,0)$ | $2$ |
| 13 | $(0,-1,1)$ | $2$ |
| 23 | $(0,i,i)$ | $2$ |

I independently evaluated the Pauli differential in Gaussian integer
arithmetic for all 96 plane and coordinate-vector pairs $(v,p)$.
Reversing the sign failed two entries on each plane.
[TubeChain](FieldMatch/TubeChain.lean) extracts $k$ by complex
linearity on the spectral side. It uses the real product rule on
the vectors and coefficients, retaining conjugate linearity in the
first vector. [TubeIdentity](FieldMatch/TubeIdentity.lean) 50–84
chooses the two derivative vectors, coefficient tangent and factor
$k^{-1}$ before $t,v$. Openness and strict bands suffice locally
at each positive-time argument.

[TubeColumns](FieldMatch/TubeColumns.lean) preserves the
[source current](../mass_gap_formal_20261227/XuGap/SiteDescent.lean)
factor $-1/(2\,F.\mathrm{cX})$ and weights
$u_i\overline{u_j}\overline{u_l}$ for a spinor $u$.
The coefficient span is closed in eight complex coordinates,
so the real derivative stays in it. The field space needs no topology.
As an independent check, columns $(1,0),(0,1),(1,1),(1,-1),(1,i),(1,2i)$
gave determinant $16i$ on the six lexicographic rows with $j\le l$.
All 36 tangents from $u'=-A^{\mathsf T}u$ lay in their span in
eight coordinates. A vector supported only on row $(0,0,1)$ lay outside the span.

[TubeFinite](FieldMatch/TubeFinite.lean) uses transitivity on unit
columns, real cubic scaling and the zero case to select finitely
many spatial rotations plus the identity. They preserve norm,
time and the cut. [TubeReadings](FieldMatch/TubeReadings.lean) 55–94
constructs each sampling functional by span induction using inverse
rotations on the two vectors. [TubeClosed](FieldMatch/TubeClosed.lean)
differentiates equality on the open positive-time half-space.
Finiteness concerns the list of rotations. The space of smooth
test functionals can be infinite-dimensional. The identity entry
recovers the original diagonal probe.

## Boundary discharge and outstanding hypotheses

The parent FieldMatch tree equals the one merged in #1338,
`95b7bb2f320db742d8aaf0f6f2e082ddce720da6`. I compared the
definitions bytewise after renaming and deleting the five lines
of the boundary disjunction. [InteriorExpansion](FieldMatch/InteriorExpansion.lean)
59–109 preserves every other clause. `interior_trace` proves
the fourth branch `equator_planes` from the existing hypotheses.
The entire [gap declaration](FieldMatch/InteriorGap.lean) including
its section variables equals [TraceGap](FieldMatch/TraceGap.lean)
after changing the theorem name and the two expansion names.
The conclusion keeps one positive gap for both spectral descriptions,
with vacuum range below the gap and the same invariant mass bound.
One common tuple of data is chosen after both finite probe lists.

[TraceProbe](FieldMatch/TraceProbe.lean) 85–96 supplies the actual
[boundary trace](edge_review_dec28.md) by strong graph locality
and the matched fields on `compactSite`, restoring the scalar vacuum
term in both orders as in Kai Xu v2, lines 860–873.
[TraceExpansion](FieldMatch/TraceExpansion.lean) 123–155 uses both
radial readings and the segment identity to secure finite terms
on an interval. [EdgeError](FieldMatch/EdgeError.lean) 47–82 uses
the [six-plane argument](cone_review_dec28.md), angular estimates,
finite modes and nested compression of both terms to obtain the
spatial error in norm.

The physical theory, magnetic comparison, pair and frame data,
graded labels, charge and stress laws, locality, cyclicity, spin
matching, scalar invariance, angular and arc Wilson estimates,
finite modes, radial readings and tensor and point expansions
remain inputs. Xu v2, lines 1636–1654, 1669–1684 and 1706–1722,
distinguishes short-distance regularity from the field and Ward
assumptions. The proof establishes neither the common weighted
power estimate for all words nor a realization of these inputs.

## Verification

I matched 1,556 distinct [frozen sources](spatial_fields_review_dec28.md)
and two reconstructed aggregate imports. All 291 matching modules
and 959 reports lie in the import closure of `InteriorGap`.
I checked the previous logs, source hashes and audits for
`fixedclean1/union` with 1,267 modules and 6,219 reports and for
`edgereplay` with 251 modules and 802 reports. All 251 inputs persist
unchanged. The 40 new modules contribute 157 reports, each listing
`propext`, `Classical.choice` and `Quot.sound`.

Two direct scratch logs predated the unused section variable fixes.
I recompiled the pinned `SpinDensity` and `SpinDominated` serially
with Lean 4.19.0 `-j1 --trust=0` on staged imports in a fresh directory.
They emitted just the five expected reports. The digest
below combines these with the other 38 direct logs. The author
separately supervises the full matching replay.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | dee096a932d1b4c094f1d1f34d2fd59d36de6fa71f69216be2a745fadf4a62f0 |
| [Matching driver](FieldMatch/verify_match.py) | aaa1c924a2a304cda1fb61c23c972896f38abd9586d9ffacadfe21098745296e |
| Matching inputs | a25487249d60f6ea229099f9f9809090f2aff9df8fe8b2a66eede2c5fd0f2b13 |
| 40 logs, sorted compact JSON pairs of module and SHA-256 | 20d8119a8765cebd6fe0c0db664bbf5792d8df999a87a3944d5614af8222df95 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
