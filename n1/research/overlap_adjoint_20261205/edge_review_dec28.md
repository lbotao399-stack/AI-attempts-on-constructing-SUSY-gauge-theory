# Scientific scope review of the spacelike boundary of the mixed product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for [edge_probe](FieldMatch/EdgeProbes.lean) 46–69
and its use through [trace_probe](FieldMatch/TraceProbe.lean) 85–96 in
[gap_of_trace_fields](FieldMatch/TraceGap.lean). I reviewed all 27
Edge modules and the three Trace edits. With the matched continuum
fields and locality specified below, for each band $d>0$, real $t$
and spatial unit vector $w$, the following limit is in operator norm.
Here $x$ is the canonical family `compactSite`.
$$
 \lim_{\substack{u\to w\\u_0>0}}
 \mathrm{cap\_product}(d,t,u)=\mathrm{inwardU}(x,d,t).
$$
The left side uses positive Euclidean time throughout the approach.
There is no evaluation of the intermediate spectral limit at zero
time. This discharges the scalar trace in the new `equator_planes`
alternative to the earlier [six-plane argument](cone_review_dec28.md).

| Item | Git identifier |
|---|---|
| Main input | 56ac28d2bede29a7f9fa898d5d4057b89634d481 |
| Reviewed commit | df98470f6730ed87a339ef968d4c66b1864df4a4 |
| Root tree | effc7c7ab60bacbf89241acb39aa21c6fa6fa41f |
| FieldMatch tree | 95b7bb2f320db742d8aaf0f6f2e082ddce720da6 |
| EdgeAxis.lean | 2e077720395aaf77ffb1d4ff54a85a106c7d2cc2 |
| EdgeDisk.lean | e54161d83a3cfa4bd74117772816105921cbf562 |
| EdgeSpacelike.lean | 91fcf5f813829daa071bbfa24f3559347b60b1fa |
| EdgeEquator.lean | ddecdeb0a1745b2040856cda87e98592bcf7ce12 |
| EdgeProbes.lean | 80ae4b7a463b6f66f86704261cf3c988a216d5ae |
| EdgeAction.lean | 3f1ef9dd4a540a613e1048b6aab4a13287000fad |
| EdgeError.lean | ed459f12c041441f45572f39ee22d4e0520ef8ae |
| TraceExpansion.lean | 6f581fb97896a1fda4ed89f46cd0358cd4e4b444 |
| TraceProbe.lean | 718052c367b280cda6f28cc8191fc73d4aa906b6 |
| TraceGap.lean | 69d469a0c1fb6039f1264aa8efea9f86b2b5388d |

## Locality, domains and the imaginary axis

Kai Xu, *The Chiral Ring and the Mass Gap in Four-Dimensional Super
Yang–Mills Theory*, v2, lines 1706–1759, specifies positive energy,
polynomial field bounds, affiliation, smearing and separated products.
The proof here uses strong graded locality of the four bounded
coordinates of each closed graph on compact tests
([Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean)
2002–2004 and 4558–4563). [TimeLine](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/TimeLine.lean)
99–122 and [LineLocal](../mass_gap_formal_20261227/PhysicalFields/LocalBounds/LineLocal.lean)
52–62 transfer this to actual time smears. Core commutation by
itself would need a separate justification for that hypothesis.

For Hamiltonian $H$, spectral cut $P_d$ and a fixed smeared operator
$Y$ preserving the smooth domain, [EdgeColumns](FieldMatch/EdgeColumns.lean)
29–80 passes from $P_nYP_d$ to the column $YP_d$ by strong convergence
and uniform boundedness. Applying the cut energy generator twice gives
bounded $HYP_d$ and $H^2YP_d$. These bounds can depend on the smear.
With $A=YP_d$ and $\Re z,\Re w\ge0$,
[EdgeRemainder](FieldMatch/EdgeRemainder.lean) and
[EdgeDerivative](FieldMatch/EdgeDerivative.lean) give
$$
 \|e^{-wH}A-e^{-zH}A+(w-z)e^{-zH}HA\|
 \le 3|w-z|^2\|H^2 A\| .
$$
This proves one-sided complex differentiability up to the axis in
norm. For the other smear $X$, [EdgeOrder](FieldMatch/EdgeOrder.lean)
uses the row $(X^\dagger P_d)^*$ against this column. On the left
half-plane the order is reversed at $-z$ with
$e^{-zHP_d}$ on **both** ends, each bounded by $e^{rd}$ on $|z|\le r$
by [EdgeEnds](FieldMatch/EdgeEnds.lean).

At imaginary time $z=i\tau$, [heat_shared](FieldMatch/HeatMatch.lean) 35–48 and
[EdgeAxis](FieldMatch/EdgeAxis.lean) 35–108 identify
$U=e^{-i\tau H}$ with `m.U` at time $\tau$. The translated operator is
$U^{-1}XU$. Commutation with $Y$ on the common domain gives
$$
 P_d X U Y P_d=P_d U Y U^{-1}X U P_d .
$$
The scalar is even. The sign is positive in both mixed orders.
[EdgePaste](FieldMatch/EdgePaste.lean) identifies the two derivatives
by the common slope along the imaginary axis. Agreement on
$|\tau|<2r$ gives a holomorphic function on a neighborhood of the
closed disk of radius $r$.

## Uniformity at the two ends of the diameter

Let $K(1+i)^k,L(1+i)^l$ bound the two compressed fields at cut $i$,
uniformly in smear and position. For $a=\Re z\ge0$ let $F_i(z)$ be
the ordered product with intermediate cut $i$ and exterior cut $d$.
[EdgeStage](FieldMatch/EdgeStage.lean) proves its strong limit $F(z)$.
For integers $i\ge\max(1,d)$, put $m=k+l$ and $n=m+2$.
[EdgeStep](FieldMatch/EdgeStep.lean) and
[EdgeTelescope](FieldMatch/EdgeTelescope.lean) give
$$
 a^n\|F_{i+1}-F_i\|
 \le KL(i+2)^m a^n e^{-ai}
 \le KL3^m n!\,i^{-2}
 \le 2KL3^m n!\left(\frac1i-\frac1{i+1}\right).
$$
Passing to the strong limit on each vector before taking the norm
gives $a^n\|F-F_i\|\le 2KL3^m n!/i$. At $a=0$ this alone gives
no control. [EdgeUniform](FieldMatch/EdgeUniform.lean) first fixes $i$,
then uses common single-field norm limits at $i$ to compare the
two smear families uniformly after weighting. The reversed estimate
costs at most an additional $e^{2rd}$.

[EdgeWeight](FieldMatch/EdgeWeight.lean) and [EdgeDisk](FieldMatch/EdgeDisk.lean)
multiply the **difference of the two glued products** by $(z^2+r^2)^n$.
On the circle and on the real diameter respectively,
$$
 |z^2+r^2|^n=|z(z+\bar z)|^n=(2r|\Re z|)^n,\qquad
 |s^2+r^2|^n\ge r^{2n}.
$$
The maximum norm principle now gives unweighted uniform convergence
of the difference for real $|s|\le r$. Division only uses $r^{2n}>0$.

## Moving insertions and existence of the limits

[EdgeSites](FieldMatch/EdgeSites.lean) uses contraction of the translated
orbit and its norm continuity at fixed cut. A scalar offset $v$ adds
$vP_i$ to the cut and changes the cost to `A.cost` plus $|v|$.
For limiting spacelike points $x,y$, [EdgeLocal](FieldMatch/EdgeLocal.lean)
and [EdgeSpacelike](FieldMatch/EdgeSpacelike.lean) use
$$
 r=\frac{\|\mathbf x-\mathbf y\|-|x_0-y_0|}{16}>0 .
$$
Eventually the two radius-$4r$ diamonds are spacelike for the moving
positions. They contain the smeared supports throughout the time shift
$|\tau|<2r$.

[EdgeFields](FieldMatch/EdgeFields.lean) first proves the zero-time
sequence Cauchy by comparing two independent smear indices.
[EdgeLimits](FieldMatch/EdgeLimits.lean) fixes one sufficiently late
reference smear and uses continuity of just that product at zero.
This gives joint convergence in changing positions, time and smear.
[EdgePositive](FieldMatch/EdgePositive.lean) identifies the inner limit
at each fixed $a>0$ by the cut estimate with cost $2KL3^m n!/a^n$.
The product-filter argument then removes the inner smear limit. No
uniform bound on this last cost near zero is used. Both `limUnder`
values have convergence proofs.

To test the missing-locality case, take an orthonormal energy basis
with $H|j\rangle=j|j\rangle$, $X_j=|0\rangle\langle j|$,
$Y_j=|j\rangle\langle0|$, $j\ge1$. Both single-field cuts vanish
eventually at any fixed band. Yet
$$
 X_j e^{-H/j}Y_j=e^{-1}|0\rangle\langle0|,\qquad
 X_jY_j=|0\rangle\langle0|,\qquad
 Y_jX_j=|j\rangle\langle j|.
$$
These operators fail the commutation test already at zero. Fixed-band
single-field convergence alone would leave a genuine gap here.

## Physical identification and remaining inputs

For positive time $a$ and spatial displacement $\mathbf b$,
[EdgePositions](FieldMatch/EdgePositions.lean) and
[EdgeMidpoint](FieldMatch/EdgeMidpoint.lean) use spatial shifts
$-\mathbf b/2$ on both exterior legs and $+\mathbf b/2$ twice in
the middle. The middle phase has displacement $\mathbf b$ and
decay $e^{-aH}$. Exterior lifts $e^{aHP_d/2}$ tend to the identity
in norm. [EdgeMixed](FieldMatch/EdgeMixed.lean) expands the quadratic
difference with both cross terms and no factor of two.
[UpperSphere](FieldMatch/UpperSphere.lean) 44–53 gives
$\mathbf b=-e^{-t}\mathbf w$ at the equator. Thus the first insertion
is at $+e^{-t}w/2$ and the second at $-e^{-t}w/2$.

[GeneratedProbes](FieldMatch/GeneratedProbes.lean) 42–71,
[GradedLabels](FieldMatch/GradedLabels.lean) 34–43 and
[band_match](FieldMatch/CutPowers.lean) 46–52 compare single fields
through compact tests. [EdgeProbes](FieldMatch/EdgeProbes.lean)
uses the common physical generators, spin and charge laws, cap lift,
scalar and unit identifications, parity, test splitting and these
labels. With vacuum value $v$, the scalar label represents
$\sigma=S-v$. [EdgeEquator](FieldMatch/EdgeEquator.lean) restores
$v\mathbf1$ in each scalar slot. The result agrees with Xu v2, lines 860–873,
$$
 a_\mu(x)\sigma(y)+\sigma(x)a_\mu(y)+v(a_\mu(x)+a_\mu(y))
 =a_\mu(x)S(y)+S(x)a_\mu(y).
$$

[EdgeNested](FieldMatch/EdgeNested.lean) proves compression at every
positive-time stage, then at the boundary using $w+s e_0$ with time
unit vector $e_0$. [EdgeAction](FieldMatch/EdgeAction.lean) still
requires for each smooth vector and each $\eta>d$ a **single**
$e\in[d,\eta)$ and continuous probes on this band approaching the
cut diagonal pointwise. Each probe must admit the interior six-plane
action. [TraceExpansion](FieldMatch/TraceExpansion.lean) 123–153 obtains
`finite_terms` throughout such an interval from both radial readings
and the segment identity. [EdgeError](FieldMatch/EdgeError.lean)
then applies the cone argument and nested compression. The other
four alternatives remain available. The auxiliary `trace_site`
receives `edge_trace` explicitly. Its caller proves it from the
canonical fields before using any expansion data.

Construction of the required local theory, the plane action or an
alternative, angular Wilson bounds, finite modes, radial identities
and the [other field inputs](trace_review_dec28.md) remain open.
At separation $e^{-t}$ the disk radius here is $e^{-t}/16$.
This result gives neither Xu's common weighted power estimate
(lines 1636–1654) nor unconditional U1.

## Evidence

I checked `git show`, `git diff --check`, `git cat-file --batch` and
isolated Python comparisons at the [frozen inputs](spatial_fields_review_dec28.md).
I matched 1,516 distinct sources and reconstructed two aggregate imports.
All 251 matching modules with 802 reports are reachable from `TraceGap`.
I checked the `fixedclean1/union` and `conereplay1` logs against their
audits, 1,267 modules with 6,219 reports and 224 with 704 respectively.
All 30 changed direct sources match the commit. Their 98 new and
three revised reports list only `propext`, `Classical.choice` and
`Quot.sound`. The separate matching replay belongs to the author.

Independent exact checks covered 1,230 rational circle weights, 4,200
telescoping inequalities and four-state Laurent polynomial tests of
24 axis identities, 48 mixed products and 120 nested cuts. Reversing
an exterior time sign, reversing the spatial sign or dropping the
vacuum offset each failed a negative control.

In separate scratch space I ran `lean -j2 --trust=0` against staged
imports. The proof `XuGap.EnergyUnits.heat_edge_audit_df98470f`
for canonical `compactSite` used just the three axioms above.
For arbitrary filters with $t_i\to t$ finite, $u_i\to w$ through
positive time and eventually $e_i\ge d>0$, it proves
$$
 P_d\,\mathrm{cap\_product}(e_i,t_i,u_i)P_d
 \longrightarrow \mathrm{inwardU}(x,d,t).
$$
The test uses $e^{t-t_i}u_i\to w$ and exact compression. It makes
no claim about norm convergence with varying uncompressed bands.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | ab22d24643a2ed9cdbb95713a8848e8acfa93afa2ebaec78ad0dc54c703f5f00 |
| [Matching driver](FieldMatch/verify_match.py) | c9fcfbe1635c39698b1de021838f4b82f4fede6768c5bd84e8c01735561c600a |
| Matching inputs | e5fb3bffae055a3912ae2ba72ef8fdeacc967c161b835bc4d0e067225084ef1b |
| 30 direct logs, sorted compact JSON pairs of module and SHA-256 | c8646271ef9cb903332afe6fece15e0cf79097b2dc3ea1d9253687a2d3e24b21 |
| Scratch Lean source | 722ee83e7b0c201cabdf245b81e50b14f1e14f4686d01dd232d339710f72bb5c |
| Scratch Lean report | c1c06c75a825858cacfb3d3a98d15d97a09492db25d858a0e31500fc2a0a4980 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
