# Review of growth recovery for the reflected spatial pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family internal AI reviewer.

**Scope ACCEPT** for the conditional [short_control and short_error](FieldMatch/ShortControl.lean)
and their use in [gap_of_trace_fields](FieldMatch/TraceGap.lean).
I reviewed eleven Short modules and three Trace changes against Kai Xu,
*The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang–Mills
Theory*, v2, lines 1636–1655 and Appendix D.6, lines 2071–2098.
The crude growth premise in lines 2075–2078 is now derived for this
combined spatial pair with its finite local subtraction.

| Item | Git identifier |
|---|---|
| Main input | 74a3287acb19cdffa68d7cba26bc4296e0b8ca8b |
| Reviewed commit | e8a6f295ae9bc2a7ce0913b5184a162bb84a4d77 |
| Root tree | 0c7032070ac3c345cea02b4ec0d1b9ba95906596 |
| FieldMatch tree | 9efb411a8b224f9ff0008dd97ec6e21470c5d360 |
| ShortControl.lean | 6b44d06c137be314c83cc2991eed586cb9ebb205 |
| ShortGrowth.lean | db39bd4e06a572d552b8b283758cbc56ff1cef20 |
| ShortVacuum.lean | 30de3cc1692fa5b845c642438ae2705811b311fa |
| ShortSpan.lean | 7cb2a4fbd545f4c8aa2126d32c9b43f8a9e4e4c4 |
| TraceGap.lean | cecf9b4f89a2dc6a03bcb2e20f20273028693c3c |

## Separation and scaling

For $r=e^{-t}\in(0,1]$, [ShortWindow](FieldMatch/ShortWindow.lean) 26–92
places the two sites at $\pm rw/2$ along a spatial unit vector $w$.
Diamonds of radius $r/3$ are spacelike separated since $2r/3<r$.
For fixed $r$ and sufficiently large mollifier index $j$, the
mollifier time $v'$ and scaled time $u$ satisfy
$$
 |ru+v'|\le r|u|+|v'|
 <r/4+r/16=5r/16<r/3.
$$
For Hamiltonian $H$, energy $e>0$ in units $rH$ corresponds to physical
cut $e/r$. A point field of order $m$ and cost $C$ obeys
$$
 r^m C(1+e/r)^m=C(r+e)^m\le C(1+e)^m.
$$
[ShortGrowth](FieldMatch/ShortGrowth.lean) 20–66 applies
[products](OperatorTransfer/VaryingProducts.lean) jointly to all
admissible $(r,j)$. The mollifier tail may depend on $r$. The product
constants are uniform. Taking $e=rK$ for $K\ge1$,
[ShortPrice](FieldMatch/ShortPrice.lean) 53–80 passes the norm bound
through the limit in $j$ at fixed separation. For energy projection
$P_K$, ordered factors $A_+,B_-$ of orders $m_+,m_-$ and product
constants $C,n$, the result is
$$
 \|P_K A_+B_-P_K\|\le C\,2^n r^{-(m_++m_-)}K^n.
$$
For scalar $S$ of vacuum value $v$ and odd current component $a_n$,
[ShortInward](FieldMatch/ShortInward.lean) 31–87 restores
$v a_{n,+}$ and $v a_{n,-}$ to centered slots 4 and 5. The restored sum is
$X=a_{n,+}S_-+S_+a_{n,-}$ with order preserved.

## Fixed fields separate before growth is recovered

For a fixed odd radius-zero point field with blocks $V(K)$,
[ShortVacuum](FieldMatch/ShortVacuum.lean) 22–54 obtains
$\|V(K)\|\le C2^m K^m$ directly from the point order.
If $V(K)\Omega=0$ on the vacuum $\Omega$ for every $K\ge1$, the
constant family $R(t,K)=V(K)$ has growth exponent zero and identically
zero damped vector. With decay exponent $2$, target exponent $1$ and
extra power $5>4(0+1)$, the earlier
[heat_power](FieldMatch/HeatPower.lean) gives eventually
$$
 \|V(K)\|\le 2e^{-t} K^{m+5}.
$$
Compression with $K=\max(1,d)$ and uniqueness of the constant limit give
$V(d)=0$ for every $d>0$. This uses the measurement input from
`heat_measured_net`, independently of growth for the varying remainder
and of any gap conclusion.

Write $X(t,K)$ and $Y(t,K)$ for the blocks of the restored sum and
its polar subtraction. [ShortControl](FieldMatch/ShortControl.lean) 32–43
allows a single damped remainder vector at each sufficiently small
$r$ matching all cuts $K\ge1$, with norm bounded by $B r^p$ for
$B\ge0,p>0$. Alternatively the [previous two real comparisons](reflected_review_dec28.md)
and degree inequalities give that bound. Compatibility comes from
the fields first. Given $\|X(t,K)\|\le C r^{-N}K^n$ with $N\ge0$,
[ShortDamping](FieldMatch/ShortDamping.lean) 23–65 gives at fixed $K$
$$
 \|r^{N+1}Y(t,K)\Omega\|
 \le C r K^n\|\Omega\|+ e^K B r^{N+1+p}\longrightarrow0.
$$
The inverse heat estimate uses $e^{K\sqrt r}\le e^K$ only at fixed $K$.

[ShortPolar](FieldMatch/ShortPolar.lean) 33–62 takes the finite span
of the two rows as functions on **all** $K\ge1$. Equality in this image
accounts for all linear relations among the compressed fields. Every
element has a fixed odd point representative. In
[ShortSpan](FieldMatch/ShortSpan.lean) 22–47 and 63–90, the dual
subspace of functionals tending to zero on $r^{N+1}Y$ contains all
fixed-cut vacuum matrix elements. By the fixed-field argument its
annihilator is zero. Finite dimension gives the entire dual.
[ShortBasis](FieldMatch/ShortBasis.lean) 25–71 therefore bounds each
basis coordinate of $Y$ eventually by $r^{-(N+1)}$. The finitely
many point bounds give one polynomial estimate uniform over $K\ge1$.
No estimate on redundant coefficients or injectivity of abstract
labels is required.

[ShortResidual](FieldMatch/ShortResidual.lean) 33–64 now supplies growth
for $X-Y$. Only then does `short_control` invoke `heat_ope`.
For $0<\delta<p$ and a suitable integer $b$, the eventual bound is
$2r^\delta K^b$ on each $K\ge1$, with norm at most
$2(1+4\cdot2^b)r^\delta$ after weighting on both sides by
$(1+H)^{-(b+1)}$.

## Endpoint and diagnostic scope

[TraceExpansion](FieldMatch/TraceExpansion.lean) 87–101 permits the
disk trace or `shortTest`. [TraceProbe](FieldMatch/TraceProbe.lean) 85–92
discharges `reflect` with `short_error`. The two finite requests and
single sector threshold in [TraceGap](FieldMatch/TraceGap.lean) are
unchanged. The [trace review](trace_review_dec28.md) still applies.

Under the [diagnostic rubric](../mass_gap_h1_u1_progress_20261228/rubric.json),
this advances H1.B1, B2 and E4 by removing the separate growth premise
on the combined odd spatial ray. The reflected rate, angular primitives
and finite modes, both oriented radial words and the `inwardM` and
`inwardN` identifications still need suppliers. Matching, cyclicity and
all sixteen graph projection relations remain inputs. I find no new
atom closed, including B3, C2 or D5. U1.U13 still needs the actual
microscopic multiplet and remainder estimates. U18 and U19 remain open.
The diagnostic verifier returned H1 74 and U1 51, both terminal flags
false. I recommend no grade change and changed no ledger.

## Evidence

I checked the Git diff, import closure, manifests and logs. I compared
1,446 distinct sources with the frozen Git blobs and reconstructed two
aggregate imports using the [spatial review](spatial_fields_review_dec28.md)
pins. All 181 matching modules are reachable from `TraceGap`.
I checked the prior `heatreplay1` reports, of which 547 from 167
unchanged modules carry forward. The 14 changed direct sources match
the commit byte for byte. Their 34 new and three revised theorem
declarations match the direct axiom reports, each listing only
`propext`, `Classical.choice` and `Quot.sound`. I checked the
`shortreplay1` input plan. I did not rerun Lean and exclude the
ongoing extension replay from this decision.

| Evidence | SHA-256 |
|---|---|
| Xu v2 manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| [Manifest](FieldMatch/Sources.sha256) | 622f5e4aa8751794412be930bf9b5ed4e874d80fcce2f1743d4d7d013271d9d0 |
| [Matching driver](FieldMatch/verify_match.py) | d203c12faa4d954c9268e5633c06796ffc77d90b15ce5cb14b56ca0cc1241944 |
| Matching inputs | 7fb8b663371f62ab92b3a8fc69432cd89c4845b30116671f2a127be43e0dd199 |
| 14 direct logs, sorted compact JSON pairs of module and SHA-256 | 4cb093d52fd801a448b2881e569d6b9f899c40a36ba5a665b134a13c54c13ca2 |

Signed by OpenAI Codex GPT-6 `/root/heat_audit`, distinct same-family
internal AI reviewer under Li Botao, 28 December 2026 UTC.
