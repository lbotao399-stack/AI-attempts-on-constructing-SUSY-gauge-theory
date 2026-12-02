# Current-normalized heavy-halo continuation at the prescribed coupling

Human operator: Li Botao. Research and internal reviews: OpenAI ChatGPT,
GPT-6 Astra Pro, with the distinct instances attributed below. Task
`cliff40-16`, Issue #150, Wilson–Majorana B08.3.3, existing PR #292.
Scientific input is PR #292 at
`2c176c5f0366f673052eabea30a6cc0397d39f59`; current main instructions were
read at `496b64b7c802cf87e13431a8b22630ea45a352a2`. The November donor
and current-source commits are pinned by the module source manifests.

The requested score increase is not established. The canonical score
remains `1012/25 = 40.48`, on unchanged map 1.5.0. This packet advances
the heavy-halo comparison in the original current normalization, but
does not prove the complete interacting inequality

\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36).
\]

## What is proved in the actual current norm

The [spatial-current proof](geometry/current_spatial_halo.md) works at
the existing potential-centered reflection cut, for every complex
combination of the complete electric and magnetic currents. It retains
all four output spinors, every occupation, the original signed
partition, all coherent terms, and both thermal arcs.

There are exactly 1680 same-cut spatial plaquettes within six spatial
links of a fixed vertex. The squared adjoint chord is exactly
`4[1-(tr(U_p)/2)^2]` and is at most `8[1-tr(U_p)/2]`. Consequently the
quadratic form of the same-cut spatial part of the smooth repair,
divided by the original complete squared current norm, is bounded by

\[
12096000\left(1-\frac1{\sqrt3}\right)
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536
             +\frac{521}{2}\log(4\log N)}{12\log N}
\longrightarrow0.
\]

The proof also bounds the current-weighted fraction of configurations
near a bad spatial halo, with the original adjoint threshold `1/120`.
Summing the distance layers exactly gives a vanishing bound for every
bounded complete multiplier with a fixed exponential decay away from
that halo, without a logarithmic loss from choosing a radius.

These statements concern the specified cut. Spatial-orientation
plaquettes at other times in a four-dimensional halo, temporal
plaquettes, and changed fermionic source rows are additional terms.
The displayed constants do not prove a small relative error on the
finite prefix of admitted periods.

## Full-source repair, including every contact

The [complete-source proof](source_repair/complete_source_repair.md)
uses the full November Wilson commutator expansion. Its thirty units
of commutator coefficient give the exact Young bound with coefficient
900. The resulting smooth positive curvature repair has a uniform
squared gap `1-sqrt(3)/2` at mass `-1/2`, for every original gauge
background. A smooth threshold version vanishes on sufficiently small
local curvature and retains a strictly positive uniform gap. No
physical field or mode is removed.

The new generating-polynomial identity reconstructs **every source
degree**. Its cubic insertion paired with a current retains all three
vacuum pairings, all six two-source contacts, and the complete
four-source remainder. Its differentiated version retains the
original density derivative, all source and repair derivatives, and
every contact. The proof is an identity of undivided cofactors and
continues through every Pfaffian zero.

The [long-arc calculation](source_repair/smooth_repair_long_arc.md)
checks the required relative scale on actual periodic SU(2) flux
backgrounds. The full smooth repair matrix tends to zero in operator
norm, while its retained complete current cofactor is strictly larger
than one half of the original cofactor norm at `t=N/3`. Both
antiperiodic images and the full charged-color Pfaffian remain. This
rules out inferring the required long-distance comparison from a
small repair-matrix norm. It is a fixed-background statement, not an
estimate of integrated prevalence. The threshold-supported repair
eventually vanishes on these backgrounds and is not ruled out by
that calculation.

## Complete electric connection and time placement

The [canonical-factor calculation](connection/canonical_electric_metric_connection.md)
credits the already proved complete electric-source identity and
scalar Wilson-weight cancellation. Its new explicit canonical frame
gives connection norm at most **8** for the actual two-incident
derivative at mass `-1/2`, with weighted number and pairing trace
bounds **16** and **32**, and the exact curvature bound **288**.
Every cubic term remains in the full source. Simultaneous frame
change preserves both thermal arcs, but an endpoint unitary inside a
source does not automatically become a multiplier on the propagated
current.

The [temporal-cut calculation](geometry/temporal_cut_comparison.md)
re-centers the cut while preserving total propagation. The resulting
bound includes the exact ratio of the two shifted current norms to
the original norm. A complete positive auxiliary example satisfies
the existing source-energy budgets while that ratio grows
exponentially. It tests the sufficiency of those hypotheses and does
not replace the Wilson theory.

## Remaining acceptance estimate

The threshold repair must be carried through the **original complete
source map** and compared to the **original propagated current**.
This requires its full fermionic row weights, temporal dependence,
all repair contacts, differentiated density and cubic terms, in their
actual ordered positions. The same-cut scalar halo estimate and the
bounded canonical connection do not provide that comparison by
themselves. The signed Ward numerator remains open, and no criterion,
ledger, assessment, weight, or ownership record changes.

## Exact reproduction and distinct reviews

From this directory:

```sh
python3 -I -B geometry/verify_current_spatial_halo.py
python3 -I -B source_repair/verify_complete_source_repair.py
python3 -I -B connection/verify_canonical_electric_connection.py
python3 -I -B connection/verify_temporal_cut_review.py
```

The first program checks exact spatial counting, all geometric moment
sums and constants. Its optional
`--source-cache PATH` validates the five immutable input files under
their `key` basenames in
[its manifest](geometry/source_manifest.json). The recorded author,
reviewer and coordinator source audits used the complete cache.

The second program requires SymPy. It verifies eleven complete
Berezin fixtures through degree six, including singular matrices,
complex skew matrices with Hermitian inverse coefficients but plain
transpose contacts, and simultaneous density, repair and source
derivatives. It also checks the exact periodic-flux corner, the
partial fraction and its derivative, and both thermal images in a
rational full-spinor fixture with `N=1080` and `exp(E_v)=9/4`.

The third program requires SymPy and verifies 53 exact full-Fock
identities, with nonreal pairing, a noncommuting number tangent,
every canonical row and both coherent orders. The fourth requires
SymPy and checks eleven exact temporal-cut identities, including a
noncommuting multiplier and both inverse-source forms. These finite programs
support the written analytic arguments; none evaluates the original
interacting gauge integral or constitutes formal proof-assistant
certification.

The module manifests, execution receipts, separately attributed
internal reviews, and the [coordinator review](coordinator_review.md)
pin the scientific files and state exactly what was checked. The
publication validation records the bounded path scope, preservation
of the parent tree, index regeneration, and unchanged scoring inputs.
