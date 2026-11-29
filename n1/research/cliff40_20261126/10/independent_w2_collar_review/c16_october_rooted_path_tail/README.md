# C16 rooted weighted tail for the native October coarse-path noise

Scope: deterministic norm implication and exact finite controls. Not a signed
terminal measure or Ward-equivalence proof; no physical scale closure.

## Source pins

- W5 at `1393f147044ca7e3357b55e805cbdd4beca172c6`:
  `n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md`
  Git blob `af77280d8d0ade43317527efff910db81137d688`, Eqs. (16),
  (32)–(33), complete decorated tree cost, connected support, and exact
  root payment for interior path sites. W1 source uses the literal
  normalized October coarse kernel.
- #186 at `705cce231f082a0d9633839285ffb7b9cab2211a`:
  `n1/research/stage45_october_stationary_20261128/october_tagged_one_copy.md`,
  blob `d24ecbcac258f7a017a66e9e7431e8170f2527f6`, paragraphs at lines 42, 46,
  75, 79. They supply connected rooted support-cardinality weighting,
  fixed collar inflation and positive spare exponent on admitted real
  centers at the bare conditional step; they do not prove all-depth margins.
- Original October source: `yang-mills-group/YM` commit
  `b379615f559643d30b49fb2e05e1efb83d755fc8`, file
  `submissions/openai-20261028/submission/YM/RG/Block.lean`,
  blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`, lines 52–73 and
  111–136. Conditioned on full tags, independent normalized coarse Haar
  noise has an adjoint first moment a(t)I with t=κβ. For a simple shortest
  path of length l its first moment is a(t)^l times the original tag
  prediction transport, including the fixed AP seam sign. Native separate
  bond tags can be summed before shared endpoint site tags; shared site
  tags must not be factorized. Radial SU(2) integration by parts gives
  a(t)=1−4 E[u]/t, u=tr/2. The even Haar recurrence
  μ_(2j+2)/μ_(2j)=(2j+1)/(2j+4) makes a(t) a weighted average of
  j/(j+2), hence 0≤a(t)<1 and |1−a(t)^l|≤4l/t.

## One-level bound and rooting

Write L for the entire declared cost of a decorated tree:
sum of all vertex Steiner lengths plus all inserted tree-edge distances.
The connected support keeps path vertices or an explicitly charged
collar. For a marked shortest path with both endpoints already connected
by this tree, l≤L by following the tree path (regardless of root).
If the path is an additional marker joining disconnected supports, add its
cost to L before using the bound. In the support-cardinality norm, a simple
path whose vertices are all declared has l≤|Y|−1. If a new tag-evaluation
collar is needed, expand the declared set first: if |Y'|≤J|Y| and at most
B_J old root candidates map to an expanded root, reserve b'<b/J and pay
B_J. Do not silently reuse the old support of a new dependence.

Let α be the input tree exponent, κ the output October cover exponent,
δ=α−κ>0 and α₀=κ+δ/2. Apply W5 Eq. (32) at α₀, so the interior-root
lattice sum is S(δ/2)=[(1+exp(−δ/2))/(1−exp(−δ/2))]^4. For l≥R
(or for L≥R), with l≤L,
    l exp[−(α−α₀)L] ≤ (4/(eδ)) exp(−δR/4).
This follows by splitting the residual exponential and maximizing
x exp(−δ x/4) over x≥0. Thus the truncated correction is at most
    A g² · (4/(eδ)) · e^κ · S(δ/2) · exp(−δR/4),
where A contains the actual rooted input/Mayer geometric factor and the
fixed κβ-to-g² normalization. Existing root summability still applies;
there is no new volume factor. At bare fixed depth the #186 cardinality
norm gives the analogous bound after actual support padding. Products of
k marked first-moment factors pay kL for fixed k; growing k needs a separately
charged degree budget. This proof is about an absolute majorant and does
not say that replacing tags by independent edge averages is exact.

Shortestness/simple edges are substantive. A simple perimeter detour
around an n×n square can join distance-one endpoints in 4n−1 steps.
Repeated traversals of a single plaquette have 4 vertices yet 4r edge
occurrences. A disconnected file of endpoint coordinates or mere diameter
does not carry occurrence cost. Correlated same-edge noise products cannot
be replaced by a(t) per occurrence.

## Exact receipt condition for all depths

For each cutoff K and level/accounted contribution j, first pin the actual
operator, δ_{j,K}>0, normalization, original rooted input bound A_{j,K},
and a root transport factor w_{j,K}≥0 such that pushing that contribution
to the common physical root costs at most w_{j,K}. This factor is where
volume rescaling and collar multiplicities must be proved, not assumed.
With
    b_{j,K} = w_{j,K} A_{j,K} g_{j,K}² · 4 e^{κ_{j,K}} S(δ_{j,K}/2)/(e δ_{j,K}),
triangle inequality bounds the full certified tail by
    sup_K Σ_j b_{j,K} exp(−δ_{j,K} R/4).
No lower bound on all δ is necessary. If the total receipt masses
sup_K Σ_j b_{j,K}<∞, decay to zero as R→∞ is equivalent to
    lim_(η→0+) sup_K Σ_(j:δ_{j,K}≤η) b_{j,K}=0.
Necessity: for R=4/η those terms have exponential at least e^−1.
Sufficiency: split at a fixed η; the ≥η part is bounded by the uniform
total mass times exp(−η R/4). Without uniform pre-truncation mass,
the literal weighted Laplace sum above is the exact majorant criterion
(and large-δ weights may be damped by a fixed R0 prior to applying the
equivalence). Both directions concern the nonnegative certified bounds,
not an assertion about possible cancellation in the actual signed tail.
A summable envelope b_{j,K}≤B_j, ΣB_j<∞, plus a positive lower gap for
each fixed j uniformly in K, is one stronger easy-to-check receipt rule.

Why this gate matters: with one contribution b_K=1, δ_K=1/K, every fixed
K has an exponentially vanishing tail but sup_K exp(−R/(4K))=1 for every R.
Thus finite-depth positivity of each margin alone cannot prove a uniform
C16 limit. Existing fixed-depth W1/W5/#186 sources do not establish the
root-transfer factors and uniform small-margin tightness for interacting
histories.
