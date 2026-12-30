# Actual ratio-two reference forest: all-order covariance chord expansion and finite held-link read localization

New proposed receiver alongside U13 actual Hermite forest 11:51:26.
This fixes a specific obstruction for turning its fixed-b fluctuation
activity into coefficients with finite coarse b reads, without requiring
the smooth compact collar to be analytic. The exact cover-scale
compatibility with the target's later E/K norm and full derivative
bookkeeping are explicitly separate; no complex physical β claim.

## 1. Exact finite-window proof center, not a stationary re-fit

The true Wilson stationary u_*(b), on the selected smaller global
coarse-link chart, has the rooted absolutely convergent analytic
coefficient array of 11:16:51. Each coefficient rooted at a free
coordinate x has a true finite b-support, joining x and all its b
labels by a tree with exponentially weighted absolute coefficient sum.
Keep only coefficient monomials all of whose b labels lie within
distance R around x; use the original full analytic radius and the
same physical b. Denote this proof-only center by ũ_*(b). This is
literally finite read at x (finite lattice variables; convergence
in degree remains), not a new fitted classical solution.

Using a spare localization exponent, for each fixed derivative order,
  sup_x |ũ_*(x)-u_*(x)| ≤ C exp(-κR)
and the same rooted derivative moments (at smaller radius/rate).
Choose R=A log(1/g) with A large fixed so the error is O(g^M) for
large fixed M. The exact Wilson force at ũ differs from its vanishing
true stationary force by O(g^M), by genuine local gradient and bounded
Hessian. Its fixed b-derivative moments have the same small bound.

Use the *exact original physical integral* in coordinates
u=ũ_*(b)+g z. All actually supported configurations lie in a
fixed slightly enlarged symmetric z cube T_delta about ũ, by
the earlier full chart support bound and shrink margin. Keep its
cut factors exactly. At every local Wilson atom retain true
constant, linear and quadratic jets about ũ. The formerly vanishing
total linear term is now small but NOT dropped: in rescaled β units
it is Σ_x g^-1 ∂_x S(ũ_*) z_x, with true local coordinate x,
actual finite R+O(1) b read and O(g^{M-1}) coefficient. Treat
this as an additional ordinary local small primitive label.

The exact Hessian H̃=∇²S(ũ,b) is uniformly gapped/bounded,
C̃=H̃^-1, and all true local Taylor, Haar, J_ref and collar
restoration primitive factors now depend on actual fixed finite z
stencils and finite b windows R+O(1). The stationary scalar is
the exact scalar of this proof center, not a replacement
physical measure. If necessary comparing it with the original
S(u_*) uses the rooted analytic coefficient source, and does not
change the integral. The local extension cutoffs in z still fixed
even in z; ordinary singleton parity cancellation and rare hard
label supports remain, since ũ has actual inner collar margin.
All exact normalization factors and physical Haar support retained.

## 2. Rooted analytic covariance split and density Taylor

At b=0 ũ=0 so H̃=H0, the same actual constrained Hessian.
Use C0=H0^-1 independent of b. Then ΔC(b)=C̃(b)-C0 has
uniform rooted analytic weighted row/column absolute norm O(r)
at sufficiently small fixed coarse b radius r, by the same
actual inverse Neumann proof as 11:16:51. Truncation of the
stationary coefficients removes terms, so cannot enlarge that
norm. Every ΔC_uv coefficient carries a finite b-label support
tree joining u,v and those labels, and complete absolute
coefficient sums at the chosen smaller radius/rate. No smooth
collar coefficients are involved in this analytic inverse.

For a true overlap-polymer forest interpolation t (as in U13),
let C0,t=C0∘T and ΔC_t=ΔC∘T on the actual coordinate marginal.
T is lifted block correlation matrix of the forest parameters.
Both C0,t and C̃_t are uniformly positive because Schur T⪰0,
diagonal 1; the absolute rooted weighted row/col norm of ΔC_t
is no larger than ΔC. For small fixed r the entire analytic
Taylor path C0,t+sΔC_t, |s|≤1+η, lies in the analytic density
domain around C0,t (complex parameter s is a mathematical
covariance perturbation only, NOT physical complex β).
For example factor C0,t^1/2 and Neumann norm of
C0,t^-1/2 ΔC_t C0,t^-1/2. The real part of its inverse remains
bounded below on real coordinates for sufficiently small norm.
Choose broad Gaussian and small chart δ with spare integrability
for the local f_p products as before. Density and any fixed
coordinate derivative are analytic in s with integrable
domination, so ordinary Taylor at s=0 is an exact representation
at s=1. The absolute estimate below independently controls the
full series. All bounds uniform in dimension after per-label
density domination; existence of analytic series itself only
uses the finite marginal and fixed spectral margin.

After evaluating the original forest tree edge derivatives,
the Gaussian density is ∂^α ρ_C̃,t, with α_i counting actual
tree endpoints. Expand this density derivative around C0,t.
Every extra Taylor factor is a chord (u,v) carrying ΔC_t,uv,
and produces ∂_u∂_v in density as in the Gaussian heat identity.
For sums over all ordered u,v the exact factor is 1/(2^m m!)
(the diagonal formula included); upper estimate may discard
2^-m. All original tree-edge coefficients C̃_uv may likewise
be written C0_uv+ΔC_uv, with actual rooted analytic support for
the second term. The graph t factors are held numerical forest
parameters, independent of b. No derivative acts on hard f.

## 3. All-order chord factorial estimate, separate from tree

Let β_i count the endpoints of m extra Taylor chords, Σβ_i=2m.
The Hermite density bound at C0,t of U13 yields the product
sqrt(Π_i (α_i+β_i)!), with c^-m and the usual tree c factor.
Use (a+b)!≤2^{a+b}a!b! per coordinate to split this into
  C^{|α|} Π_i sqrt(α_i!) · C^{|β|} Π_i sqrt(β_i!).
The constant per original tree endpoint is absorbed into the
actual B_uv of the rooted tree argument, without replacing the
per-coordinate factorial by a total factorial.

For standard independent real Gaussians G_i there is an absolute
K such that sqrt(k!)≤K^k E|G_i|^k for all k≥0. This follows
directly from even moments (2m)!/(2^m m!) and odd moments
2^{m+1/2}m!/sqrt(pi), or the central binomial bound; k=0
is exact. Let B^Δ_uv be the nonnegative sum of all actual
ΔC_uv coefficient labels with their prescribed radius,
physical tree/path support weights and c^-1 factor.
Its row/col norm d_Δ=O(r) is small. Sum all extra chords and
their labels absolutely, including allowed repeats exactly
priced by 1/m!. Taking the product of independent |G_i|
moments gives the upper bound
  Σ_m 1/m! Σ_{ordered chords} Π B^Δ_uv · K^{2m}
      Π_i E|G_i|^{β_i}
    = E exp(K² Σ_{uv} B^Δ_uv |G_u G_v|)
    ≤ E exp(K² d_Δ Σ_i G_i²)
    ≤ exp(C d_Δ |X|),
provided fixed r small enough. The middle inequality uses
2|G_u G_v|≤G_u²+G_v² and the row AND column bound, not
independence of physical gauge histories. Here X is the actual
coordinate marginal union, of size O(number of primitive labels).

Thus all-order covariance chords cost only exp(C small |X|),
absorbed by the existing bounded-geometry overlap animal
label reserve. They do not deteriorate the true rooted tree
factorial cancellation. Every ΔC coefficient includes its
actual b-support tree and matrix endpoints, and the chord
attaches to two already present coordinates in the same
connected component. At disconnected forest components T_uv=0
on all cross entries, including ΔC coefficients, so no chord
connectivity is silently added across disconnected components.
Only actual label union inside a component is enlarged.

The density Cauchy-Schwarz/product broad-Gaussian argument
remains valid at the flat C0,t; local f_p (with their finite b
window) are unchanged. This establishes the precise all-order
analytic covariance-path decomposition in the presence of
smooth local f_p. No Fourier/Laurent analytic expansion of
the compact collar itself was used.

## 4. Exact support and quantitative cover conditions

A physical coefficient label now consists of the actual
primitive z-read stencil, its finite b-window around that
primitive, the connecting covariance-tree paths and the actual
finite b-coefficient support trees of the Taylor chords/edge
coefficients. No whole arbitrary hull of a nonlocal smooth
stationary composite is included. Hard-core compatibility in
the exact fluctuation forest and later Mayer logarithm still
uses the genuine z-coordinate overlap, NOT the enlarged proof
b-read cover. Enlarging incompatibility to bound absolute
connected sums is permitted only after the exact expansion.

The finite b-window itself has cover count at scale b_unit
at most C(1+R/b_unit)^4. To keep its exponential cover price
per primitive bounded, require actual preselected cover unit
b_unit≥cR, or another explicit cover-cost bound small enough
against ε=Cg. Also count primitive density per cover:
a b_unit^4 factor times g must still be small if summing at
a cover root rather than a native coordinate root. A polylog
scale b_unit∼R or larger fixed polynomial in log(1/g)
satisfies both; this must be checked against the actual target
hierarchy definition, not silently chosen after fitting.
Covariance path exponential reserve is limited by its actual
decay rate; original cover units must make the requested
cover weight compatible with this reserve.

If a root lies along a filled shortest covariance edge path,
rather than at an actual endpoint, split spare edge decay by
d(u,w)+d(w,v)=d(u,v); cut the rooted tree at that edge and
sum two planted tree bounds. This is uniformly small. For a
root on a Taylor chord's b-support tree, distinguish one such
chord; Taylor combinatorics differentiates the positive
exponential majorant above (m cancels one factorial), leaving
a bounded marked quadratic Gaussian moment under a uniformly
small tilted independent Gaussian. Use spare rooted coefficient
tree decay from its endpoint u to the root w, and then sum the
original connected tree rooted at u. This gives the corresponding
connector/label-root summability, not merely endpoint hit.
A root inside any finite local b-window costs the actual
window-neighborhood multiplicity, as noted above.

Fixed b derivatives through six can be distributed over local
finite b-window smooth factors and actual analytic covariance
coefficient trees. Their genuine stationary derivative moments
from 11:16:51 and fixed collar smoothness give finite-order
polynomial reserves. The distinct fixed-order Hermite derivative
argument of U13 can also be used directly. The crucial addition
here is that a smooth local factor has an **actual finite read
window** through an exact proof-coordinate shift, rather than
a generic nonanalytic function of all coarse b subsequently
declared to have finite support. Checking simultaneous cover
weights and all exact native source classes remains necessary.

This donor does not establish a complex physical β disk,
arbitrary coarse curvature, original hard owner geometry, or
altered stationary-base flow. The mathematical covariance
analytic parameter s is only a proof for an absolutely convergent
real physical coefficient decomposition.
