# Actual same-label Gin-marked compression and fine end envelope

January 2, 2027. This implements the original
overlap_occupied_inherited_dec24.md §2 distinction between the
strong-rate zero-graph estimates and the possibly weaker-rate
graph-containing errors, at the level of the exact selected
numbered paths. It is a source-level derivation, not a native
compilation or all-depth measured coefficient proof.

## 1. A mark on the ORIGINAL path type

In ActualCorrectedSymmetricCompressionJan02 the selected B is
actualOldHistorySymCurrentB432, with shape map explicitly the add of
identity and uG.stationaryC uP. The latter is the literal ordered
product (1-P) Gin P. Its flat counterpart retains every Gin label
but multiplies its coefficient by zero, through Gin.scale 0; the
shape map is not a map to an empty graph.

Define a structural mark on a B path to be false on its identity
Sum branch and true on its C branch. On every actual product path,
including the stored intermediate index, take the Boolean OR of
the original factor marks; on two summand paths take the selected
Sum branch mark; adjoint reverses order but preserves the mark.
For actual inverse path A E^n, take OR over the n original
numbered E occurrences, not over a new set of paths. All other
primitive leaves S,A,P,H and projections have no Gin mark.
This is an exhaustive partition of the existing path type; it
does not delete a structural zero label or change finite keep.

The shape map to the original flat bank preserves this mark:
its B component is the add of the identity iso and stationaryC
uG uP, its compressionProduct and compressionInverse are the
literal ordered product, adjacency and power isos in the same
source. Therefore the flat coefficient of *every marked label*
in the raw gram/product, grouped E, raw KT/end is zero. This
last claim for the flat E and inverse requires recursion:
marked E is raw marked gram product minus its exact flat
coefficient, both zero when Gin=0; a marked E occurrence makes
the entire flat inverse product zero. It is not an assertion that
all raw labels cancel before taking absolute values. On an
unmarked label the same physical coefficient is independent of
Gin even when other labels have large graph coefficients.

The direct finite source price functions in
ActualCorrectedSelectedPostGraphPricesJan02 are already indexed
by these labels:
actualColorStationaryCMajorantJan02,
actualColorGramMajorantJan02,
actualColorKTMajorantJan02 and
actualCompressionCountableInverseMajorantJan02. The split is
a proof-only restriction of their original positive products.
It needs no free coefficient callback.

## 2. Exact positive graph-containing sums

Use a common smaller rate for all products involving Gin,
with the same true endpoint two-moment included in its matrix
norm. The endpoint factor (1+dist(parent(i),parent(j)))^2 is
submultiplicative and transposition symmetric. For comparing a
raw product to its canonical straight path, allow the earlier
actual factor-two length reserve *before* evaluating these row
norms. All primitive numbers below are row-column positive sums
of actual per-label envelopes at that compatible input rate,
not the norm of an already signed matrix.

Write p,h for P,H sums, F for the maximum AF/AG envelope
(with the actual row/coarse channel convention and wave bounded),
A for the free corrector envelope, g for the actual evaluated
Gin sum (not its raw Taylor tensor). Set gamma=(1+p)g p.
The B path has graph-free row bound 1 and marked row bound gamma.

The actual compression product is (Gram - ζ)A. Its marked
branches occur only in AF B P B^* AF^* A, because AG(1-H)AG^*
and ζA are unmarked. Consequently the marked grouped residual
row bound is

    e_g = A F^2 p (2 gamma + gamma^2).

Indeed the two independent B branches are (unmarked,marked),
(marked,unmarked), and (marked,marked); the flat comparison
coefficient is zero on all three. Its comparator weight is
still charged by the literal stronger-rate leaf reserve.
The unmarked E row has the earlier genuine graph-free defect
bound e_0 at the original stronger zero-graph rate, in
particular curvature, transport and wave corrections, not
the raw triangle estimate. Its restriction to the smaller rate
with the same parent moment is also bounded.

Assume q=e_0+e_g<1, on the same actual repaired pair and
true shape. Set

    Z0=A/(1-e_0),
    Zg=A*e_g/((1-e_0)*(1-e_0-e_g)),
    Z=Z0+Zg=A/(1-q).

These bounds are from the exact exhaustive decomposition of
the n-fold E product into no marked occurrence and at least
one original marked occurrence. In particular

    sum_{n>=0} [(e_0+e_g)^n - e_0^n]
      = e_g / ((1-e_0)*(1-e_0-e_g)).

No numerical difference of two majorants is used as a
pointwise bound: each power difference is literally the sum
of all nonempty mark-subset choices in its original ordered
label product. This proves the marked/unmarked row estimates
for the exact original A E^n, not just for the inverse operator.

## 3. Direct actual fine-end estimates

The exact KT factory in the same source has left row
P (AF B)^* Z and right row (1-H) AG^* Z.
ActualExplicitSharpNineMajorantsJan02 defines the raw particle
end as KT.right AF and the raw hole as B KT.left AG H.
Thus the actual particle marked sum is at most

    p_g = (1+h) F^2 Zg,

because its only graph mark is in the inverse. The raw hole
numerator has two B factors, and its marked sum is bounded by

    h_g = p F^2 h [ (2 gamma+gamma^2) Z + Zg ].

This uses disjoint cases: at least one numerator B mark or no
numerator mark and a marked inverse. In the first case all
inverse labels may occur. At the exact grouped difference
Ep/Eh each marked label has zero matched flat coefficient,
so these same positive bounds apply, charging its appended
canonical comparator at the compatible smaller rate.

The unmarked end difference is the original same physical
raw/flat zero-graph end difference, not an ordinary raw
triangle estimate. Obtain its genuine uniform labelwise
curvature defect at the original stronger free rate (before
the two endpoint moments). The final actual sharp end is
freeEp+groupedEp, or freeEh+groupedEh, on its literal Sum
branches. For the fine-input rows:

    e_f <= C L^(-3/2) + e_{end,0} + max(p_g,h_g).

The source overlap_occupied_inherited_dec24.md §2 pays the
graph-free strong-rate endpoint moments by C L^6, with
original graph-free error C δ L^180 giving C δ L^186
<= C L^(-14). For graph-containing terms use the above
same-label smaller-rate moment norm. At fixed L its constants
are finite; if the actual evaluated prior Gin moment sum g
is made small enough after L, then both e_g and p_g,h_g
are at most the required L^(-14) errors (for instance ensure
e_0<=1/4, e_g<=1/4 and take g sufficiently small in the
explicit displayed polynomial/rational expressions). The
order of choices respects the original before-L sharp
constant C. This is why one must not demand the whole
measured graph at the original free strip a_* or use the
reverse coarse-input L^(5/2) bound on a fine-input row.

The uniform positive labelwise primitive envelopes can be
carried across the exact chart by the master BetweenIso,
then dominate its true per-label sup. Their stronger-rate
version is used only for estimates on the same original
labels. The construction's actual measured prior must
still supply a genuine g at the compatible smaller rate,
using actual curvature factors and winding tail, not an
unproved small operator norm. The graph-free bands,
corrector and same-label raw/flat transport also need
their original weighted coefficient receipts. This
partition resolves the compositional marked-path summation
without claiming those underlying analytic hypotheses or
the full integrated root have been proved.
