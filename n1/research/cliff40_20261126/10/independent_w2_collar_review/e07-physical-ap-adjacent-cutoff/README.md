# Adjacent-cutoff AP Ward transport in common physical units

The exact discrete interface below is for arbitrary integer blocking ratio, including the native odd ratio 3. It is not a supplier of interacting Ward data, nor a replacement for the joint output-to-input theorem (#149).

Take a fixed physical temporal circumference T and spacings a,h with h=ell*a, ell dividing N=T/a. On the temporal AP line extend f(j+N)=-f(j). Let B average each ell fine bonds and L interpolate the coarse AP test linearly on a block, including the minus sign at the last seam. Define D_a f(j)=(f(j-1)-f(j))/(2a), and let Delta+ be the forward physical difference. Weighted summation by parts yields
```text
a sum_j (L eta)(j) (D_a C_a)(j)
  = (a/2) sum_j (Delta_a+ L eta)(j) C_a(j)
  = h sum_i eta(i) (D_h B C_a)(i).
```
Indeed Delta_a+ L eta repeats the physical coarse derivatives. Thus comparing to the native coarse target costs at most
```text
(1/2) ||Delta_h+ eta||_infinity * ||C_h - B C_a||_{1,h}
```
with ||f||_{1,h}=h sum_i |f(i)|. This is an identity for the smeared divergence, not a pointwise bound; no extra inverse lattice spacing appears. Replacement by a fixed smooth test requires its own interpolation bound and uniform current L1 control.

With C=M/Z, a raw error bound ||M_h-B M_a||_{1,h}<=e and same-law Z_h>=z>0, |Z_a/Z_h-1|<=d give normalized mismatch <=e/z+d||B C_a||_{1,h}. Both the complete signed mark and the original oriented partition must use the same measure. Include the native source contact terms and the matching/renormalization of the gauge-invariant operators before comparing. For the specific native magnetic spectator and spatial-summed bond current, the existing convention uses g_a^-2 a^-4 to convert the raw product; any different spectator normalization or smearing measure must be accounted for separately. Exact elimination on the same original measure transports the complete inherited source, not an independently postulated coarse observable.

B and L compose for mixed ratios and B contracts physical L1. The finite-chain bound is the sum of these normalized mismatches times the final physical test derivative divided by two. A refinement proof needs a summable bound in physical units, not merely step errors tending to zero. Smearing already gauge-invariant singlets preserves gauge invariance but does not prove operator matching, contact completeness, or shared normalization. The E07 fixed N6 high-band projection supplies none of those missing comparisons.

Cold replay: run the two bundled scripts from native/ with Python 3. The arbitrary-ratio test checks 500 exact AP basis evaluations including 75 at ratio 3; an alternating seam triplet yields 0 with the correct block projection and -1 with point decimation. The mixed 3→2 test checks composition and the telescoping bound. These are finite algebra checks only.
