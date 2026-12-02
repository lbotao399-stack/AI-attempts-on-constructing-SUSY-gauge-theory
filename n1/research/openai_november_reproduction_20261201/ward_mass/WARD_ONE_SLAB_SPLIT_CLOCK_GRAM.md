# Exact split-clock Gram sum for a native one-slab defect

In the [one-slab bound](WARD_REFLECTED_SHELL_AND_ONE_SLAB.md), set \(C=[B,X]\) for the original Hermitian mark and \(a+b=N\). For \(j=0,\ldots,N-2\), define the unscaled read
\[
F_j=\|B^{j/2} C B^{(N-2-j)/2}\|_{\mathrm{HS},h}^2 .
\]
Spectral pairing and the two geometric sums give
\[
D_X=\tfrac12\sum_{i=0}^{a-1}\sum_{k=0}^{b-1}F_{i+k}.
\]
Indeed symmetrization supplies \((x^a-y^a)(x^b-y^b)/2\) times the squared matrix element. Factoring each difference exposes precisely the split powers of the one-slab commutator. The expression uses the original Gauss trace and total clock \(N\), so the physical normalization remains \(Z_N\). It is valid for a zero transfer eigenvalue by spectral integration with \(B^0=I\).

The multiplicities are triangular/flat/triangular, with value \(\min(j+1,a,b,N-1-j)\). There are 35 distinct placements at \(a=12,b=24\). Since \(C^\dagger=-C\), \(F_j=F_{N-2-j}\). Log-convex interpolation holds between any two measured split reads by Hölder applied to the nonnegative spectral weights \(|C_{ll'}|^2\); this bounds unmeasured placements using the smaller native central values rather than replacing every placement with the maximal endpoint. A useful exact endpoint expansion is
\[
F_0=\operatorname{Tr}_h(B^N X^2)+\operatorname{Tr}_h(B^{N-2}X B^2 X)-2\operatorname{Re}\operatorname{Tr}_h(B^{N-1}X B X).
\]
No absolute seam envelope is needed. These are still native weighted commutator measurements: neither fixed-field curvature estimates nor pure scalar plaquette means supply them. The full magnetic clover retains its transported material and Fock commutator parts.

For a first direct diagnostic of the heavy sign, the [unmasked electric–magnetic contrast](WARD_ELECTRIC_MAGNETIC_CLOCK_CONTRAST.md) is cheaper than either the shell or full Gram test: measure its original \(\chi,E,B\) channels at the two shifted clocks at matched sea and valence \(m=-1/2\), with signed Pfaffian factors and independent histories for products. The existing [RHMC cap records](../majorana_elimination/rhmc_ward_matched_endpoints.md) are at \(m=\pm1/2592\), \(N=36\), and their sample signs do not transfer to this mass or certify the unrestricted law. At singular fields the contraction can be kept as a bordered Pfaffian polynomial instead of separating an inverse. A direct finite-run indication would still require a certified ensemble comparison, and one period would not settle the all-period sign.
