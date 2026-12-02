# Collective buffered odd time shifts from an earlier physical Gram

Use the same native buffered transfer mark \(O\) at all clocks, with the paired AP representation of [the two-clock comparison](ODD_TWO_PHYSICAL_CLOCKS.md). For a Hermitian mark whose support can be shifted entirely inside the admitted half, a collective shift by \(h\) multiplies an oriented transfer matrix element in the corresponding reflected norm by \(e^{\pm h E}\), where \(E\) is the same pair's log eigenvalue ratio. The square of the difference receives the multiplier \((e^{\pm hE}-1)^2\); the two original orientations retain their own signs.

For \(0<d_0<d\le N/2\) with \(d-d_0>2|h|\), let \(w=d-d_0-2|h|\). The paired clock comparison and \(|e^x-1|\le |x|e^{|x|}\) give
\[
 \|O(\cdot+h)-O\|_{{\rm AP},d}^2
 \le \frac{8}{e^2}\frac{h^2}{w^2}H_O(d_0),
\]
using \(\sup_{r\ge0}r^2e^{-wr}=4/(e^2w^2)\). For the symmetric two-sided shift minus \(O\), the multiplier before squaring is \(\cosh(hE)-1\), bounded by \(h^2E^2e^{|hE|}/2\). Thus its squared error is at most \(128h^4/(e^4w^4)H_O(d_0)\). For an even probability smear on \([-h,h]\), apply the triangle inequality to its symmetric pairs, replacing \(h^2\) in the norm bound by their mean square while retaining denominator \(w^2\).

When \(d-d_0\asymp N\) and the same-routed Gram ratio at those clocks is bounded, this controls relative temporal interpolation at order \(h/N\), or \((h/N)^2\) for symmetric shifts. All slots of the mark move together. This does not control an independent shift of one gluino inside a cubic, a spatial covariant difference, or a missing two-clock Gram estimate. Apply only to a buffered source that has the required same transfer representation, not to an arbitrary split of original source contacts.
