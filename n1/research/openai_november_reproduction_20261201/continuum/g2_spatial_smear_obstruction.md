# The free \(G_2\) separation scale is uniform over spatial smears

The uniform free benchmark is not a special cancellation forced by
zero total spatial momentum. No deterministic normalized spatial
smear of the same native local quadratic jet has a larger-order
separated diagonal in the flat transverse gauge–Wilson–Majorana
AP reference. This includes smears on shrinking supports or on
translation orbits. The assertion is about the quadratic reference,
not an upper bound on the original interacting signed theory.

Let \(O_x(w)\) be the local density of the \(G_2\) mark before spatial
averaging, including every clover leaf and both endpoints of the
odd link variation. For \(\sum_x |f_x|^2=1\) put \(O(f,w)=\sum_x
 f_x O_x(w)\) and define
\[
 O(q,w)=V^{-1/2}\sum_x e^{-iqx}O_x(w),\qquad V=N^3 .
\]
Trace the diagonal over the fixed orthonormal spin rows as in the
uniform benchmark. Write \(C_f^{(r)}(u)\) for the resulting reflected
diagonal with \(r\) centered fine-time differences at each mark and
\(C_q^{(r)}(u)\) for the pure Fourier test; neither time difference
is multiplied by \(a^{-1}\).

## Exact momentum rejection

Both the canonical time reflection and the positive transfer
commute with spatial translations. Orthogonality of the characters
of the finite translation group therefore gives, exactly,
\[
 C_f^{(r)}(u)=\sum_q |\widehat f(-q)|^2 C_q^{(r)}(u),\qquad
 \sum_q |\widehat f(q)|^2=1.
\]
The sign in the transform depends only on the displayed choice of
phase. The same diagonalization holds for the original
translation-invariant interacting AP reflected form with the
Pfaffian signs kept; no independence or positive gauge
probability is used. It does not imply the free per-block estimates
below for that interacting form. At nonzero momentum this is the
Fourier transform of the same local \(G_2\) density; we do not
assume that the entire nonzero-momentum operator is fixed by the
full cubic rotation group.

## Uniform block estimate

Let \(p\) be the spatial bosonic and \(k\) the spatial fermionic
Fourier index of a term; their sum is \(q\) modulo the Brillouin
period. For each fixed spin, color and polarization the coefficient
of the native bilinear obeys
\[
 |\mathcal V_q(p,k)|\le
 C g V^{-1/2}|\widehat p|\,|\widehat k|,
 \qquad \widehat p_j=2\sin(p_j/2).
\]
This follows before projecting to transverse gauge polarizations:
one full linear clover contains exactly a bounded averaging
operator on a spatial curl of \(A\), and the variation of the other
linear clover contains the spatial curl of the linear
endpoint-summed odd variation. Forward or backward finite
differences have modulus \(|\widehat p_j|\) and
\(|\widehat k_j|\); clover shifts, axis permutations and the
endpoint sum give bounded multipliers. Both placements of the
variation satisfy this bound. In particular the vertex vanishes
if either incident momentum is zero, even when the total
momentum is nonzero.

For \(\delta N\le u\le(1-\delta)N\), both AP arcs of the free gauge
oscillator and gluino trace suppress each leg. The bosonic bound
is \(C_\delta (\beta|\widehat p|)^{-1}e^{-c_\delta N|\widehat p|}\)
on nonzero momenta, with the harmonic gauge coordinates omitted
as in the zero-momentum benchmark. The fermionic bound is
\(C_\delta e^{-c_\delta N(|\widehat k|+|m|)}\) for small \(|m|\).
Indeed on a fixed small neighborhood of \(k=0\) the sine vector
bounds \(|\widehat k|\), and the Wilson mass term bounds \(|m|\)
when \(|k|\le c|m|\); outside that neighborhood the massless
Wilson dispersion is uniformly positive, including at the
doubler corners. The fixed finite spin residue is uniformly
bounded in all sectors, including the possible zero mode. Each
transition contributing to the \(r\)-fold difference has magnitude
of energy difference bounded by \(E_b(p)+E_f(k)\), bounded
uniformly in lattice units. Thus the factor
\(|\sinh(E_{\rm out}-E_{\rm in})|^{2r}\) costs at most
\(C_{r,\delta}N^{-2r}\) against a fixed piece of the two-arc decay.
Using Wick factorization in the unrestricted quadratic trace,
polarization and spin sums give the bound
\[
 C_q^{(r)}(u)
 \le {C_{r,\delta}g^2\over \beta V N^{2r}}\,
       e^{-c_\delta N|m|}
       \sum_{p+k=q} |\widehat p|\,|\widehat k|^2
                    e^{-c_\delta N(|\widehat p|+|\widehat k|)} .
\]
The same holds under the residual global singlet projection:
each mark is color invariant, so the commuting projector can
only reduce the unnormalized positive numerator, and the ratio
of the free unrestricted and singlet AP partitions is uniformly
bounded by the free excitation partition.

The exact periodic chord inequality
\[
 |\widehat{p+k}|\le |\widehat p|+|\widehat k|
\]
follows componentwise from
\(1-e^{i(p_j+k_j)}=(1-e^{ip_j})+e^{ip_j}(1-e^{ik_j})\), then
Minkowski. Reserve a third of the exponential for the total
momentum \(q\). With the remaining decay the unconstrained
sum of \(|\widehat p|e^{-cN|\widehat p|}\) is \(O(N^{-1})\)
by the centered integer mesh, and
\(\sup_k |\widehat k|^2 e^{-cN|\widehat k|}=O(N^{-2})\).
Hence
\[
 \boxed{\displaystyle
 C_q^{(r)}(u)\le
 C_{r,\delta}\,{g^2\over\beta N^{6+2r}}\,
       e^{-c_\delta N(|\widehat q|+|m|)} .}
\]
Taking the normalized Fourier mixture proves the asserted uniform
bound. At \(m=\mu/N\) the uniform pure \(q=0\) source already
attains this order by the exact axial transverse matrix element.
Thus the supremum over all such smears is of precisely that order.
Any pure momentum with \(N|\widehat q|\to\infty\) loses an additional
factor; concentrating or oscillating the smear cannot improve
the tuned free scale under the original \(\ell^2\) normalization.

An interacting proof upgrading the existing contact-scale error
still needs quantitative relative matching of a surviving momentum
block, or a genuinely different operator. Spatial orthogonality
itself changes neither the absolute interacting errors nor their
size relative to \(g^2/(\beta N^6)\). No X3 closure or change of
score follows.
