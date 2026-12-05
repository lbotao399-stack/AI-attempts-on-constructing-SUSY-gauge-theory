# Sharper complex mass-envelope bounds from the actual selected AP Green norm

This refines WARD_NATIVE_FOUR_LINK_DELTA_CONTOUR_CERTIFICATE and applies to both the four-link geometry and its true clock-3 five-link extension. It does not assert a bare-mass root, a score gate, or any bound on arbitrary frozen exteriors. The spin-column chart is the unchanged one on the actual separated physical temporal bond.

Use the fixed real anchor \(m_*=-29/10000=-.0029\). At this anchor take the actual free two-spin Green matrix restricted to the ten active sites, with temporal clocks \(0,3,5,6,11\) and both spatial endpoints. The exact finite AP spatial Fourier/time-kernel replay supplies directed **row and column** absolute-sum bounds
\[
 \|G_{10}(m_*)\|_\infty,\ \|G_{10}(m_*)\|_{1}<.4 .
\]
The reported rounded bounds are both \(0.392838421090268\); the proof uses neither their rounding nor a spectral surrogate. The two norms here act on the actual \(20\times20\) spin/site compression; adding the free color identity does not change the \(\ell^2\) operator norm. This bounds the ten-site norm by .4 by Schur; deleting two sites for the four-link chart does not increase it.

At a contour center \(c\in[-.003,-.0028]\) and radius .08, every complex mass on or inside that disk obeys \(|m-m_*|\le.0801\). In the actual \(N=36\) AP Fourier sum the checked directed average of \((\sigma_p-.0801)^{-2}\) is less than .12, with \(\sigma_p\) the real-anchor free singular value. The average was checked uniformly over that whole real center range (in particular at \(m_*\)); the minimum shifted gap exceeds .007. The exact bare-mass free resolvent identity gives, on every free site-spin block,
\[
 \|G(m;a,b)-G(m_*;a,b)\|
 \le |m-m_*|\,N^{-4}\sum_p
 \frac{1}{\sigma_p(\sigma_p-|m-m_*|)}
 \le .0801\cdot.12=.009612 .
\]
Thus for the ten-site selected physical matrix the \(\ell^2\) norm at complex mass is \(<.4+10(.009612)=.49612\). For eight sites use \(<.4+8(.009612)\). This uses the real part and holomorphic imaginary directions together, and does not differentiate the physical gauge law.

For the actual original quaternion \(SO(3)\) adjoint link blocks the spin-compressed matrices are \(M=I+K\) with \(K=-E_\eta GP E_\eta^\top\Delta\), same norm-one endpoint projections, unitary endpoint swap \(P\), and \(\|\Delta\|\le2\). Thus \(\|M-I\|<.99224<1\) in the five-link case and smaller again in the four-link case. There are respectively ten and eight oriented adjoint blocks, each of rank at most two, so
\[
 |\det M|,\|\mathrm{adj}(M)\|\le 2^{20}\quad(5\ \text{links}),\qquad
 |\det M|,\|\mathrm{adj}(M)\|\le 2^{16}\quad(4\ \text{links}).
\]
The low-rank determinant bound also preserves the undivided cofactor definition at any interacting zero.

At radius .0801 the physical Fourier inverse/denominator averages still obey .28 and .12, so the previous componentwise source estimates apply on the same contour. For 30 compressed coordinates use ordinary RHS norm \(<11\) and left reader norm \(<22\) (componentwise ceilings 2 and 4); the signed free scalar remains \(<40\). For 24 coordinates the previous 10 and 20 norms suffice. These apply because the extra link only changes the inverse/Pfaffian: it does not occur at any new direct source origin. With the same \(\mathrm{fac}\le(8\cdot36^4)^{-1}\) and at most 12 elementary terms, the holomorphic raw Wilson mean is bounded on the **entire** positive conditional Haar law by
\[
 |I_j(m)|<10^3\quad (5\ \text{links}),\qquad |I_j(m)|<20\quad (4\ \text{links}),\qquad j=0,\dots,5 .
\]
In particular the five-link bound can be used as \(M_*\) in exact arbitrary-node interpolation once there are enough *genuine five-link* mass records. Never combine raw values from the two distinct conditional measures in one interpolant.

Two independent directed verifiers supply the real selected matrix bound and the shifted spectral averages. They use the previously validated finite-volume anti-periodic scalar kernel, true periodic spatial Fourier factors, and exact data for the physical sites. These are quantitative holomorphic envelopes, not an asserted physical Bayes weight, moment fit, or derivative sign.

## Same envelopes on a larger center range

For future nonflat roots one can keep \(R=.08\) and use any center \(c\in[-.0041,-.0017]\). Fix the same anchor \(m_*=-.0029\), so \(|m-m_*|\le .0812\). The companion stricter-shift calculation performed at this fixed anchor gives mean reciprocal \(<.28\), mean squared reciprocal \(<.127\), and minimum shift gap \(>.0059\) (reported averages .27282247094420 and .12624680651626). Every free selected site-block perturbation is at most \(.0812(.127)=.0103124\). Thus with the same actual anchor matrix, the new five-link \(K\) norm satisfies \(2(.4+10(.0103124))<1.007\), and the four-link one is smaller. Both determinant/adjugate bounds now use \(2.007^{20}\) or \(2.007^{16}\). Source entry ceilings of 2 and 4 are unchanged: magnetic \(tv\) is at most \(4(.127)=.508<.56\) and \(4(.254)<2\) for the compressed RHS; the neutral free scalar is now bounded by 42 since \(4\cdot8\cdot10(.127)<42\). With these upper figures the raw mean bounds are still \(10^3\) (five physical links), \(20\) (four physical links). The dedicated anchor and .0812 shifted-spectrum scripts then suffice to extend the contour-center guard; do not silently weaken the domain in older checker artifacts using the old \(10^9\) proof.


## Uniform positive vacuum on the supported real charts

For real \(m\in[-.0041,-.0017]\) the shift from the same anchor is only \(\le.0012\); the analogous selected Green bound gives \(\|K\|<2(.4+10(.0012)(.127))<.804\). This is pointwise on the complete four- and five-link Haar support. For every configuration the undivided raw vacuum is the real native determinant of \(I+K\). It is positive by the nonsingular real path \(I+tK\), and the product over its at most \(16\) or \(20\) shifted eigenvalues gives the explicit lower bound \(.196^{16}\) or \(.196^{20}\). The raw vacuum here is in the stipulated free-sea units and preserves the AP orientation. In particular this uniform local vacuum statement is stronger than either the center value at the identity exterior or the averaged vacuum bin. It does not assert any analogous bound for the unintegrated exterior configurations.
