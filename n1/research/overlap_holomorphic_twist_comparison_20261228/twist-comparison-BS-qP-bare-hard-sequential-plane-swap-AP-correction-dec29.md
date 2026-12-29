# Exact two-plane antisymmetry and actual AP correction in the complete bare hard sequential source

This supplements the complete mixed amputated bare spin response note, §3–4. It does not change the definition of its physical source monitor or claim a renormalized qP.

## 1. Stronger exact homogeneous kernel identity

Put \(A=(k_0^2+k_1^2)/|k|^2\), \(B=(k_2^2+k_3^2)/|k|^2=1-A\). The complete zero-offset hard sequential homogeneous integrand, with the actual source rows of the prior note, is
\[
 H(k,0)={2\over3|k|^4}(2A-1)(8AB-1).
\]
Proof: the angular-residue checker is extended to retain every monomial of the four exact jets before angular averaging. On |k|=1 their sum is a polynomial with 43 nonzero coefficients. Its difference from \(2(2A-1)(8AB-1)/3\) has exact zero polynomial remainder modulo \(k_0^2+k_1^2+k_2^2+k_3^2-1\), dividing in \(k_3\). This verifies the full polynomial identity, not only moments. Restore homogeneity −4. The zero-offset H is odd under exchange of coordinate planes 01 and 23, so it has zero sum on every fixed cube symmetric under the plane swap and every radial shell. The central-cell correction integral in the prior note, over B1 minus C0, vanishes by the same symmetry. Consequently its actual shifted AP correction can be written
\[
E=\sum_{j\ne0}[H(j,q_*)-H(j,0)], \quad q_*=(1/2,1/2,1/2,1/2).
\]
This is absolutely summable as the difference. Moreover \(H(-k,-Q)=H(k,Q)\): the numerator and denominator jets are jointly homogeneous of even degree −4, including all signed derivative and root conversion factors. On symmetrically paired nonzero lattice sites, rewrite the difference as
\[
[H(j,q_*)+H(j,-q_*)-2H(j,0)]/2=O(|j|^{-6})
\]
by the exact second Taylor difference in Q at large j. Homogeneous rational symbol and the true denominator \(|j+Q|^2\) are uniformly regular for \(|j|\ge2\), \(|Q|\le1\), so the bound is uniform. Thus symmetric cube truncation of E has O(R^-2) error. This is not a formal interchange of divergent sums.

## 2. AP shift does break the plane swap cancellation

The supplied exploratory floating Taylor-jet driver evaluates the same leading H at actual q*; it checks the zero-offset closed expression at sample k. Cube radii 2,4,8,12 give \(E_R/(2\pi)^4=-.00022431188380140106,-.00022949380760308138,-.00023128096748486666,-.00023166366728207506\), respectively. These values are not directed and there is not yet a certified explicit numerical tail constant. Do not infer the limiting sign or absorb this correction into a physical qP counterterm. The negative finite shifted sums demonstrate why the regulator's soft AP transfer cannot be suppressed before checking it.

The stronger zero-offset identity establishes the *form* of the complete bare spin-response AP limit and its faster symmetric mesh correction. It does not evaluate the hard lattice Brillouin integral of the subtracted symbol or the actual full selected high Ward/source receiver. All previous source, relative EOM, physical current, proper/contact, scalar and E/z bindings remain.
