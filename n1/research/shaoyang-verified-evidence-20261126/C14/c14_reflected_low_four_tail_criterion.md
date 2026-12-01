# C14: a low-four tail criterion with all high reflected weights retained

Fixed original compact thermal Wilson–Majorana regulator, unchanged action and orientation, with \(0<\delta\le1/2592\). This is a sufficient estimate on the original integral, not a tail estimate proved for the gauge law or a continuum sign theorem. Inputs are the [mass reflection](c14_finite_average_sign_mass_reflection.md), [crossing suppression](c14_finite_first_order_sign_cancellation.md), and [truncated product identity](c14_truncated_spectral_negative_sector.md).

Let \(n=12V\), write the increasing original Wilson singular values at masses \(\pm\delta\) as \(\sigma_j^\pm\), and set
\[
 s=\Big(\prod_{j=1}^4\sigma_j^+\Big)^{1/4},\qquad
 R_{>} = \Big(\prod_{j=5}^n\sigma_j^-/\sigma_j^+\Big)^{1/2}\in[0,1].
\]
The reflected Gram order implies the latter bound at each field. Use the original positive reference probability \(\mu_+=wP(+\delta)dU/Z(+\delta)\), and define the auxiliary analysis tilt \(d\nu_>=R_>d\mu_+/\mathbb E_{\mu_+}R_>\) and the remaining pressure factor \(\Pi_>=Z(+\delta)\mathbb E_{\mu_+}R_>/Z(-\delta)\). This tilt is only an exact rewriting, not the physical signed or absolute law; no inference from an unweighted gauge tail is allowed. Its normalizer is positive because on an open set near identity, the Wilson operator at both nonzero masses is nonsingular. All finite thermal denominators are the original ones. The verified same-sector transfer comparison bounds \(\Pi_>\le [(1+\delta)/(1-\delta)]^{6V}\), but this budget alone can be extensive. It follows by scalar eigenvalue min–max after restricting the common positive transfer to the Gauss-law invariant sector; no order on noncommuting transfer powers is needed. Keeping the factor \(\mathbb E_{\mu_+}R_>\) is the way this criterion leaves room to pay that pressure.

On the original negative-Pfaffian event \(E_-\), use any interior crossing at \(-t\), \(0<t<\delta\). Even nullity of the complex skew matrix implies two singular values of \(D(+\delta)\) at most \(\delta+t\), by testing the same crossing subspace. The previous scalar Wilson low-mode test gives \(\sigma_4^+\le\sqrt{8t}+\delta\). Hence
\[
 \delta\le s\le s_*:=\sqrt{2\delta(\sqrt{8\delta}+\delta)}\quad\text{on }E_- .
\]
The lower bound everywhere comes from positive-mass accretivity. Keeping the high product exactly and applying the already proved low-product suppression at negative mass gives
\[
 0\le Z_{\rm abs}(-\delta)/Z(-\delta)-1
 \le 2\Pi_> B(\delta)\,\mathbb E_{\nu_>}[\mathbf1_{E_-}s^{-2}],
 \quad B(\delta)=\tfrac{4\sqrt6}{9}\delta^{3/2}+\delta^2 .
\]
Indeed \(|P_-|/P_+=R_>\sqrt{\prod_{j=1}^4\sigma_j^-}\,s^{-2}\) field by field. This bound does not apply suppression to uncrossed fields. The event can be omitted on the right only after retaining \(s\le s_*\) as a super-event.

## A concrete supplier

If \(\nu_>(s\le u)\le Q u^p\) for all \(\delta\le u\le s_*\), then integration of \(s^{-2}=s_*^{-2}+\int_s^{s_*}2u^{-3}du\) on that sublevel event yields
\[
 \mathbb E_{\nu_>}[\mathbf1_{E_-}s^{-2}]
 \le Q\Big[s_*^{p-2}+2\int_\delta^{s_*}u^{p-3}du\Big].
\]
A certified event-specific cumulative tail \(\nu_>(E_-\cap\{s\le u\})\) can replace the larger tail. For \(p>2\), extending the integral down to zero gives \(Q\frac p{p-2}s_*^{p-2}\). Thus the sign ratio stays bounded along any separately verified cutoff sequence with bounded \(\Pi_>Q\delta^{3p/4}\) and fixed \(p>2\). For \(p=2\) the finite floor gives \(Q[1+2\log(s_*/\delta)]\); for \(p<2\) retain the stated integral rather than using the divergent zero-floor formula. A finite certificate may instead use a finite increasing threshold table and one-sided upper step functions in this same integral. Neither an unweighted Wilson low-mode count nor a global average sign in a narrow \(\delta V\) regime establishes this tilted tail or controls \(\Pi_>\) on a general critical sequence.

## Exact local control

Run `python3 -I -B c14_reflected_low_four_tail_fixture.py`. A declared distribution with density \(4s^3\) on [0,1] saturates the zero-floor formula at \(p=4\). A rational atom control tests the inverse-square layer-cake endpoints and the loss from dropping a high attenuation that correlates with the low event. Neither is an interacting ensemble sample.
