# Signed marked shells: localized squared transport budget

Take the actual normalized marked shell maps \(T_i\) on a common history, on a direct sum of complete source/contact atoms. For an atom \(X\) use \(w_i(X)=e^{b_i|X|}(1+D_i(X))^6\), where \(D_i\) bounds the displacement needed for the first-shell frequency extrapolations. If \(L_i(Y,X)\) bounds the component operator norms, set
\[
S_i=\sup_X\frac{\sum_Y w_{i+1}(Y)L_i(Y,X)}{w_i(X)}.
\]
With \(F_{i+1}=T_iF_i,\ \widetilde F_{i+1}=\widetilde T_i\widetilde F_i\) and \(e_i=\|(T_i-\widetilde T_i)\widetilde F_i\|_{w_{i+1}}\), the exact telescoping bound is
\[
\|F_L-\widetilde F_L\|_{w_L}
\le \|F_0-\widetilde F_0\|_{w_0}\prod_{i<L} S_i
+\sum_{i<L}e_i\prod_{i<j<L}S_j .
\]
Bounded contiguous products, rather than one-step contraction of each unconditional partition function, are sufficient if the defects are summable. The same formula gives a cross-depth Cauchy criterion only if the final marks have been identified at a common scale and the incoming differences and transported tail actually vanish.

For a component represented by insertion followed by conditional integration, at each fixed exterior/coarse output use a positive normalized reference and the signed conditional marginal \(\rho_X\) on the variables tested by the atom. If it is normalized on that fiber, \(\|\rho_X\|_1\le(1+\|\rho_X-1\|_2^2)^{1/2}\). If the fiber normalizer is different from the actual one, its absolute ratio is an additional factor. Taking a uniform conditional bound (or an appropriate output-weighted operator bound) is essential; an unconditional marginal does not bound arbitrary output-dependent atoms. When the resulting positive geometry map is weighted-column contractive, a uniform squared budget \(\sum_i\sup_{X,\text{fiber}}\|\rho_{i,X}-1\|_2^2\) bounds the product by its half exponential. Unrepresented quotient/contact derivatives must instead enter \(L_i\) explicitly. Uniform \(O(1/\sqrt{\log N})\) localized error over \(O(\log N)\) shells gives a bounded product, not by itself a vanishing cross-depth error.

Sharp obstruction: independent two-point signed kernels \((1+a_i\sigma_i)/2,\ \sigma_i=\pm1,\ a_i>1\), preserve every vacuum exactly. A connected marked atom \(e^{-bL}\prod_{i=1}^L\sigma_i\) of unit starting support norm yields \(e^{-bL}\prod_i a_i\); its weighted amplification at shell \(i\) is exactly \(a_i e^{-b}\). Locality, support loss and normalized vacuum alone do not extend first-shell estimates. No physical Wilson marginal estimate, X2 closure or score claim is made.
