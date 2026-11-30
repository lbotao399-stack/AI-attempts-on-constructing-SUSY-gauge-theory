# Distinct analytic scope review of the full commutator bounds

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Reviewed author: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Input PR #238: d2523fc3f19e31023578dde473d782831036443c;
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.

**Decision: equations (9)–(22) pass at their stated scope.** I did not
contribute to this component's commutator derivation or constants.
This distinct internal AI analytic review certifies the complete
coefficient bounds, with no actual-electric relative domination,
physical band lower bound or positive row margin.

The coordinator /root contributed the ordered-hole simplification
and the sharper source-order estimate. The coordinator's separately
implemented 16-state calculation is consequently credited as a
separate implementation by a contributor, not as an author-independent
analytic review. This document supplies the latter role. It adds
zero primary groups, zero diagnostic groups and zero replay programs;
the existing two author and three checker replays remain five.

## 1. Full density ordering and the constant 157

I independently checked equation (9) by differentiating all three
factors of the original complete Gaussian density. Before the right
pairing conjugation, the determinant and exterior derivatives give
\[
\operatorname{tr}(B_m^{-1}D_i^jB_m)
-c^\dagger(D_i^jB_m)B_m^{-1}c
=\operatorname{tr}_{6N^3}[(D_i^jB_m)B_m^{-1}cc^\dagger].
\]
The canonical anticommutation relation supplies the scalar contact
in this identity. Right pairing conjugation changes \(c\) into
\(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\) and leaves
\(c^\dagger\) fixed. The left pairing derivative requires both
\(B_m^{-1}\) factors. The right pairing derivative keeps its original
creation order and minus sign. These are exactly the three lines
of equation (9).

The complete two-link derivative has support on three sites, hence
at most eighteen one-particle positions. Its matrix norm is at most
one. The singular-value bound is therefore eighteen for each
differentiated matrix. The complete linear canonical row has norm
at most the Euclidean norm of all its coefficients; with
\(\|A_{\mathrm{can}}\|\le3\), its relevant row factor is at most
\(\sqrt{10}\). The three terms in equation (9) are bounded by
\[
\frac{90}{(1+m)^2},\qquad
\frac{18\sqrt{10}}{1+m},\qquad 9.
\]
On the original mass window,
\[
90\left(\frac{2592}{2591}\right)^2
+\frac{288}{5}\frac{2592}{2591}+9
=\frac{5259577581}{33566405}<157.
\]
The adjoint gives the same norm for the opposite density order.
This is an inverse of the full positive one-slice canonical density,
with all occupations retained, not an inverse convolution or a
division by the original many-time Pfaffian.

## 2. Both propagated kernel terms and the electric coefficient

I checked the two kernel orientations in equation (13) by applying
Haar integration by parts to the entire right anticommutator.
It produces minus twice the right derivative of \(K\) and minus
the derivative of the full right source coefficient. The left
anticommutator supplies the other full source derivative with a
minus sign in the commutator. The exact relation
\(D_{i,U}^jK=-D_{i,V}^jK\) gives the displayed difference between
the right-divided source at \(V\) and the left-divided source at
\(U\). No density inverse is moved across either source. The
magnetic difference in equation (14) and both exterior transfers
in equation (15) follow in the same order.

Equations (16)–(18) retain the two distinct original source orders.
For annihilation sources the logarithmic density derivative occurs
on the right; for creation sources it occurs on the left. Their
complete four-output squared coefficient budget is
\[
2+\frac{20}{(1+m)^2}
\le 2+20\left(\frac{2592}{2591}\right)^2
=\frac{147795842}{6713281}<23.
\]
Applying the density norm separately to those two orders therefore
bounds the full derivative column by \(157\sqrt{23}\). Both cubic
products remain. With
\(|D_i^j\log K|\le\beta_N\) and
\(|D_i^j\log v|\le4\beta_N\), the two source-derivative columns
and the kernel-derivative difference total
\[
\left(12+\frac{314}{\beta_N}\right)\sqrt{23}
\]
per original site, direction and color. There are exactly \(9N^3\)
such terms. The triangle inequality bounds their complete sum;
it does not delete its mixed products.

Since \(\beta_N>14\),
\[
\left(12+\frac{314}{\beta_N}\right)\sqrt{23}
<\frac{241\sqrt{23}}7<166,
\]
where
\[
241^2\cdot23=1335863<1350244=166^2\cdot49.
\]
Thus the full electric kernel coefficient is strictly below
\(1494N^3\), as asserted.

## 3. Magnetic contraction and actual thermal scope

The original magnetic spin trace gives
\(2\delta_{(i,j),(k,l)}\) in each coherent block. Applying the
complete matrix norm only after summing its spatial and color
coefficients yields the factor in equation (20). The four-leaf
clover satisfies \(\sum_c|F_{ij}^{\,c}(x)|^2\le4\), so the
three spatial planes give
\[
\left(2+\frac{20}{(1+m)^2}\right)
\sum_{x,i<j,c}|F_{ij}^{\,c}(x)|^2<23\cdot12N^3=276N^3.
\]
Because \(276<17^2\), the two endpoint columns in the magnetic
kernel have total norm less than \(34N^{3/2}\).
The shifted coefficient in equation (21) is the electric bound
plus \(17N^{3/2}\). This remains an upper bound with the complete
electric–magnetic source retained.

Equation (22) agrees with the inherited full two-arc commutator
identity, including the ordered coefficient \(1/(4N^3Z_N)\),
both power sequences and every \(k=0,\ldots,t-1\).
Substituting equations (13)–(15) does not change the intervening
density or any physical state sum. It does not compare the scalar
kernel envelopes with the electric square in that same thermal
form. Neither surviving propagated commutator vanishes because
the separately traced coincident contact has zero centered
derivative.

Accordingly the actual \(A+C\) lower margin, shifted-square band
domination, signed endpoints and original small-ratio alternative
remain unproved. The actual \(N^3Z_Nc_2(t)\), both histories,
all Wilson and source contacts, original Pfaffian polynomials,
Ward and ledger remain unchanged. New completion credit is zero;
reviewed score is \(1011/25=40.44\).

## 4. Frozen byte bindings

I independently matched all seven complete input copies in the
provenance to their paths, lengths and Git blobs in the complete,
nontruncated pinned PR #238 tree. The receipt records the complete
64-occupation author calculation and the exact constants. This
review reads and binds that receipt; it adds no author replay.

| File in the packet | Bytes | SHA256 |
| --- | ---: | --- |
| [commutator/full_density_propagated_commutators.md](../commutator/full_density_propagated_commutators.md) | 15165 | 33ca1a306178050af0b1b9b06ed89435ad187a521e799b49b745e583e7fbe255 |
| [commutator/verify_full_density_propagated_commutators.py](../commutator/verify_full_density_propagated_commutators.py) | 17608 | 4283af87660d3677754d1ed4239aca0770251f060735a086909ba2363de3d91e |
| [commutator/source_provenance.json](../commutator/source_provenance.json) | 3540 | 8f60a66a7dabfd5ebe539bf58a0b320e414dd77bd4880b544be757b1791731b3 |
| [commutator/full_density_propagated_commutators_receipt.json](../commutator/full_density_propagated_commutators_receipt.json) | 14850 | 11fbc53658ba4b2de06abcea73d496ea73b99743bede6826a81a7c9ed199a272 |
