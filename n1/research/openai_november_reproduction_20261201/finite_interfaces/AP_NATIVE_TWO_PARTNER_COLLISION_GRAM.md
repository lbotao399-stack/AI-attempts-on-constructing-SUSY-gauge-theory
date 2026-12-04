# Native two-partner strip: full endpoint Gram and a local subtraction test

Assume the original positive AP transfer \(e^{-aH}\), with lower energy shifted to zero, ordinary heat trace \(Z=\operatorname{Tr}e^{-TH}\), \(T=Na\), and the genuine Hermitian odd insertion \(W=2B/a\). Use the original coherent reflection and chronological convention. Fix midpoint origins \(s_j\), lag \(d=ra\), \(r\ge1\), \(d<\varepsilon\), and smear \(f(s_j,d)\) with \(s_j>0\), \(s_j+d<T/2\). There is never a coincident lattice insertion. This is a finite-cutoff test for a proposed native operator and declared contact family, not a Wilson bound or an assumed scalar counterterm.

Put \(W_t=e^{tH}We^{-tH}\) and \(X_f=a^2\sum f(s_j,d) W_{s_j+d}W_{s_j}\), with the earlier time on the right. These words are even. In the original time-ordered reflected pairing the positive Gram is the Hilbert–Schmidt Gram of \(M_f=Z^{-1/2}e^{-TH/2}X_f\). Equivalently each summand is the complete sandwich
\[
 Z^{-1/2} e^{-(T/2-s_j-d)H} W e^{-dH} W e^{-s_jH}.
\]
This follows by placing the negative-time reflected word, with its adjoint order, to the right of the positive-time word under the AP trace. In particular the exterior weights do not replace the AP heat trace, and an even word's Gram does not acquire an odd interchange sign. In an energy basis its entries are explicitly
\[
 (M_f)_{mn}=\frac{a^2}{\sqrt Z}\sum_{j,r,k} f(s_j,ra)
 e^{-(T/2-s_j-ra)E_m}W_{mk} e^{-raE_k}W_{kn}e^{-s_jE_n}.
\]
The sum over \(k\) is coherent and must precede the squared norm. Squaring individual paths through \(k\), omitting excited output or input, or inserting a zero-temperature projector would not be this reflected norm. The same Gram can instead be read as the original integrated four-mark transfer correlation, so energy eigenvectors are not required for a measurement. If infinite-dimensional, use Hilbert–Schmidt convergence as a hypothesis or an independent bound for the original kernel.

## Exact counterterm-family test

Let \(C_l(f)\) be a predetermined finite set of even native local contact insertions on smeared diagonal slots (possibly including normal derivatives of \(f\), and allowed operator-valued contacts with their actual ordering). For one or several target smears \(f_\alpha\), form the positive direct-sum vectors \(U=(M_{f_\alpha})_\alpha\) and \(V_l=(Z^{-1/2}e^{-TH/2}C_l(f_\alpha))_\alpha\). A single coefficient vector \(c\) is shared across all smears, as locality demands. If the allowed counterterms are Hermitian with real coefficients, take the real part of the Gram in the following test. With \(G_{lm}=\langle V_l,V_m\rangle\), \(b_l=\langle V_l,U\rangle\), \(D=\|U\|^2\), the complete squared reflected strip residual is
\[
 D-2\operatorname{Re}(c^\dagger b)+c^\dagger Gc,\qquad
 \min_c=D-b^\dagger G^+b .
\]
Here \(G^+\) is the Moore–Penrose inverse, and \(b\) lies in \(\operatorname{ran}G\) because any null linear combination of the \(V_l\) vanishes. In particular a lower bound on this residual excludes *every* choice in the declared family, not just a subtraction matching the vacuum. This minimization alone is not proof of physical locality, a cutoff-uniform estimate, or acceptable coefficient scaling. If the intended coefficients are independent of \(\varepsilon\), test that frozen vector across strips, not a new fit at each width. To prove extension, bound the full residual for one consistent local scheme and enough test smears (or positive norm domination), with \(a\to0\) first at fixed \(\varepsilon\), then \(\varepsilon\to0\). Separated-limit existence is a separate requirement.

For an outward-certified upper bound on a chosen \(c\), directly evaluate the original combined Gram contrast. If \(|\widetilde D-D|\le e_D\), \(\|\widetilde b-b\|_2\le e_b\), and \(\|\widetilde G-G\|\le e_G\), the error is at most \(e_D+2\|c\|e_b+\|c\|^2e_G\). These may be tight joint confidence bounds in the original normalized AP units; there is no stability advantage from inverting a near-null contact Gram. For a uniform lower bound when \(\widetilde G-e_G I\succ0\), complete the square with the lower matrix and upper ball on \(b\); for example \(\min_c\ge \widetilde D-e_D-(\|(\widetilde G-e_G I)^{-1/2}\widetilde b\|+e_b/\sqrt{\lambda_{\min}(\widetilde G-e_G I)})^2\). Near-null cases admit the direct certificate on a physically bounded coefficient domain; they are not thereby treated as exactly null.

## Endpoint energy truncation without discarding the collision channel

For supports satisfying \(s_j\ge \sigma>0\) and \(T/2-s_j-d\ge\sigma\), every strip sandwich has \(M_f=e^{-\sigma H}\widehat M_f e^{-\sigma H}\), where \(\widehat M_f\) has both outer buffers shortened by \(\sigma\) and identical middle \(e^{-dH}\), normalization, weights and operator order. A contact subtraction located in the same interior admits the identical shortening (no middle evolution is created for its local insertion). Apply it to the *combined* residual \(M\). If \(P_\Lambda=1_{[0,\Lambda]}(H)\),
\[
 0\le\|M\|_{HS}^2-\|P_\Lambda M P_\Lambda\|_{HS}^2
 \le e^{-2\sigma\Lambda}\|\widehat M\|_{HS}^2.
\]
In the energy basis the omitted indices have \(E_m+E_n>\Lambda\), proving the estimate without a change of trace or an infinity-norm assumption on \(W\). A bound on the shortened residual norm must still be proven or measured. In contrast the intermediate state \(k\) only carries \(d\ge a\to0\); this estimate does not suppress that channel. Test the interior energy tail or keep it complete. This is precisely where a same-side collision can survive after singleton or vacuum checks.

The accompanying replay passed 3,122 exact checks. It verifies the heat-sandwich/trace identity in an even word with two odd off-diagonal insertions, evaluates finite ridge-free local Gram projection, and independently checks exact endpoint truncation with rational Boltzmann factors; all data are model inputs, not a native gauge run.
