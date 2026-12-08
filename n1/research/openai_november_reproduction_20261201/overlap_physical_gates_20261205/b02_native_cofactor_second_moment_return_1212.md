# B02: two native cofactor insertions on sharp profiles and a two-step return test

Use the original literal massless adjoint-overlap measure at \(\beta=4\log N\), with actual collar, AP signs, both cuts and normalized Haar. Let \(A\) be the sharp profile union of [the native entropy estimate](b02_native_massless_profile_entropy_1112.md), with link radius \(O(1/N)\). Its pressure proof continues to apply if the raw Pfaffian factor in the profile numerator is replaced by a positive weight of size \(e^{O(V)}\) on \(A\), while the denominator stays the genuine massless partition.

At \(p_0=\operatorname{Pf}(CD)>0\), every nonunit singular value \(s>0\) of the massless normal overlap operator contributes at least \(s^2\) to \(p_0\). In detail, the charge antiunitary has square \(-I\) and intertwines \(D^\dagger\) with \(D\), so an eigenvalue \(\lambda\) has doubled complex multiplicity. The \(\gamma_5\) relation supplies \(\bar\lambda\), and the GW circle has only \(0,1\) as real eigenvalues. The positive Pfaffian is the square root of the absolute determinant in the standard normalization; hence \(p_0/s^2\le1\), including \(s=1\).

For any localized pair of residual columns \(L_e,R_e\) of uniformly bounded total Hilbert–Schmidt norm, consider the genuine native cofactor load
\[
 T_e=1+\||D|^{-1/2}L_e\|_{\rm HS}^2+\||D|^{-1/2}R_e\|_{\rm HS}^2.
\]
This includes the two-end local residuals at deep profile stars; any usage must separately verify that uniform residual bound. Write \(T_e=1+\sum_j w_j/s_j\) with nonnegative \(w_j\) whose sum is bounded. Cauchy–Schwarz and \(p_0/s_j^2\le1\) give \(p_0T_e^2\le C\) and \(p_0T_eT_f\le C\). Define these raw density insertions to be zero on the null set for the native measure, rather than differentiating across massless Pfaffian zero. The same normalized thermal pressure estimate now gives
\[
 \mathbb E_0[T_e^2\,1_A],\quad
 \mathbb E_0[T_eT_f\,1_A] \ \le e^{-cV\log N}.
\]
Polynomially many such terms or polynomial coefficient bounds do not change the exponential scale. This is a weighted estimate at literal zero mass; it does not change the gauge or fermion law.

## Return test in the original reflection kernel

Let \(K\) be the reversible conditional reflection operator under equal original half marginals \(\mu_0\), \(P_A\) multiplication by \(1_A\), and \(B_t=\{K1_A>t\}\). Markov's inequality and exact marginal stationarity give \(\mu_0(B_t)\le\mu_0(A)/t\). Pointwise conditional Cauchy–Schwarz gives \(|KP_A f|^2\le (K1_A)K(P_A|f|^2)\). Integrating on \(B_t^c\) or moving \(K\) across the inner product yields, respectively,
\[
 \|1_{B_t^c}KP_A\|_{2\to2}\le\sqrt t,\qquad
 \|KP_A\|_{2\to2}^2\le
    \operatorname*{ess\,sup}_{x\in A}K^2 1_A(x).
\]
For example \(t=e^{-cV\log N/2}\) makes both discarded mass and good-row operator bound exponentially small. The only uncontrolled operator block from \(A\) then lands in an explicitly rare **opposite** set \(B_t\). Reversibility gives the analogous adjoint statement. If \(K f=\lambda f\), then
\[
 |\lambda|\|P_A f\|_2\le\sqrt t\|f\|_2+\|1_{B_t}f\|_2.
\]
Thus a sizeable eigenmode seen on \(A\) must carry sizeable ordinary \(L^2\) mass on the opposite exceptional set.

This does not make the arbitrary-\(L^2\) cross block small. To see why the additional native two-step input matters, take an abstract reversible chain on \(A,B,C\) with masses \(\epsilon,\epsilon,1-2\epsilon\). Mix the swap \(A\leftrightarrow B\) (fixing \(C\)) with independent stationary averaging at a fixed probability \(\eta\in(0,1)\). Its direct \(A\)-block has norm \(\eta\epsilon\) and the invariant mass of \(A\) tends to zero, but the normalized \(1_A-1_B\) has eigenvalue \(-(1-\eta)\). This example is not a gauge-history counterexample; it only rules out a logical shortcut from the two one-step smallness inputs. The actual uniform two-step conditional return, or a replacement weighted operator estimate for the desired physical probes, still needs proof.
