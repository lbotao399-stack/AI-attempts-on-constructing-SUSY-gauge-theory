# Exact native shorter-clock criterion for a softened odd blade

Let \(T\) be the original positive physical transfer and \(O=O^\dagger\) the bounded [softened Clifford blade](ODD_MASSIVE_DRESSER_CHART_FREE_SOFT_WHITENING.md) (use its fixed Hermitian phase). Let \(Z=\operatorname{Tr}T^N\) and \(C(t)=\operatorname{Tr}(T^{N-t}O T^t O)/Z\), with the original ordinary AP closure. The [native equal-time lower bound](ODD_SOFTENED_MASS_NEAR_POLE_NATIVE_EQUAL_TIME.md) supplies \(C(0)>c_\eta\) on the near-pole strip, not automatically at positive \(t\).

Pair the transfer eigenvalues \(a\ge b\) in the trace and normalize the spectral weights of entries \(O_{ab}\) by \(Z C(0)\) (count the diagonal only once). The pair weight is \((a^N+b^N)|O_{ab}|^2\), with \(r=b/a\). Then
\[
 \frac{C(t)}{C(0)}=\int\frac{r^t+r^{N-t}}{1+r^N}\,d\mu,\quad
 \frac{C(0)-C(t)}{C(0)}=\int\frac{(1-r^t)(1-r^{N-t})}{1+r^N}\,d\mu .
\]
For integer \(1\le t\le N-1\), \(1-r^t\le t(1-r)\) and \(1-r^{N-t}\le1-r^{N-1}\). Thus \(C(t)\ge C(0)-t[C(0)-C(1)]\), with
\[
 C(0)-C(1)=\frac{\operatorname{Tr}(T^{N-1}[O,[O,T]])}{2Z}.
\]
Another sufficient route uses \(\mathcal D=\|[T^{1/2},O]T^{(N-1)/2}\|_{\rm HS}^2/Z\). Its ratio to \(C(0)\) integrates \((1-\sqrt r)^2(1+r^{N-1})/(1+r^N)\), which bounds the quadratic action of \(1-\sqrt r\). Hence \(C(0)-C(t)\le2t\sqrt{C(0)\mathcal D}\). In particular \(\mathcal D=O(L^{-2})\) gives a nonzero norm at clocks of order a sufficiently small constant times \(L\); \(t=N/3\) would require a corresponding trajectory-scale estimate.

One-step loss is an explicit native operator form without inverse powers of \(T\). Write \(T=A^{1/2} K A^{1/2}\), \(B=A^{1/2}T^{N-1}A^{1/2}\), \(X=A^{-1/2}OA^{1/2}\) and \(O^2=fI\). Then \(Z C(1)=\operatorname{Tr}(B X K X^\dagger)\). The equal-time trace is \(Z C(0)=\operatorname{Tr}(B(fK+Kf)/2)\), by cyclicity and reality. This exposes the fermionic conjugation \(X\) (the scalar Wilson weight inside \(A=vF\) cancels) and the need to control ordered neighboring-slice insertions in the actual physical positive \(B\), rather than just equal-time link gradients.

The last distinction is essential: tensor any positive gauge transfer with a two-state parity transfer \(\mathrm{diag}(1,e^{-E})\) and use the gauge-independent odd involution exchanging the states. Gauge gradient vanishes and \(C(0)=1\) but \(C(t)=(e^{-Et}+e^{-E(N-t)})/(1+e^{-EN})\). This comparator refutes an inference from equal-time mass and gauge gradient alone; it is not an assertion about the actual fermionic transfer. The needed one-step or fractional commutator estimate remains unproved on the native history.

## Uniform estimate on the fermionic half of the dressing

On \(|m|\lesssim\beta^{-1}\), the [canonical signed-mass transfer form](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) uses \(B_m=I+m+\Delta_R/2\), opposite-direction spatial differences in the pairing \(A_{\rm can}\), and \(F\) as two pairing exponentials around \(\det B_m\,\Gamma(B_m^{-1})\). On the complexified one-body Clifford space, \(S=\operatorname{Ad}_F\) is the product of two bounded pairing shears and the bounded diagonal action of \(B_m^{\pm1}\). \(S\) is positive Hermitian in the tracial inner product: on the full operator space \(\operatorname{Ad}_F\) has positive eigenvalues \(f_i/f_j\) in the matrix-unit basis, and the Clifford one-body subspace is invariant. All bounds are on this subspace, not on \(\|F^{\pm1}\|\) in full Fock space.

The difference of each shear from identity on an input \(w\) is bounded by the covariant nearest-neighbor difference norm of \(w\). The diagonal uses \(\|(B_m-I)w\|\lesssim |m|\|w\|+\|D_Rw\|\) and \(B_m^{-1}-I=-B_m^{-1}(B_m-I)\). Telescope the three factors, keeping the original \(w\) inside each difference, to find
\[
 \|(S-I)w\|\le C(|m|\|w\|+\|D_Rw\|).
\]
The same bound holds with \(S^{\pm1/2}-I\) by bounded divided differences on the uniformly positive one-body spectrum. Each softened row has norm at most one and squared covariant energy at most \((\eta L)^{-1}\operatorname{Tr}(K\Delta_RK)(a,a)\le C/(\eta L)\). Applying \(S^{-1/2}\) on the three exterior factors and telescoping gives the pointwise operator bound
\[
 \|F^{-1/2}O F^{1/2}-O\|_{\rm op}\le C_\eta(|m|+L^{-1/2}).
\]
This controls the actual fermionic conjugation in \(X\) without volume-size inverse metrics. It does not yet make the ordered \(B\)-weighted one-step form small relative to \(C(0)\) at the rate required for \(t\sim N\).

A power-two packet improves the fermionic term while retaining the other bounds. Use \(W_a^{(2)}=K^2(a,\cdot)\) in the softened frame and choose softening \(\eta L^5\). The spatial spectral-window event of [the native equal-time note](ODD_SOFTENED_MASS_NEAR_POLE_NATIVE_EQUAL_TIME.md) gives \(K^4(a,a)\succeq c L^5 I\) with probability at least one-half: four powers of the inverse contribute \(L^8\) on the low band, whose site spectral matrix is bounded below at order \(L^{-3}\). Thus the new blade still has \(C(0)\gtrsim1\). Its squared normalized covariant energy is at most \(C/(\eta L^2)\), since \(K^2\Delta_RK^2\preceq K^3\) with scalar diagonal bound \(O(L^3)\) in 3D. Consequently the pointwise fermionic conjugation error improves to \(C_\eta(|m|+L^{-1})\).

For the mean gauge-coordinate gradient use \(dK^2=-K(d\Delta_R)K^2-K^2(d\Delta_R)K\) and the same covariant endpoint split, with different powers on its two legs. Squared row bounds are \(O(L)\) and \(O(L^5)\) for \(K,K^2\); global sums of covariant energies are \(O(V)\) and \(O(L^3 V)\), respectively, by scalar heat domination. Each mixed term costs at most \(CL^5 V\) in the root-summed squared derivative. The polar derivative divides this by \(\eta L^5\), giving \(O(1/\eta)\) in the translation-invariant native state. Thus constant native equal-time mass, bounded mean kinetic gradient, and the improved fermionic conjugation error hold for one explicit observable on the same strip. The temporal-kernel part of the AP loss is still required.
