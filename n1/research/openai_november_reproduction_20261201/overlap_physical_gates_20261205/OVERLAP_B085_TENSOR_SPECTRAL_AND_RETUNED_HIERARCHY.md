# Uniform fractional exponent and exact retuned normalization for nested overlap blocks

Original #325 half overlap, full AP, original bare tuned m=0 massless Pf normalization and positive retained Gaussian contact. No convergence of the ambient signed Ward denominator is assumed. Results here improve the previous finite conditional Haar spectral bound; roots and references apply only where actually certified.

## Edgewise degree, not total degree: uniform Haar exponent

Use duplicated edge endpoint rows \(E\), \(H-H_0=E^TL_{\mathrm{diag}}(U)E\), \(G_0=EH_0^{-1}E^T\), \(f(U)=\det(I+L_{\mathrm{diag}}G_0)\). The exterior is fixed and actual reference \(U_0\) has \(H_0\) invertible. Using Cayley variables relative to \(U_{0,e}\), multiply only rows belonging to edge e by its own adjoint denominator \(d_e=(1+|x_e|^2)^2\). The resulting polynomial has *per-edge* degree at most \(d_* = \max_e 4r_e=O(1)\), independent of k, since each determinant product chooses one entry from each such row. For fixed other links and a nonzero reference-edge evaluation \(f(U_{0,e},U_{\bar e})\), apply the previous finite-link Cayley radial sublevel proof to just this one variable, with normalization by that evaluation. For any \(0<q<\nu_*=3/(4d_*)\) it gives
\[
 \int_{SU(2)} |f(U_e,U_{\bar e})|^{-q}\,dU_e
 \le C_q\,|f(U_{0,e},U_{\bar e})|^{-q}.
\]
Exceptional slices with a zero reference-edge evaluation are harmless: each successive restricted numerator remains a nonzero polynomial by its value one at the fully referenced field; its zero set is Haar null. Tonelli and iteration through the exact product conditional Haar give
\[
 \int |f|^{-q}\,dU_I\le C_q^{|I|},\qquad
 \mathbb P_{\rm Haar}(|f|\le\epsilon)\le C_q^{|I|}\epsilon^q .
\]
No intermediate field is required to have positive physical Pf; this is an algebraic Haar disintegration whose original joint Pf density is multiplied only after the absolute integrand estimate. Thus no physical reference is changed or implicitly reselected on intermediate fibers. Logarithmic factors in the Wilson dyadic semigroup estimate are absorbed by choosing a slightly smaller q. The exponent is independent of block size k; constants are exponential in k and remain explicit.

A useful weighted local upper for the Woodbury adjugate follows from
\((I+B)^\dagger(I+B)\preceq2(I+B^\dagger B)\). The norm of its adjugate is a product of all but one singular value, so
\[
 \|\mathrm{adj}(I+L G_0)\|
 \le2^{r_0/2}\det(I+L G_0 (L G_0)^\dagger)^{1/2}
 \le 2^{r_0/2}\prod_e (1+C\|H_0^{-1}E_e^T\|_F^2)^{r_e/2}.
\]
The last bound is row Hadamard, using the bounded duplication degree \(\|E\|\) and edge local L. This replaces a worst-edge min singular condition by a sum of edge logarithmic costs. It combines without volume dimensions with the previous \(Q_0\) endpoint squares, the \(\log Q_1\) dyadic factor, and the actual local Pf conditional comparator.

For a list of exact source-row error terms \(X_j\) at rooted blocks with their native coefficients \(a_j\), \(0<q\le1\), the triangle/subadditivity criterion is
\[
 \mathbb E_{\rm original}\big|\sum_j a_j X_j\big|^q
 \le \sum_j |a_j|^q\,
 \mathbb E_{\rm original,\ exterior~j}
 [\mathbf1_{G_j} K_j+\mathbf1_{G_j^c}\mathbb E_{\rm original}(|X_j|^q\mid{\rm exterior~j})].
\]
Here \(G_j\) is the *actual* certified reference exterior event and \(K_j\) is its explicit conditional constant; no \(\ell^1\) summation after sign cancellation is inferred. In particular an unbounded set of poorly certified exterior rows cannot be discarded. In the good part one may combine the additive logarithmic repair cost, the \(C_q^{k_j}\) tensor factor and native spatial/temporal coefficient attenuation; the required sum is in the original measure at \(m_N=0\), not an auxiliary determinant denominator.

## Nested positive root anchors, and how to avoid replacing the physical normalization

For the actual coherent hierarchy, \(P_j=Q_j^TQ_j\), \(b_j=3^j\ge3\), \(\alpha_j=2/(b_j-1)\). Orthonormal composing root averages imply exactly \(P_{j+1}\le P_j\). In the positive physical Gaussian width
\[
 A_j=A_{j+1}+\alpha_j(P_j-P_{j+1})
                 +(\alpha_j-\alpha_{j+1})P_{j+1}.
\]
All differences are native-compatible nonnegative Dirac forms. Accretivity \(\ker A_j=\ker D\cap\ker P_j\) makes every finer pivot positive if the final pivot is positive, with no unphysical sign interpolation. Positive real shifts give monotone oriented Pf, including the singular endpoint by raw continuity. A single gauge read from the coherent finest-to-top rooted path makes all these projected transporters trivial simultaneously, without making the ambient microscopic Wilson kernel flat. If one changes actual links during a repair, this gauge must be interpreted on the common exterior or tracked separately; it does not turn an arbitrary repair into fewer microscopic link changes. The positive tower supplies same-field repair anchors, but no reverse bound on the successive normalized Pf ratios follows from these facts.

Avoid that reverse normalization problem for the projected high-shell fractional test by using the actual \(p_D=\mathrm{Pf}(CD)\) law directly. On its nonsingular support
\[
 A=D^\dagger K D,\qquad \operatorname{Re} K\ge I
\]
for \(K=D^{-\dagger} A D^{-1}\), because the exact GW relation gives \(\operatorname{Re} A\ge D^\dagger D\). Therefore
\[
 |\langle u,A^{-1}v\rangle|\le
 \|D^{-\dagger}u\|\,\|D^{-\dagger}v\|,
 \qquad \|A^{-1}\|\le\|D^{-1}\|^2.
\]
For \(q\le1/2\), a physical p(D) fractional high-shell moment can be saturated using \(p(D)\|D^{-1}\|\) once and positive interpolation. Apply the previous rank shift bound to a fixed-rank optimizer with shift \(1/\|D_0^{-1}\|\) if needed. This compares within the exact original conditional \(Z_{\rm phys}\); it does not require \(Z_A/Z_{\rm phys}\) or identify a p_A bare Schur cofactor with a p_D amplitude.

## Volume-independent physical source columns on a certified flat repair

Here the fixed exterior admits the true flat trivial AP reference D_f, and arbitrary candidate changes are restricted to k original links. Let \(\Delta=D-D_f\), \(R=D_f^{-1}\). The gap-free polynomial Wilson projector filter, applied in the **entire** complement of a growing distance mask around edited links, gives
\[
 \|\Delta\mathbf1_{\mathrm{dist}\ge s}\|
  +\|\mathbf1_{\mathrm{dist}\ge s}\Delta\|\le C e^{-cs}
\]
for all s. This uses the gapped flat reference only; candidate Wilson crossings are allowed. Consequently each entry obeys
\[
 |\Delta_{xy}|\le Ce^{-c(\mathrm{dist}(x,I)+\mathrm{dist}(y,I))/2}
\]
and \(\sum_{xy}|\Delta_{xy}|\le Ck^2\), uniformly volume. Flat AP massless columns and rows of R (and their fixed finite internal transforms) have uniform \(\ell^2\) norm from the \(V^{-1}\sum |p|^{-2}\) bound. Hence the doubly anchored operators \(R\Delta^\dagger R^\dagger\) and analogues are trace-class with norm \(O(k^2)\) by the entrywise product decomposition; the single anchored operators are bounded the same way. The earlier true local determinant comparison already gives the sharper \(p_D\le p_0 e^{Ck}\) with no \(k^2\) in its exponent.

Use the exact second resolvent \(D^{-1}=R-R\Delta R+R\Delta D^{-1}\Delta R\). For any vector u (possibly a candidate actual semigroup vector), define right \(v=\Delta R u\) and left \(w_y=\Delta^\dagger R^\dagger e_y\). Both source maps can include their real/charge closure. The norm of v and of each fixed required reference inverse partner \(RB v\) is at most \(C k^2\|Ru\|\). The squared sum over y of the analogous norms of \(w_y\) is \(O(k^4)\) by the just proved trace/Hilbert-Schmidt bounds. Apply the prior **nonisometric compatible** rank tilt with source vectors individually divided by these combined reference norm sizes, so each resulting tilt has \(O(1)\) reference trace cost. It implies raw
\[
 p_D |\langle w_y,D^{-1}v\rangle|
 \le C\, p_0 e^{Ck}
      \big(\|w_y\|+\sum_B\|RBw_y\|\big)
      \big(\|v\|+\sum_B\|RBv\|\big).
\]
Taking the squared sum over y and retaining the two regular second-resolvent terms gives
\[
 p_D\|D^{-1}u\|_2\le C_k e^{Ck}p_0\|R u\|_2 .
\]
The adjoint argument is identical by normality/charge and the corresponding reference adjoint columns. This uses genuine source saturation and outputs the whole physical source column, not merely one projected reference output; the infinity loss \(\|D_f^{-1}\|\sim N\) is absent.

Take u a native fixed coordinate-supported reader and \(v_s=\gamma e^{-s|H|}\Pi_\pm E^T e_j\) the actual candidate semigroup vector, whose reference inverse norm is controlled by the preceding flat low-mode plus high-frequency Duhamel estimate \(w(s)\). The exact \(A\) energy factorization yields, for \(q\le1/2\),
\[
 p_D\left(\int_0^\infty|\langle u,A^{-1}v_s\rangle|ds\right)^q
 \le C_k e^{Ck} p_0
       \left(\int_0^\infty w(s)ds\right)^q.
\]
Indeed use the two raw physical column estimates and multiply by \(p_D^{1-2q}\), bounded by the original relative physical-body upper. The tensor-Haar estimate for \(w\), with any \(q<\nu_*\) to absorb the logarithm, and the true local reference-cap lower give an original \(Z_{\rm phys}\)-normalized conditional estimate without global \(N\)-scale inverse loss. It remains restricted to a certified flat exterior and projected high-shell pair; arbitrary higher spectators require full exterior-power saturation with the exact coupled source, not multiplication by independent inverse factors. The pair has no Ward-sign claim.

## Exact physical toron no-go for pointwise hierarchy normalization

On a flat temporal SU(2) toron \(\theta=\pi/2+\eta\), the charged adjoint phase cancels AP at \(\eta=0\) while the Wilson sign remains uniformly gapped. The physical body vanishes to order four in \(\eta\). Every physical zero mode is covariantly constant (with the allowed AP twist), so the true rooted mean in *any one fixed b-block B* captures it injectively. Thus even the single-block compatible positive tilt \(D+\rho P_B\), rank at most twelve, is invertible at the resonance by its accretive kernel formula. Its Pf remains strictly positive while \(p_D\to0\). Consequently
\[
 \frac{\mathrm{Pf}(C(D+\rho P_B))}{p_D}\asymp c_{N,b,\rho}|\eta|^{-4}
\]
for fixed N,b and \(\rho>0\). The same applies to the full nested positive pivots. On this explicit one-parameter flat toron slice the p_D-weighted \(r\)-th moment of that ratio diverges for \(r\ge5/4\); it is not a claim about full Haar integration. This proves that neither positive tower nor local support of a tilt grants a configurationwise transfer back to the original retuned normalization. The actual p_D saturated conditional argument above bypasses this false inference; ambient exterior coverage and signed Ward normalization remain open.

**Admitted-collar scope.** The production adjoint-overlap gauge weight has a hard admissibility collar with a globally uniform Wilson donor gap. Wilson donor crossing/tensor small-ball generalizations address broader candidate families only; inside the production collar a fixed-rank Wilson determinant comparison can use that gap directly. This does not give any gap for the massless physical Dirac operator or equate the physical and nested positive Pfaffian normalizations.
