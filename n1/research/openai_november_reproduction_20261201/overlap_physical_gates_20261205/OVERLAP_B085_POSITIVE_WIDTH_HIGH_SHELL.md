# Positive-width overlap high shell on genuine near-flat blocks (B08.5)

This note keeps #325's original positive-width Gaussian and source contacts. Set \(B=b^{-1/2}Q\), \(P=Q^TQ\), \(c_b=(1-b^{-1})/2\), \(b=3^j\ge3\), and \(A=D+\alpha P\), \(\alpha=(bc_b)^{-1}\asymp b^{-1}\). On a fixed fine background, Gaussian elimination of the *literal* positive-width kernel, when the pivot is invertible, gives the coarse quadratic Dirac matrix \(c_b^{-1}I-c_b^{-2}BA^{-1}B^T\). It is not the logarithm after gauge-fiber integration. Arbitrary source tags can be kept in the Gaussian completion without changing \(A\); when singular, retain the unnormalized Pf/cofactor polynomial rather than divide. No change to physical Ward matching or denominator.

## High-shell least singular value at the correct scale

Let \(Q_f,P_f\) denote flat rooted block average and projection. The Neumann path Poincare inequality on every side-\(b\) hypercube gives \(\|u\|\le Cb\|\nabla u\|+\|P_fu\|\) by summing over blocks, with the full AP seam handled by a consistent representative inside each block. The flat half overlap has \(\|\nabla u\|\le C\|D_fu\|\): its Fourier squared singular value is \((1+B_p/R_p)/2\), \(B_p=-1+\sum_\mu(1-\cos p_\mu)\), \(R_p^2=B_p^2+\sum\sin^2p_\mu\). This vanishes only at \(p=0\), is comparable to \(|p|^2\) there, and saves a uniform constant against \(\sum(1-\cos p_\mu)\) on the compact complement. If the fine links in a gauge satisfy max fundamental distance from \(I\) at most \(\delta\), then \(\|D-D_f\|\le C\delta\) by a uniform negative-kernel square-root contour (free Wilson kernel gap persists, with hopping difference \(O(\delta)\)), and \(\|P-P_f\|\le C b\delta\) by product telescoping along true rooted paths of length \(O(b)\) and Cauchy–Schwarz of normalized block averages. Consequently for \(\delta\le c/b\),
\[
 \|u\|\le C\big(b\|Du\|+\|Pu\|\big).
\]
The constants are independent of \(N,b\) within this cap.

The GW identity gives \(\operatorname{Re} D=D^\dagger D\), so with \(f=Au\),
\[
 \alpha \|Pu\|^2\le \operatorname{Re}\langle u,f\rangle\le\|u\|\|f\|.
\]
Inserting \(\|Du\|\le\|f\|+\alpha\|Pu\|\) in high-shell Poincare then yields \(\|u\|\le Cb\|f\|+C\sqrt{b\|f\|\|u\|}\), hence \(\|A^{-1}\|\le Cb\). This is a least-singular-value gap at \(b^{-1}\), stronger than the elementary real-part estimate at \(b^{-2}\).

Uniform exponential fine-scale locality of the overlap kernel on this cap follows by the gapped finite-range Wilson kernel and analytic square-root contour. If \(\varphi\) is \(s\)-Lipschitz in fine graph distance, the Schur bound for the overlap part under conjugation is \(Cs\) for small \(s\); the projection term is supported within side-\(b\) blocks with row/column absolute norm bounded uniformly, giving \(\alpha Csb e^{Csb}\le C's\) when \(s\le c/b\). Neumann inversion at \(s=\varepsilon/b\) now gives the weighted operator bound \(\|e^\varphi A^{-1}e^{-\varphi}\|\le Cb\). For two sets of source cells a distance \(r\) apart between their underlying fine block supports,
\[
 \|\mathbf1_X B A^{-1}B^T\mathbf1_Y\|\le C e^{-\varepsilon r/b}.
\]
The physical \(b^{-1/2}\) source factors on both ends remove the apparent \(b\) prefactor. Gauge covariance lets one use any gauge in which the cap holds. For a *box* internally in such a gauge, the fine links can be copied inside and set to identity outside in that gauge; the same invertibility and coarse-normalized locality hold for the completed comparison background. If the actual exterior is uniformly gapped for its Wilson sign kernel, polynomial approximation to that sign also yields exponentially local field dependence of \(D\) when the two fine histories agree on the buffered box. It is insufficient to assume that merely because the replacement cap has that gap.

## Actual exterior: a precise unresolved source-relative step

For arbitrary fixed actual exterior, retaining a real regularizer \(\epsilon>0\) in the high-shell pivot \(A_\epsilon\), the exact physical source solution \(u=A_\epsilon^{-1}B^T\eta\) satisfies
\[
 \|Pu\|\le \alpha^{-1}b^{-1/2}\|\eta\|,\quad
 \|Du\|^2+\epsilon\|u\|^2\le C\|\eta\|^2 .
\]
These follow from the full positive real-part identity and are independent of exterior, \(\epsilon\), and box size. In particular the physical compressed response has uniform operator norm, even without controlling hidden high-shell directions. The same is true after averaging whenever the relevant positive law is the *same* law. But cutting the spinor off in a near-flat comparison box introduces the actual boundary commutator \([D,\chi]u\) (plus \(\alpha[P,\chi]u\), zero for a block-constant cutoff) and exterior field-dependence term. Weighted cap resolvent suppresses those terms by \(\exp(-cR/b)\) at distance \(R\); a naive estimate of their norm uses \(C\epsilon^{-1/2}\|\eta\|\), which is not uniform as the auxiliary regularizer is removed. Nor can a local weak-field cap estimate alone stand in for this control under the actual Pf/cofactor integration. To complete B08.5 one needs a boundary source norm bound, for instance a representation of the *actual contracted residual* in the controlled \(D/P\) energy norm, or a genuine source-weighted distribution bound on the deficient high-shell singular values. This note proves only the near-flat comparison gap and exact global energy bounds; it neither asserts thermal probability for the cap nor identifies the interacting physical soft coefficient.


## Sharp obstruction using only GW accretivity and retained contact

An exact two-direction model shows why the globally valid energy estimates above cannot replace exterior control. Let \(\gamma=\mathrm{diag}(1,-1)\), \(P=\mathrm{diag}(1,0)\), \(q=(1-\sqrt{1-4s^2})/2\), and \(D_s=\left(\begin{smallmatrix}q&s\\-s&q\end{smallmatrix}\right)\) for \(0<|s|<1/2\). Then \(D_s^\dagger=\gamma D_s\gamma\) and \(\operatorname{Re}D_s=D_s^\dagger D_s\) exactly, since \(q^2+s^2=q\). For \(A_s=D_s+\alpha P\) one has
\[
 (A_s^{-1})_{11}=\frac q{q^2+\alpha q+s^2}=\frac1{1+\alpha}
\]
for every \(s\ne0\). For \(s=0\), the same physical compression via \((A_0+\epsilon I)^{-1}\) tends to \(1/\alpha\). The perturbation in \(D\) tends to zero at rate \(|s|\), while the physical compressed \(BA^{-1}B^T\) has an order-one jump after multiplying by \(1/b\) when \(\alpha=(bc_b)^{-1}\). This model violates no stated energy or GW algebra; finite Majorana reality can be imposed by doubling equivalent spin blocks. It is not a claimed realization by the actual gauge action. It locates the control needed in the real problem: a near-hidden exterior high-shell pole can amplify an arbitrarily small connection. True unnormalized Pf/cofactor weights can suppress such poles (the pivot determinant here tends to zero), but a normalized inference needs a body-relative bound on their weight, not just polynomial no-pole continuation of raw rows.


## Physical low branch on the comparison cap

At a fixed fine gauge field in the cap, suppose the true vacuum is invertible first; all fixed-field effective identities involving the positive-width pivot extend by continuity of the uniformly gapped pivot. The literal unstripped Schur operator \(L_b(0)\) obeys the GW identity with \(d=c_b+b^{-1}\), either by the exact Gaussian inverse \(G=dI+BS_0B^T\) or direct Schur algebra. In particular it is \(\gamma\)-Hermitian and \(L_b+L_b^\dagger=2d L_b^\dagger L_b\). For every normalized \(v\), the scalar real readout is \(d\|L_bv\|^2\), which is quadratic in the inverse on the *actual* tested branch, not identically zero on arbitrary coarse modes.

On the uniform near-flat completion, \(\|A-A_f\|\le C\delta\), \(\|B-B_f\|\le Cb^{1/2}\delta\), and gapped resolvent comparison gives
\[
 \|L_b(0)-L_{b,f}(0)\|\le Cb\delta,\qquad
 b^{-1}\|\partial_m L_b(0)-\partial_m L_{b,f}(0)\|\le Cb\delta .
\]
For the second estimate use \(\partial_m A_m=I-D\) in both resolvents and \(\|A^{-1}\|\le Cb\); the spectator-free bare mass derivative is only this literal variation, and all joint source tags still belong to the original block generator. On a free coarse plane wave of momentum \(k\) with \(|k|\ll1\), the central alias in \(b^{-1}QS_0Q^T\) is of order \(|k|^{-1}\) and the other aliases have bounded contributions; hence \(\|L_{b,f}v\|\le C|k|\), and its chiral-even mass derivative in units \(bm\) approaches one. This alias assertion follows by the sinc weight bounds along each direction: outside the central alias at least one spatial/temporal component differs by \(2\pi n/b\), so the fine distance from zero is at least \(c/b\), and each multiplier after \(b^{-1}\) is bounded; the normalized squared alias weights sum to one. The literal positive-contact term is bounded. Consequently on the comparison cap the real scalar low-branch error is at most \(C(|k|+b\delta)^2\), and normalized slope differs from the free readout by \(O(b\delta)\). The plane wave is in the chosen cap gauge; it can equivalently be represented by parallel transport from the flat comparison trivialization. This is fixed-field conditional branch protection, not a statement about the interacting Wilsonian logarithm after integrating the physical exterior.
