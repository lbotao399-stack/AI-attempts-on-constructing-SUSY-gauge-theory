# Exact density transgression for the literal unstripped Gaussian overlap

On each fixed fine gauge background use actual positive-width Gaussian block \(B=b^{-1/2}Q\), \(BB^\dagger=b^{-1}I_c\), massless half-overlap \(D\), \(c=(1-b^{-1})/2>0\), \(A=D+c^{-1}B^\dagger B\), and \(W=c^{-1}A^{-1}B^\dagger\). The eliminated-literal coarse quadratic is \(D_c=c^{-1}(I-BW)\). These are the fixed-field original operators in the `OVERLAP_B085_POSITIVE_WIDTH_HIGH_SHELL.md`; not the log of a gauge-integrated action, not strip-matched or changed source. \(B\gamma=\gamma_c B\). Put \(d=c+b^{-1}\), \(\Gamma_f=\gamma(1-2D)\), \(\Gamma_c=\gamma_c(1-2dD_c)\). Coarse GW with parameter d holds in the exact unstripped formula (positive-width note, via Gaussian inverse or Schur algebra). Its fixed-field derivation extends to fine zero modes with invertible A. No inverse D is used: the direct coarse GW calculation below applies even to protected zero modes.

## Exact intertwining and eliminated complement

\(DW=B^\dagger D_c\) and \(BW=I-cD_c\). From GW, \(D\Gamma_f=-\gamma D\) and \(D_c\Gamma_c=-\gamma_cD_c\). Thus for \(E_0=\Gamma_fW-W\Gamma_c\) one has \(DE_0=0\). Also \(B\Gamma_fW=\gamma_c[I-(c+2b^{-1})D_c]=BW\Gamma_c\) by the coarse GW relation, so \(BE_0=0\). Invertible A forces \(E_0=0\). The full-rank polar isometry \(\Omega=W(W^\dagger W)^{-1/2}\) still intertwines, since \(W^\dagger W\) commutes with \(\Gamma_c\). Its lower singular before normalization is at least \(b^{-1/2}/(c\|A\|)\).

Write \(P_K=I-bB^\dagger B\), \(K=\ker B\). Then \(\ker W^\dagger=A^\dagger K\), and \(L=A^\dagger|_K=D^\dagger|_K\). It has lower singular bound \(\|(A^\dagger)^{-1}\|^{-1}\) and \(\Gamma_f L=-L\gamma|_K\) by adjoint fine GW. Its polar \(\Psi\) is isometric onto the orthogonal eliminated complement and still intertwines with \(-\gamma|_K\). No perturbation argument or comparison to a free topological phase is used for this eliminated subspace.

## Exact current and scope of locality

Let \(I_c=\sqrt b B^\dagger\) denote the coarse-to-fine isometric embedding (here the symbol is an embedding, not the identity). With \(\Psi\) extended by zero on \(K^\perp\), \(U=\Omega I_c^\dagger+\Psi P_K\) is fine unitary, and
\[
Q_0=I_c\Gamma_c I_c^\dagger-\gamma P_K,\qquad
\Gamma_f=UQ_0U^\dagger,\qquad
\Gamma_f-Q_0=[U,Q_0U^\dagger].
\]
For the literal spin-independent block, \(\operatorname{tr}_{s,c}\gamma P_K(x,x)=0\) at every fine site. The diagonal trace of \(I_c\Gamma_c I_c^\dagger\) distributes the true coarse diagonal trace throughout its own block; it sums back to that trace because the rooted averages have disjoint blocks and \(I_c^\dagger I_c=1\). Moving those finite block weights to the coarse anchor yields one additional finite-support block current. A real antisymmetric fine-to-fine current for the commutator part is the real part of the traced kernel product minus the reversed product; route its pair fluxes along shortest AP-compatible periodic graph paths. This gives the full four-dimensional fine-minus-anchored-coarse divergence, with the common factor of one-half for the chiral charge density if used. Uses actual endpoints, not just equality of integrated index. A spatial-only current at fixed time does not follow absent a slice identity.

On a fixed-width domain with verified uniform gap of A and Wilson sign gap, all operators have exponentially decaying kernels and their polar normalizers retain exponential locality by weighted resolvents for positive operators. For L, apply the functional calculus to \(P_K A A^\dagger P_K+(I-P_K)\) then restrict to K. The existing genuine near-flat gap \(\|A^{-1}\|\le Cb\) verifies a nonempty native fixed-width domain. For running b no volume-independent polar rates follow from the fixed-width argument unless the b dependence is tracked. Uniform gap on the complete physical collar, localization of the true density after gauge-history integration, and thermal static covariance are still open. Full C15 is not closed and no reviewed score is changed.

Independent finite-field algebra premortem: mod 1009 verify \( \Gamma_f W=W\Gamma_c,\ W^\dagger A^\dagger K=0,\ \Gamma_f A^\dagger K=-A^\dagger K\gamma_K\) on three 4×4 two-site rational GW fixtures with \(BB^\dagger=1/2\), fine block \(D_i=(\begin{smallmatrix}q_i&s_i\\-s_i&q_i\end{smallmatrix})\) and \((q_i,s_i)\) selected from \((0,0),(1/5,2/5),(9/25,12/25),(16/25,12/25)\). Includes one true fine zero-mode fixture. The identity is analytical; these finite algebra checks do not test the interacting measure.

## Direct coarse GW calculation without invertible fine D
Since \(\gamma\)-Hermiticity holds for D and A, it descends to \(D_c\). Write \(F=A^{-1}\), \(T=BFB^\dagger\) and \(h=b^{-1}\). The original identity \(\Re D=D^\dagger D\) after multiplication by \(F^\dagger,F\) gives
\[
 \Re F-c^{-1}F^\dagger B^\dagger B F
 =(I-c^{-1}B^\dagger BF)^\dagger(I-c^{-1}B^\dagger BF).
\]
Compress by B and \(B^\dagger\), using \(BB^\dagger=hI\), to obtain
\[
 \Re T - c^{-1}T^\dagger T
 = h\, (I-c^{-1}T)^\dagger(I-c^{-1}T).
\]
Since \(D_c=c^{-1}(I-c^{-1}T)\), this is \(\Re D_c=(c+h)D_c^\dagger D_c\) upon expansion, proving the claimed GW identity. The sharper regularized/gauge-history comparisons are independent of this fixed-field identity.

## Verified whole-support first-step specialization and relation to prior work

For the literal first ratio-three step, the link paths are the increasing-coordinate corner tree and the concrete cell row is \(Q(x)=R(\gamma_x)/9\). This is specified in the canonical main `uv20_exact_blocking.md` and proved in the draft's `overlap/C01_FIRST_PHYSICAL_GAP.md`. The base pivot is precisely \(A=D+Q^\dagger Q\) since \(b=3,c=1/3\). C01 proves the full support adjoint plaquette cap \(1/60\), free-neighbor transport error \(<1/8\) in the true block frames, and a uniform real-part pivot bound \(A\ge_{\rm Re} 1/360000\) (independent of a possible zero of D). Thus for this first blocking the polar operators and exact divergence above hold on **the entire original collar**, including torons, AP seam and fine zero modes. No extra gauge-field restriction or reshaping of the gauge probability is required. This uses, rather than re-claims, prior native first-gap credit; it does not give the same gap for a depth-j Gaussian or the gauge-integrated terminal operator.

The resulting current is an **independent direct operator certificate** for the existing projection-path transgression in `2026-12-07-0012-c15-local-index-transgression.md`, not the first proof of density divergence. Explicitly \(\tau=(bc)^{-1}\) and \(K_b=\tau(1+\tau)QA^{-1}Q^\dagger-\tau I=I-dD_c\). Therefore the older embedded projector \(\Pi_-+\gamma Q^\dagger K_bQ\) is exactly \((I+Q_0)/2\) with \(Q_0\) above. Apply the same quaternion-normalized trace and fixed background subtraction to both sides. This identifies the original endpoint; the new polar formulas also explicitly split off the atomic eliminated chirality. No full thermal covariance or reviewed score follows.
