# Exact SU(2) composed-shell thermal wave and mass-jet anchors

Use the actual flat Wilson–Majorana block from #157 at dcca26f87e9dd50114da3be53f0aa06591ec14cc, \(L=3^d\), the normalized collapsed composed contact \(c_L=(1-1/L)/2\), and thermal antiperiodic temporal/spatial periodic gauge-and-matter convention. The Dirac matrix defined below is the two-leg coefficient of the **zero-background retained Gaussian** in the actual source-preserving block, not an inverse of the full signed interacting two-point function. There is no modification of the physical source rows or Berezin convention.

## 1. Paired physical probe frequencies rather than one common q

On the same-side SU(2) Wilson lattice, a nonzero temporal AP fermion frequency is \((2k+1)\pi/N'\); a temporal periodic gauge frequency is \(2\pi j/N'\). They cannot coincide modulo \(2\pi\) (integer parity). The November chiral construction's same-frequency proof instead uses its gauge lattice at twice the matter resolution. For the same-side Wilson route, freeze two related prescribed finite probes: \(q_f=\pi/N_0\) and \(q_g=2 q_f\) at the reference side \(N_0\). On successive odd refinements/volume rows choose their fixed physical or rescaled values consistently; a label carried from a coarser base has AP odd multiplier \(L^{a}\), while its doubled gauge partner has periodic integer multiplier \(L^a\). Never identify the two quadratic contractions just because both occur on the same history. In particular avoid \(q_g=\pi\) by taking the reference side sufficiently large if using a real sine fit.

For the original Wilson gauge action, use the real temporal sine probe on direction-1 links \(A_1(x)=\sin(q_g x_0) X/[2\sin(q_g/2)]\), with unit color \(X\). At a periodic nonzero/non-Nyquist grid frequency the forward difference has squared mean \(1/2\). Thus the scalar read \(2V^{-1}\partial_h^2 S_W(\exp(ihA))|_0=1\) in the standard price \(d^2/2\). This fixes the exact finite gauge coefficient scale separately from the fermion read.

## 2. Exact physical flat Schur two-leg at m=0

At a real flat field, the #157 retained physical Majorana Dirac matrix (the coefficient multiplying the original charge matrix) is
\[
 D'=c_L^{-1}
 -L^{-1}c_L^{-1}Q_L(D_W+L^{-1}Q_L^T c_L^{-1}Q_L)^{-1}Q_L^T c_L^{-1}.
\]
For the AP axial block and \(m=0\), \(D_W\) is invertible and the same operator is exactly \([c_L+L^{-1}Q_LD_W^{-1}Q_L^T]^{-1}\) by Woodbury. All four spin components and all adjoint colors remain. Take coarse frequency \((q,0,0,0)\), with genuine thermal \(q\notin2\pi\mathbb Z\). The centered block kills every spatial nonzero alias of zero momentum and gives time weights
\[
 p_j=(q+2\pi j)/L,\qquad
 w_j=\frac{\sin^2(q/2)}{L^2\sin^2(p_j/2)},\quad 0\le j<L .
\]
The weights are squares of the centered normalized Fourier row, because the real transpose becomes its adjoint. The block covariance inverse on the temporal one-axis symbol is
\[
 D_W(0,p_j)^{-1}=\tfrac12[I-i\gamma_0\cot(p_j/2)].
\]
Use \(\sum_j\csc^2(x+j\pi/L)=L^2\csc^2(Lx)\), differentiated once, to obtain \(\sum w_j=1\) and \(\sum w_j\cot(p_j/2)=L\cot(q/2)\). Consequently
\[
 \boxed{D'(0,q)=(1-\cos q)I+i\gamma_0\sin q}
\]
exactly, for every literal composed \(L\) (not an expansion in q). The contact factor \((1-1/L)/2\) is essential: it restores the real covariance coefficient to \(1/2\) after the \(1/(2L)\) fine covariance, and fails if replaced by the direct large-L contact \(1/L\).

Define scalar temporal two-leg reads at the same probe,
\[
 A_q(m)=\operatorname{tr} D'(m,q)/12,\qquad
 W_q(m)=\operatorname{tr}\{\gamma_0[D'(m,q)-D'(m,-q)]\}/(24\,i\sin q).
\]
Here charge has already been canceled by the Dirac-coefficient convention and \(12=4\times3\) spin-color. Thus \(W_q(0)=1\) and \(A_q(0)=1-\cos q\). These differ from the signed Ward ratio; in particular \(A_q\) is not \(\mathfrak m\).

## 3. The exact composed relevant mass and its wave cross derivative

Let \(u=\cot(q/2)\). The second derivative of the cosecant-square sum, using \(f''=6f^2-4f\) for \(f(x)=\csc^2x\), gives
\[
 \sum_jw_j\cot^2(p_j/2)=L^2u^2+(L^2-1)/3.
\]
Differentiating the true covariance expression in the real bare mass at zero gives \(D'_m=D' [L^{-1}Q_L D_W^{-2}Q_L^T]D'\). Writing the two spin structures out yields
\[
 \begin{split}
 A'_q(0)&=L-\frac{4(L-1)[L+1+(2L-1)u^2]}{3L(1+u^2)^2},\\
 W'_q(0)&=-(L-1)+\frac{2(L-1)(L-2)}{3L}\sin^2(q/2).
 \end{split}
\]
Thus the cross derivative of the wave is not a small \(L\)-independent correction by itself. After the actual positive wave coordinate normalization, the free scalar mass read \(\widetilde M_q=A_q/W_q-(1-\cos q)\) satisfies
\[
 \boxed{\widetilde M'_q(0)
 =L-\frac{2(L-1)(L-2)}{3L}\sin^2(q/2)\ge L(1-q^2/6).}
\]
This gives a strictly expanding relevant-mass **coordinate** at every small physical AP q. In the formal zero-momentum limit (not a physical AP mode), fixed \(m>0\) gives the exact mass map \(Lm/(1+Lc_Lm)\) and slope of the wave symbol \((1+Lc_Lm)^{-2}\). Both are consistent with the linear jets above. The proof may take the mass derivative at \(m=0\) because the finite AP fine modes have nonzero \(p_j\) and the normalized actual block has its own positive gap.

A positive post-push wave dial \(\chi=e^{-z/2}\xi\) sends the two-leg wave coefficient to \(e^{-z}W_q\), so \(\partial_z\log W_{\rm rescaled}=-1\) exactly **when the exact integration kernel is held fixed**. If the dial is inserted into the kernel at this level or changes the next-step physical rule, its feedback must be proved separately. For \(12V_c\) Majorana coordinates, \(d\chi=e^{6V_c z}d\xi\); with the complete Grassmann integrand and every original source/insertion pulled back, this exact change of variables preserves each original normalized signed moment and all its physical derivatives. It does not permit keeping an untransformed source polynomial or replacing the block's signed physical denominator by its coefficient at \(\xi=0\). In particular the original B08 Ward observables are invariant under a pure post-push coordinate dial, while the raw temporal two-leg coefficient is not.

The wave/mass anchors are under the actual free composed contact; a lower margin for the fully interacting normalized wave test, temporal-spatial wave anisotropy bounds, and the original signed Ward derivative remain separate inputs.
