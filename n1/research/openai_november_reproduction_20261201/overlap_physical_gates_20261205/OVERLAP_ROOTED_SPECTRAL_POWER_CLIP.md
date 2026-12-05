# Rooted spectral-power clipping for the original first overlap source pressure

This supplies a genuine hard/intermediate first-source estimate below the moderate Weyl window. It uses the previous exact chiral lower-grade formula in overlap_original_lower_grade_chiral_soft_pressure_2026-12-05.md, with the same original AP overlap \(D\), rooted selected terminal \(Q\), strict finite scalar-site anchor \(W=J^2\) (diagonal in sites on its chirality blocks), and true zero-mode saturation. Assume the existing uniform trace/norm bounds on this anchor and fixed terminal rank. No inverse is put on exact bare zero modes. Neither the Ward weight nor the conditional shell law is changed.

## Local spectral-power decomposition determined by the actual donor

Set \(A=D^\dagger D\), \(S=(D^\dagger-D)/2\); these commute, \(S\) reverses chirality, and \(\|Sv\|\le\|Dv\|\). On nonzeros the odd inverse part is \(S A^{-1}\). For \(0<\tau\le1\), integer \(p\ge1\), set \(B_\tau=\tau^2(A+\tau^2)^{-1}\) and
\[
 C_{\tau,p}=S\sum_{j=0}^{p-1}\tau^{2j}(A+\tau^2)^{-j-1},\qquad
 R_{\tau,p}=S A^{-1}B_\tau^p\quad\text{on the nonzero subspace, and zero on }\ker D .
\]
The sum and residual add exactly to the actual complementary odd inverse and both annihilate \(\ker D\). Thus \(L_0\) in the rooted chiral pressure is the plus-minus block of \(C_{\tau,p}+R_{\tau,p}\), with no modified source action. The unweighted clip norm is \(\le \sqrt p/\tau\), from the pointwise bound \(\sigma^{-1}[1-(1+\sigma^2/\tau^2)^{-p}]\le\min(\sigma^{-1},p\sigma/\tau^2)\).

The important estimate is weighted:
\[
 \|e^{\kappa f} C_{\tau,p} e^{-\kappa f}\|\le C\sqrt p/\tau,\qquad
 \kappa=c\tau/\sqrt p ,
\]
for every 1-Lipschitz counting-graph \(f\), uniformly in \(N\). To see it, write \(X^\kappa=e^{\kappa f}Xe^{-\kappa f}\). True donor exponential locality (marked_locality.md and the literal mixed sign-resolvent note) gives \(\|D^{\pm\kappa}-D\|+\|S^\kappa-S\|\le C\kappa\), uniformly for small \(\kappa\) by Schur. Because \(A^\kappa=(D^{-\kappa})^\dagger D^\kappa\),
\[
 \Re\langle v,A^\kappa v\rangle\ge \tfrac12\|Dv\|^2-C\kappa^2\|v\|^2,\quad
 |\Im\langle v,A^\kappa v\rangle|\le C\kappa\|Dv\|\|v\|+C\kappa^2\|v\|^2 .
\]
Choose \(C_0\) large so \(L=A^\kappa+C_0\kappa^2 I\) has numerical range in a fixed right sector and \(\Re L\) controls \(\|Dv\|^2\). The exponential \(e^{-zL}\) is a contraction in a fixed sector about the positive real axis, by accretivity of \(zL\) and differentiating the ordinary semigroup norm. Cauchy on a disk of radius comparable to \(u>0\) around \(u\) gives \(\|L e^{-uL}\|\le C/u\). Apply \(\|Dg\|^2\le C\Re\langle g,Lg\rangle\) at \(g=e^{-uL}v\). This yields \(\|S^\kappa e^{-u A^\kappa}\|\le C(u^{-1/2}+\kappa)e^{C_0\kappa^2u}\).

For \(j=0,\ldots,p-1\), the Gamma-integral representation of \((A^\kappa+\tau^2)^{-j-1}\) now bounds the \(j\)-th weighted summand by
\[
 C\left(\frac{\Gamma(j+\tfrac12)}{\tau\, j!}+\frac{\kappa}{\tau^2}\right)
\]
with a common bounded factor from \((1-C_0\kappa^2/\tau^2)^{-(j+1)}\). Summing gives \(C\sqrt p/\tau\), as claimed. This argument uses positivity of the actual overlap \(D^\dagger D\), not a Wilson stencil approximation or a smooth gauge probability assumption.

## Native rooted source and same-shell budget

The kernel of the clip is thus \(\le C(\sqrt p/\tau)e^{-c \tau d/\sqrt p}\). A true fine column of the normalized rooted \(Q\) has norm at most \(C b^{-2}\). Summing the 4D exponential gives every column of \(Q C_{\tau,p}\) norm at most \(C b^{-2} p^{5/2}\tau^{-5}\), independently of the cutoff. The rooted row can have the actual gauge-dependent unitary phases; this is only an amplitude bound and makes no independence assumption. Since \(K_-^{\rm reg}\preceq W_-\) and \(W_-\) is the original site-diagonal anchor, the squared first-pressure norm obeys
\[
 \|Q C_{\tau,p}(K_-^{\rm reg})^{1/2}\|_{\rm HS}^2
 \le C(\operatorname{Tr}W)b^{-4}p^5\tau^{-10}.
\]
For a general bounded-trace **nonlocal** anchor this columnwise \(b^{-4}\) improvement does not follow; use its actual site diagonal here or prove a separate locality bound. For the actual zero-fiber dressed row \(V_+=Q|_{H_{+,*}}-U W_{00,+}^{-1}W_{01,+}\), its difference from \(Q|_{H_{+,*}}\) costs squared Hilbert–Schmidt norm \(\le 2\|W\|e_1(X_{\rm null})\), by the earlier true null Schur estimate. Since \(C_{\tau,p}\) annihilates exact zero modes, the undressed term is just \(Q C_{\tau,p}\). With the unweighted clip norm, the actual dressed clip budget on any original shell is therefore
\[
 C\,[b^{-4}p^5\tau^{-10}P_0+p\tau^{-2}P_{\rm null}],
\]
where \(P_0=\int_{\mathcal E}p_W d\mu_g/Z_0\) and \(P_{\rm null}=\int_{\mathcal E}p_W e_1(X_{\rm null})d\mu_g/Z_0\). No new inverse norm of the null anchor appears.

For instance take \(\tau=1\), \(p=\lfloor b/(\log b)^M\rfloor\ge1\) at large \(b\), and split the literal residual at \(u=\sqrt{A_0\log b/p}\). On \(\sigma\ge u\) (and \(\sigma\le1\)), its norm is at most \(u^{-1}b^{-A_0/2}\) by \(\log(1+\sigma^2)\ge\sigma^2/2\). Its dressed squared pressure costs \(C u^{-2}b^{-A_0}(P_0+P_{\rm null})\). At the physical \(t\asymp b^{-1}\) this shows hard/intermediate first-grade costs at most \(C[(\log b)^{-5M}P_0+(\log b)^{-M}P_{\rm null}]\), plus the bounded-contact \(tP_0\) and actual explicit null \(tP_{\rm null}\) from the exact lower-grade formula, and the negligible intermediate term. Only genuinely deep nonzeros below \(u=b^{-1/2}\) times logs remain in the physical cross-chiral dressed row, with their exact \((1+\sigma^2)^{-p}\) multiplier. The argument does not control those nonzeros down to \(b^{-1}\), nor bound the original raw pressures \(P_0,P_{\rm null}\). It is not an inference from the bare averaged Weyl count and gives no signed Ward or score conclusion.