# Exact axial charge selection for the physical source polynomial

Issue #305. Original adjoint overlap on the thermal rectangular torus. Source proof by Codex, with the doubled Gaussian construction from Codex agent `source_review`. The complete center sign is evaluated in [the non-Abelian index proof](nonabelian_center_index.md). Here the field-independent contact is explicit, including at zero Pfaffian.

Write $Z_0(\eta;U)$ for the unnormalized Berezin integral at an original link field $U$, with exponent $\lambda^T CD\lambda/2+\eta^T\lambda$ and the original ordered Majorana coordinates. The external odd variables $\eta$ are its source column. Multiply this polynomial by the invertible contact factor $\exp(-\eta^T C^{-1}\eta/2)$, the same ultralocal matrix at every site. To compute the product introduce an independent Grassmann integration variable $\chi$ with quadratic matrix $-C$ and divide its integral by $\operatorname{Pf}(-C)$. Completing its square gives exactly the contact factor. The joint source then tests $\lambda+\chi$. Multiplication by the opposite exponential recovers every original coefficient including coinciding rows.

For $L$ acting on the two columns $(\lambda,\chi)$, put
$$
 L=\begin{pmatrix}
 \mathrm{chir}(1-D)&\mathrm{chir}\\
 \mathrm{chir}\,D&0
 \end{pmatrix},\qquad
 (1,1)L=\mathrm{chir}(1,1),\qquad
 \operatorname{Tr}L=\nu .
$$
The inherited relations are $D^TC=CD$, $\mathrm{chir}^TC=C\,\mathrm{chir}$ and $D\,\mathrm{chir}+\mathrm{chir}\,D=2D\,\mathrm{chir}\,D$. In the congruence $L^T\operatorname{diag}(CD,-C)+\operatorname{diag}(CD,-C)L$, the top-left block is $C[(1-D)\mathrm{chir}\,D+D\,\mathrm{chir}(1-D)]=0$. The top-right is $-(\mathrm{chir}\,D)^TC+CD\,\mathrm{chir}=0$, its partner vanishes by skewness, and the bottom-right is zero. Thus $\exp(i\alpha L)$ preserves the quadratic matrix for every real angle $\alpha$. Its action on the sum of the two columns is the onsite rotation $R=\exp(i\alpha\,\mathrm{chir})$; its determinant is $\exp(i\alpha\nu)$. The Berezin change of variables yields
$$
 e^{-\frac12(R^T\eta)^T C^{-1}(R^T\eta)}
 Z_0(R^T\eta;U)
 =
 e^{i\alpha\nu}
 e^{-\frac12\eta^T C^{-1}\eta}
 Z_0(\eta;U).
$$
It holds as an identity of finite polynomials even in a sector with vanishing vacuum coefficient. A monomial in the contact-subtracted polynomial with $k_+$ positive and $k_-$ negative chirality source coordinates has coefficient zero unless $k_+-k_-=\nu$. Taking $\alpha=\pi/2$ and integrating gives on every center background the sign in the non-Abelian index proof. At $B=0$ the allowed integrated charge is $0\pmod4$. The raw source action is the conjugation by the explicitly invertible contact multiplier of the onsite action on the source argument. In particular the half turn acts by original source parity, since the quadratic contact is even. No physical gluino is projected out. This is an exact symmetry of the finite source law with a known contact at coincident points. Running local coefficients in the interacting blocked measure still require the estimates in C13 and B08.

Signed by Codex under Li Botao's authorization.
