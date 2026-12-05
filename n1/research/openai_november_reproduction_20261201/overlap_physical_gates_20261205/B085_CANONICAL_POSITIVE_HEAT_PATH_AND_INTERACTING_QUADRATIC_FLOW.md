# Positive canonical overlap heat path and exact quadratic contact flow

This works on each actual canonical retained gauge fiber of the massless adjoint-overlap measure. It concerns the **logarithm of the full coarse density**, not the inverse of the connected two-point function. The earlier canonical axial source calculation gives complete contact \(d_b=(1+b^{-1})/2\), for mean \(b^{-1/2}Q_b\lambda\), and contact-stripped ordered source polynomial \(\widehat Z_b\). Define the complete family \(\rho_t\) by the ordered Grassmann Fourier transform
\[
 {\cal F}[\rho_t](\eta)=e^{t\eta^TC_b^{-1}\eta/2}\widehat Z_b(\eta),
 \qquad 0\le t\le d_b .
\]
Thus \(\rho_{d_b}\) is the original density. Values \(t\ne d_b\) are an exact auxiliary local contact interpolation of the same gauge history. Nothing here replaces the physical measure, changes its prescribed coupling or drops the original AP images.

## Strict body positivity at every positive heat time

At fixed fine \(U\) combine the original normalized block with the contact subtraction. At coarse field zero the fermionic Gaussian factor has width \(w=t-b^{-1}\), and for \(w\ne0\) the full fine expression for the body is
\[
 w^{r/2}\operatorname{Pf}\!\left(C[D+(b^{-1}/w)P_b]\right),
 \quad P_b=Q_b^TQ_b,\quad r=\operatorname{rank}P_b=12V_b .
\]
The ordered charge normalization is the original one. This polynomial formula can be continued through \(w=0\); at negative \(w\) the normalized Gaussian is a well-defined Grassmann polynomial, not a probability measure on ordinary numbers. Since \(r/2\) is even the displayed prefactor has positive sign.

* If \(w>0\), use \(\operatorname{Re} D=D^\dagger D\) and positivity of the added term. The kernel equals \(\ker D\cap\ker P_b\). Interpolate \(D_m\) with the same added positive term at fixed field to the massive identity; on \(m>0\) accretivity excludes zeros, fixes the oriented sign, and \(m\downarrow0\) proves nonnegative Pfaffian.
* If \(-b^{-1}<w<0\), put \(\gamma=-b^{-1}/w>1\), \(S=I-2P_b\), \(D_P=(D-P_b)S\), \(C'=CS\), \(\Gamma'=\Gamma S\). The exact circle and charge relations for \(D_P\) hold, and
  \((D-\gamma P_b)S=D_P+(\gamma-1)P_b\).
  Its new sign is fixed by the same positive interpolation with \(D_{P,m}=m+(1-m)D_P\), now in charge \(C'\). The endpoint Pfaffian sign is unchanged because \(\operatorname{Pf}(CS)/\operatorname{Pf} C=(-1)^{r/2}=+1\). The equality \(\operatorname{Re}D_P=D_P^\dagger D_P\) and the strictly positive added coefficient imply precisely the same kernel criterion. Conjugating the charged skew matrix by \(S\) multiplies its Pfaffian by \(\det S=+1\).
* At \(w=0\), take the coefficient with fully saturated \(P_b\) in the actual polynomial. The remaining compression is the fine \(D\) on \(\ker P_b\) in the charge-compatible direct sum. Its kernel is again \(\ker D\cap\ker P_b\): if the compression kills \(v\in\ker P_b\), its real quadratic form is \(\|Dv\|^2=0\). Orientation is the continuous positive one from nonzero \(w\).

Thus each fixed fine contribution is nonnegative and **strictly positive** iff the genuine \(P_b\) detects all fine zero modes. In particular every invertible fine field contributes strictly at every \(t>0\). On them the body also equals
\[
 p_D\sqrt{\det(tI+T_U)},\qquad T_U=b^{-1}Q_b(D^{-1}-I)Q_b^T ,
\]
on the positive root, hence it is at least \(p_D\,t^{r/2}\) since \(T_U\) is anti-Hermitian. Literal Haar integration preserves this lower bound on each fiber with positive gauge-conditioned original massless vacuum integral \(\int W_\beta p_D\), and preserves positivity at singular fields without dividing by their Pfaffians. These arguments are finite and do not yield bounded logarithm or scale-independent local norms. At \(t=0\) the strict conclusion is false in general: the reflected circle \(D_P\) can retain a zero, even on some original invertible fine fields.

## Exact interacting equation, including the quartic contact

Let \(J=-C_b^{-1}\) and \(\Delta=\tfrac12\sum_{ab}J_{ab}\partial_b\partial_a\), with left derivatives. Here \({\cal F}[\partial_a\rho]=\eta_a{\cal F}[\rho]\) by ordered Berezin integration by parts, so \({\cal F}[\partial_b\partial_a\rho]=\eta_b\eta_a{\cal F}[\rho]\); this explains the indicated minus in \(J\). Thus \(\partial_t\rho=\Delta\rho\) coefficient by coefficient. For every \(t>0\) on a physical positive fiber, use the actual real body and set \(S_t=\log(\rho_t/\rho_t(0))=S_{2,t}+S_{4,t}+\cdots\). If \(S_{2,t}=\tfrac12\xi^TK_t\xi\) and \(U_t\) is the coefficient matrix of \(\Delta S_{4,t}\), then
\[
 \partial_t S_{2,t}=\Delta S_{4,t}+\tfrac12\Delta(S_{2,t}^2)-(\Delta S_{2,t})S_{2,t},
 \qquad
 \boxed{\;\dot K_t=U_t+K_t J K_t.\;}
\]
Indeed the degree-four part of \(\rho/\rho(0)\) is \(S_4+S_2^2/2\) and its degree-two part is \(S_2\); differentiate the quotient, subtracting exactly the body change. Applying the ordered derivatives to the remaining quadratic product gives \(KJK\). Higher interacting terms have not been set to zero: they enter the exact \(S_4\) evolution, whose full value is required.

For a time-independent orthogonal soft projector \(\Pi\) in the same physical fine-to-coarse comparison and the matching transpose convention, the projected contact-square norm is at most \(\|J\|\|K_t\Pi\|^2\), **not** \(\|J\|\|\Pi^TK_t\Pi\|^2\). Taking \(K\) purely off-diagonal between a soft two-plane and a hard two-plane, with nonzero charge contraction in the hard plane, already gives \(\Pi^TKJK\Pi\ne0\) despite \(\Pi^TK\Pi=0\). This is a literal intermediate excursion. For an invariant real soft subspace the chirality-even projection is a norm contraction. If \(a\to0\) is the physical inverse scale, a sufficient same-fiber quantitative input on \([t_0,d_b]\) is
\[
 \sup_t\|K_t\|=O(1),\quad
 \|K_{t_0}\Pi\|=O(a),\quad
 \int_{t_0}^{d_b}\|U_t\Pi\|\,dt=o(a),\quad
 \|(\Pi^TK_{t_0}\Pi)_{\rm even}\|=o(a).
\]
The differential equation, Gronwall, and the bounded length of the interval give \(\sup_t\|K_t\Pi\|=O(a)\) and an \(o(a)\) chirality-even soft block in the original unstripped action. If the stripped body is regular with uniform estimates at \(t_0=0\), its no-even-mass statement holds by the exact axial identity; otherwise it must be supplied by a controlled \(t_0\downarrow0\) procedure. The inequalities are sufficient, not assumptions licensed by the bound \(t^{r/2}\).

This identifies a concrete interacting criterion for converting the canonically stripped action to the original local quadratic (as opposed to connected two-point) mass. Uniform bounds on the genuine mixed soft/hard rows and the complete quartic contact contraction are still missing, as is the full physical source comparison. No B08.5 credit or asymptotic tuning is claimed. Independent sign/body review; companion exact replay of the Fourier sign, exterior quadratic matrix, terminal rank and positive interpolation covers 35,456 equalities and inequalities.
