# Collective reversible top proposals with the actual literal \(|J|\) correction

This uses the original compact admissible adjoint overlap, AP seam, positive microscopic mass and actual fixed-root terminal. Keep the original off-source eligible directions and true signed \(J=n_m/T_m\). Write \(\nu\propto W_\beta T_m\), \(H=\nu|J|>0\), \(P=P_\times=\sqrt{R_fR_g}\). This is a statement about **finite collective native proposals** with true endpoint Metropolis correction, not about infinitesimal diffusion in the absolute law. No normalization is replaced by the pure Wilson measure.

## Exact lower criterion from positive-top correlation functions

Take any \(\nu\)-reversible Markov proposal \(K\), for example the time-\(s>0\) kernel of the actual positive-top link diffusion below. Correct by the true factor \(\min(1,|J_y|/|J_x|)\) on a move \(x\mapsto y\). The stationary normalized law is \(\mu_{\rm abs}=|J|\nu/H\) and its total strict accepted sign-flip probability is
\[
 F_K=\frac1H\int\nu(dx)K(x,dy)\,\min(|J_x|,|J_y|)\mathbf1_{J_xJ_y<0}.
\]
The two one-way stationary crossing fluxes are \(F_K/2\) by detailed balance. Define the actual paired geometric crossing \(w_K=H^{-1}\int\nu(dx)K(x,dy)\sqrt{|J_xJ_y|}\mathbf1_{J_xJ_y<0}\). With \(A=\sqrt{|J|}\), \(F={\rm sgn}(J)\sqrt{|J|}\), exact algebra gives
\[
 w_K=\frac{\langle A,KA\rangle_\nu-\langle F,KF\rangle_\nu}{2H},
 \qquad
 1-\sqrt{1-w_K^2}\le F_K\le w_K .
\]
For the lower use Cauchy on \(\sqrt{\min\max}\mathbf1_{\rm flip}\) and stationarity of the **true** proposal law: the integral of the maximum on crossing is at most \(2H-HF_K\), so \(w_K^2\le F_K(2-F_K)\). Thus \(F_K\ge w_K^2/2\) as well. This does not need any endpoint amplitude ratio to be bounded, and applies through exact nodes (which contribute zero). It is a genuine nonlinear lower criterion in the original absolute-mark flux variables, not an assertion that \(w_K\) is large.

For a reversible conditional link semigroup \(K_s=e^{s\mathscr L}\), let \(\mathcal I\) be its invariant sigma algebra, including fixed exterior and any disconnected mobility components. Spectral projection as \(s\to\infty\) gives
\[
 w_\infty=\frac{2}{H}\nu\bigl(A_+(\mathcal I)\,A_-(\mathcal I)\bigr),
 \qquad
 A_\pm(\mathcal I)=\mathbb E_\nu[\sqrt{|J|}\mathbf1_{\{\pm J>0\}}\mid\mathcal I].
\]
This is an exact positive long-time supplier if true phases coexist within a movable component, not a criterion based only on separate sign exteriors. A finite-time sufficient estimate, if a verified positive spectral gap \(\lambda\) holds on the noninvariant part of this kernel, is
\[
 w_{K_s}\ge w_\infty-\frac{e^{-\lambda s}}{2H}\,
            \|F-\mathbb E_\nu(F\mid\mathcal I)\|_2^2 .
\]
The noninvariant \(A\) part was bounded below by zero since a diffusion time kernel is a positive self-adjoint operator. In a connected admitted open product patch of the movable links with the actual positive smooth masks, invariant functions are constant in those variables by zero Dirichlet energy; if true open regions with both signs are verified to lie there for the same exteriors on a set of positive exterior measure, their contribution to \(w_\infty\) is strictly positive. The known opposite-sign small charts may motivate such a test, but no uniform relaxation scale, sign overlap measure, or successful ambient sign comparison is established here. Even positive flux would only make the signed rate ratio measurable, not itself prove its desired orientation.

## Actual collective diffusion and upper budget, with no path density contrast

Choose eligible native generators \(X_e^a\) off both literal source stencils, and smooth nonnegative masks \(\mathcal A_e\le1\) supported inside true original compact collar charts, positive where the desired gauge directions are enabled. The symmetric positive-top form
\[
 \mathcal E_\nu(u)=V^{-1}\sum_{e,a}\nu[\mathcal A_e |X_e^a u|^2]
\]
with its Markov closure defines the genuine reversible diffusion \(K_s\) (conservative because the constant is admitted and of zero form energy). One may use compact interior masks supported away from collar-zero boundaries; then the form is the ordinary local smooth weighted form on the mask supports and is defined by closure on the original compact configuration space. No coefficient divides by the literal \(|J|\). The finite time proposal can move a full set of eligible links, and any restricted moves enter only through the actual masks and invariant components. It does not require a pointwise or average ratio of intermediate positive top densities along a long move.

On a crossing \(\min(|J_x|,|J_y|)\le (F(x)-F(y))^2/4\). For \(0<t\le1\) define a regularized signed amplitude on its true positive \(P\) support,
\[
 \eta=J/P,\qquad F_t=\sqrt P\,\frac{\eta}{\sqrt{|\eta|+t}},
\]
setting it to zero on any fixed-exterior row-zero fibers. On eligible directions those rows are unaffected, so this convention is consistent. With \(Y=|\eta|\) and \(\rho=P\nu/\nu P\),
\[
 \|F-F_t\|_{L^2(\nu)}^2\le C t\,\nu P\,
        \Phi(t),\qquad
 \Phi(t)=\mathbb E_\rho\!\left[\mathbf1_{Y>0}\min(Y/t,t/Y)\right]\le1 .
\]
This follows directly from the scalar signed square-root difference, and the atom \(Y=0\) contributes zero to this particular regularization error. Modulus does not justify discarding that atom in a *moving-mass* difference elsewhere. Stationarity of the same true top at both endpoints, and \(1-e^{-s\lambda}\le s\lambda\) for the diffusion spectral resolution, yield
\[
 F_{K_s}\le \frac{C}{H}
        \bigl(\|F-F_t\|_2^2+s\,\mathcal E_\nu(F_t)\bigr).
\]
Finite diffusion proposals therefore bypass the vanishing sign capacity of strictly continuous diffusion in the **literal absolute** law; the correction is an endpoint finite jump. This alone does not show a positive uniform acceptance rate.

For explicit energy control, let \(G=A_m^{-1}\), \(H_A=\Re A_m\), \(\ell_w=H_A^{1/2}G^\dagger w/\sqrt{R_w}\), \(r_w=H_A^{1/2}G w/\sqrt{R_w}\), and
\[
 a_{uv,e}^a=
 \left|\left\langle\ell_u,H_A^{-1/2}(X_e^aA_m)H_A^{-1/2}r_v\right\rangle\right|.
\]
These are the original two actual unit arms, with both donor and rooted terminal derivatives in \(X_e^a A_m\). Differentiating \(F_t\) and using the exact logarithmic derivatives of \(P\) and \(\eta\) gives
\[
 |X_e^aF_t|^2\le
 C\left(\frac{P(a_{fg,e}^a)^2}{|\eta|+t}
       + |J|\big[(a_{ff,e}^a)^2+(a_{gg,e}^a)^2\big]\right).
\]
Here \(|\phi_t(s)|^2\le |s|\) and \(|\phi_t'(s)|\le C/(|s|+t)^{1/2}\) for \(\phi_t(s)=s/\sqrt{|s|+t}\); the \(\eta\)-dependent diagonal source-normalization terms use \(\eta^2/(|\eta|+t)\le|\eta|\). The already proved original rooted donor/contact derivative sum is \(\sum_{e,a} a_{uv,e}^a\le C B_N\), where \(B_N=m^{-1}+b\sqrt{\tau/m}\). Using only this gives the cofinal bound, with \(\mathcal R=\nu P/H\),
\[
 F_{K_s}\le
 C\left[t\,\mathcal R\,\Phi(t)
        + s\,B_N^2 V^{-1}\,(1+\mathcal R/t)\right].
\]
At the physical trajectory \(B_N/\sqrt V=O(1)\); when it is useful and \(s\ll1\), choose \(t\asymp B_N\sqrt{s/V}\) ignoring the possibly favorable histogram. Sharper estimates can retain the displayed actual squared two-arm energy instead of replacing it by \(B_N^2\), e.g. via true donor-endpoint participation or same-field phase small balls. There is no one-link step-size restriction \(s\lesssim m\) from a top density contrast in this collective bound. The actual ratio \(\mathcal R\), signed phase overlap and mixing estimates remain separate missing inputs. No ambient signed lower or score change is claimed.


## Strict actual collective flux at fixed cutoff from a common off-source exterior

The [original fully terminal signed massive phase-pulse construction](X3_OVERLAP_PHASE_CORRIDOR_TRUE_SIGNED_MEAN.md) supplies two strict opposite signs with **identical spatial links and all links on both marked source neighborhoods**, differing only in temporal links in the two phase-transition regions between/away from the marks. The exact AP seam, ordered rows, and actual microscopic mass and terminal remain as in that construction. Choose the movable block to contain these off-source temporal links. At each sufficiently large audited cutoff their native differences are \(O(N^{-1})\) in link sup norm. A connected product of open link balls can contain both temporal profiles, with a fixed common exterior, while remaining in the real positive part of the actual collar: the original centers have fixed interior margin and the product sup alteration is \(O(N^{-1})\). The exact two signs persist on product neighborhoods of movable links and, by continuity, on one common open neighborhood of the **same fixed exterior**. These regions are sampled with the actual positive top \(\nu\), which has strictly positive smooth density at positive \(m\).

The proposal that redraws the entire chosen off-source temporal block from its actual \(\nu\)-conditional law is a single reversible collective heatbath, with \(K=\mathbb E_\nu(\cdot\mid\text{fixed exterior})\). On the common open exterior neighborhood, both source square-root masses \(A_\pm(\mathrm{exterior})>0\). Hence \(w_K=(2/H)\nu[A_+A_-]>0\), and the exact lower criterion above makes the genuine literal-\(|J|\)-accepted crossing strictly positive. No rate bounded below uniformly is implied: these matched exteriors or source-sign neighborhoods can shrink rapidly, and the heatbath itself is an exact conditional-integral definition rather than a demonstrated efficient sampler. This is a concrete collective fixed-cutoff lower, separate from the still missing cofinal overlap or mixing estimate and from any comparison of the two directional phase rates.
