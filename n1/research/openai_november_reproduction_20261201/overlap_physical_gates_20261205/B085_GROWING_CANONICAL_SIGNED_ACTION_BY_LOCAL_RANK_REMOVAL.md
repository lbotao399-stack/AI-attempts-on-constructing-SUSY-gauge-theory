# Growing canonical overlap blocks: actual bad-region rank removal yields signed mesoscopic reentry packets

Keep the true original massless AP adjoint-overlap, its fixed Wilson collar, true Haar fibers, and the canonical ordered \(b=3^j\) block with mean \(b^{-1/2}Q_b\), \(P_b=Q_b^\dagger Q_b\). Use the **full interacting coarse density logarithm at the original contact**. There is a growing block regime on the original running cofinal family in which the first-step signed/weak-even mesoscopic result persists. One explicit choice is the largest allowed power \(b=3^j\le\beta^{1/100}\) and \(R=\lfloor c_0\beta^{1/16}\rfloor\), for sufficiently large \(N\). The block depth tends to infinity, but only logarithmically in \(\beta\); this does not cover the physical terminal \(b\asymp N\) or supply arbitrary-depth RG reentry.

Write \(w=c_b=(1-b^{-1})/2\), \(\tau=b^{-1}/w\), \(d_b=(1+b^{-1})/2\), \(V_c=V/b^4\). On coarse fibers typical in the actual original canonical body law and in the original bare-vacuum pushforward, for each \(\mu\) there is a coarse-visible gauge-covariant subspace of dimension \(\gtrsim V_c/R^4\) on which
\[
 \|\bar A_b\Pi\|\le C/R,\qquad
 0\preceq\Pi\operatorname{Re}\bar A_b\Pi\preceq C R^{-2}\Pi,\qquad
 \Pi\operatorname{Im}\bar A_b\Pi\succeq c R^{-1}\Pi .
\]
\(\bar A_b\) is the genuine **body-weighted conditional** quadratic log matrix; no weighting is changed to get this estimate.

## Actual pressure and the true fieldwise action

With \(M=D+\tau P_b\), the physical density body is \(w^{r/2}\operatorname{Pf}(CM)\), \(r=12V_c\), and on nonzero-body histories
\[
 A_b=w^{-1}(I-\tau Q_b M^{-1}Q_b^\dagger).
\]
Zero-body histories have zero density. The exact heat-path variance theorem gives \(\operatorname{Re}\bar A_b=d_b\,\mathbb E_B[A_b^\dagger A_b\mid U_c]\). The original body law can be normalized with \(\widehat p_b=\operatorname{Pf}(CM)/(1+\tau)^{r/2}\), since the missing factor \(d_b^{r/2}\) is field-independent. It obeys \(p_D\le\widehat p_b\le1\) even as \(r\) grows. To see the lower at invertible \(D\), the charge-covariant determinant ratio is the positive square root of \(\det(I+\tau Q_bD^{-1}Q_b^\dagger)\), whose smallest singular value is at least \(1+\tau\) by the exact overlap \(\operatorname{Re}D^{-1}=I\). The same inequality at singular fields is the nonnegative physical Pfaffian orientation and \(p_D=0\); orientation follows by positive-mass interpolation with \(\tau P_b\). The upper follows because the top \(r\) singular values of \(D+\tau P_b\) are \(\le1+\tau\), and all others are \(\le1\) by the rank constraint and \(\|D\|\le1\).

The main matched Haar/pressure argument therefore gives \(\mathbb E_B[\mathcal E_{\rm fine}\mid U_c]\le C V/\beta\) on typical actual coarse fibers. More explicitly \(p_D\le\widehat p_b\le1\) gives the same leading matched pressure powers, and the \(\beta/2\) Chernoff energy tail can be made \(e^{-LV}\) for an arbitrarily large fixed \(L\). Conditional Markov and the deterministic \(\mathcal E_{\rm fine}\le CV\) prove the stated conditional expectation. The coarse event also has overwhelming probability in the bare pushforward, because \(d\nu_D/d\nu_B\le e^{CV}\) and \(L\) can be enlarged. This transfers only the event, not the conditionally averaged action.

## A localized comparison with bounded rank cost, not a global true gap assumption

Call a block cell bad if any fine face in it or its fixed extra neighborhood (including the plaquette-degree neighborhood of the local donor bound) has chord \(>\epsilon_0=c_1/b^2\), where \(c_1\) is fixed small. Let \(E_{\rm bad}\) be the fine site projection on the union of those cells, including full spin/color. One bad face can mark only a fixed number of block cells, so
\[
 \operatorname{rank} E_{\rm bad}\le C b^8\mathcal E_{\rm fine}.
\]
Define the **diagnostic comparison matrix**, not an RG regulator, \(M_*=D+\tau P_b+E_{\rm bad}\). This addition will never enter the physical Pfaffian or Haar law.

On a good cell in the fine lexicographic root frame each internal fine link differs from identity by \(Cb\epsilon_0\): the elementary edge can be commuted past at most \(Cb\) plaquettes of the cell. The true \(Q_b\) uses the original hierarchical rooted paths; their individual relative transport versus the lexicographic path differs by \(Cb^2\epsilon_0\) by path sorting, since these increasing paths have length \(O(b)\). The corresponding cell orthogonal projectors differ in norm by at most \(Cb^2\epsilon_0\) (normalized averaging and Cauchy–Schwarz over the cell). The free Neumann cube gap then gives
\[
 \langle v,L_{\rm cell}v\rangle
 \ge c b^{-2}\|(I-P_b)v\|^2-C b^2\epsilon_0^2\|v\|^2 .
\]
Indeed compare the free and covariant gradient norms and then replace the free constant projector, squaring each error. Dropping external edges and combining with the actual local donor comparison \(L\le14D^\dagger D+W_{\rm loc}\), using \(W_{\rm loc}\le C\epsilon_0\) on good cells and a fixed bound on bad cells, gives
\[
 \operatorname{Re}M_*=D^\dagger D+\tau P_b+E_{\rm bad}\succeq c b^{-2} I
\]
for small enough \(c_1\). If needed the fixed coefficient of \(E_{\rm bad}\) may be increased independent of \(b\); the original collar constants allow coefficient one. This proof does **not** infer a global lower bound for the unmodified \(M\).

Set \(A_*=w^{-1}[I-\tau Q_bM_*^{-1}Q_b^\dagger]\). Both the true \(A_b\) and this comparison are bounded by an absolute constant: for either inverse, accretivity and \(\operatorname{Re}M\ge\tau P_b\) give \(\|Q_b M^{-1}Q_b^\dagger\|\le\tau^{-1}\). The inverse resolvent identity gives \(\operatorname{rank}(A_b-A_*)\le\operatorname{rank}E_{\rm bad}\) on contributing histories. In particular on the *original body conditional law*,
\[
 \operatorname{Tr}\mathbb E_B[(A_b-A_*)^\dagger(A_b-A_*)\mid U_c]
 \ \le C V b^8/\beta .
\]
This is a second-moment bound on the whole difference despite arbitrary bad exteriors; it is not an operator-norm bound on the conditional difference before discarding directions.

## Local free comparison for the diagnostic, followed by true variance transfer

The native gap implies exponential weighted locality of \(D\). At a real Lipschitz exponential weight of slope \(a\), its conjugation changes \(D\) by \(O(a)\) in norm at small \(a\). Each disjoint cell support of \(P_b\) has diameter \(O(b)\); comparing the weight to its value at the cell root changes \(P_b\) by \(O(ab)\) for \(ab\ll1\). Thus \(\tau P_b\) contributes \(O(a)\) and the bad diagonal potential is unchanged. The \(c b^{-2}\) accretivity bound permits \(a\asymp b^{-2}\), giving \(\|M_*^{-1}\|\le Cb^2\) also in these weighted norms. Consequently coarse packet-to-distant-box comparisons for \(A_*\) have an exponential \(e^{-cR/b}\) with polynomial prefactors. Where two fields agree in an enlarged box, the near-supported change of \(D\) is exponentially small by the true Wilson-sign polynomial path expansion; the changes of the bad projector and \(Q_b\) vanish inside the matched buffer. Resolvent identity with the actual weighted \(M_*^{-1}\) then transfers this exponential bound to the central packet. The interpacket off-diagonal of \(A_*^\dagger A_*\) and \(A_*\) has the same type of Schur bound for the entire family (sum coarse lattice polynomial shell sizes against exponential distance, not a volume factor).

For coarse boxes of radius \(R\) and fine diameter \(O(bR)\), choose stricter \(\epsilon'=\kappa/(b^4R^2)\). A joint good history has all enlarged fine plaquettes below \(\epsilon'\). In the common coarse lexicographic root frame followed by the actual hierarchical \(Q_b\) frame, coarse-root transport differs from flat by \(O(b^2R\epsilon')\) (each coarse square unfolds into at most \(b^2\) elementary faces) and within-cell histo-path deviations by \(O(b^2\epsilon')\). In this frame extend by identity outside the enlarged box. All extended links are \(O(\delta)\) from identity with \(\delta=C b^2R\epsilon'\ll\epsilon_0\) for large \(R\); thus the extension is admitted, its \(E_{\rm bad}=0\), and it has the original AP signs. The comparison with free costs \(C b^2\delta\): the genuine \(\Delta Q_b\) is \(O(b\delta)\) by finite tree paths, so the two pivot matrices differ by \(O(\delta)\) since \(\tau=O(1/b)\) and native fixed-gap sign calculus gives \(\Delta D=O(\delta)\). Cauchy–Schwarz in the accretivity form yields \(\|Q_bM_*^{-1}\|\), \(\|M_*^{-1}Q_b^\dagger\|\le C b^{3/2}\), since the absolute inverse norm is \(O(b^2)\) and \(\tau^{-1}=O(b)\); the weighted external \(Q_b\) changes cost no more. Apply the inverse resolvent identity with both compressed factors, giving \(C b^2\delta\). Hence actual regularized comparison on the full central column is \(C\kappa/R+\mathrm{poly}(b,R)e^{-cR/b}\) away from the free block. The free small *coarse momentum* expansion is \(A_{\rm free,b}(p)=i\gamma\cdot p/2+O(p^2)\) uniformly in \(b\): the central alias cell-average weight is \(1+O(p^2)\) uniformly, every noncentral alias has \(b^{-1}\|D^{-1}-I\|\le C\), and their total weight at small \(p\) is \(O(p^2)\). Thus the original smooth phase bump with positive-\(\gamma_\mu\) spin gives free column norm \(O(1/R)\) and signed imaginary sine reading at least \(c/R\).

For each coarse fiber of conditional mean energy \(CV/\beta\), the sum of the true conditional probabilities of joint bad fine boxes is at most \(C\epsilon'^{-2} V/\beta\). There are \(\asymp V/(bR)^4\) separated boxes with buffers. Discard boxes with conditional bad probability \(>\eta/R^2\); the lost fraction is \(\le C b^{12}R^{10}/(\kappa^2\eta\beta)\). At the stated \(b,R\) this tends to zero. In each retained box use all root colors and the prescribed smooth carrier spin. Good histories compare to the free column, bad histories have bounded norm, and separated box off-diagonal contributions are exponentially small in the actual regularized diagnostic. Hence on their direct sum \(\mathcal L\),
\[
 \mathbb E_B\|A_*\lambda\|^2\le C R^{-2}\|\lambda\|^2,\qquad
 \operatorname{Im}\langle\lambda,\mathbb E_B A_*\,\lambda\rangle\ge c R^{-1}\|\lambda\|^2 .
\]
Here and below the expectations are in the true conditional Gaussian-body law, **not** a law defined by \(M_*\).

Finally compress the positive difference covariance \(\mathbb E_B[(A_b-A_*)^\dagger(A_b-A_*)]\) to \(\mathcal L\). Drop only its eigenvectors with eigenvalues \(>\eta_1^2/R^2\). The rank cost relative to \(\dim\mathcal L\) is \(C b^{12}R^6/(\eta_1^2\beta)=o(1)\). On the remaining gauge-covariant subspace the signed expectation difference is at most \(\eta_1/R\), by Cauchy–Schwarz. Its true variance \(\mathbb E_B\|A_b\lambda\|^2\) is at most \(C R^{-2}\|\lambda\|^2\) by the quadratic triangle bound. For sufficiently small \(\eta_1\), Jensen and the **actual** even-part heat identity prove all three claims. The diagnostic positive potential and its determinant never enter the equation of motion, the body weighting, or the conclusion; the price is a controlled rank defect of its comparison only.

This is a finite-cutoff signed mesoscopic packet theorem for a specified growing canonical depth. It does not prove a relative inverse bound for all retained sources, full nonlinear local RG reentry, tied terminal cutoffs along arbitrary depth, a macroscopic \(N^{-1}\) kinetic residue, or the original Ward phase. No score change.

Independent scoped analytical review (including the deterministic-baseline normalization and buffered off-box estimates). Companion replay: 2,644 exact modular resolvent/rank and exponent checks across 240 fixtures. These check the algebra of a local rank modification, not the interacting gauge pressure or spectral theorem itself.
