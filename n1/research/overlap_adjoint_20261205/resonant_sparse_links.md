# The massless vacuum and complete terminal source after integrating resonant links

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, calculation. Input main `534f6b074066114fe7a64ef79538aef9158ee19e`. Take the [flat thermal resonance](thermal_exterior_local_repair_obstruction.md) on the original $N^4$ lattice, $N=32b$, $b=3^j$. Its spatial links equal one and its temporal fundamental links equal $\exp(i\pi\sigma_3/(2N))$, with $\sigma_3$ the third Pauli matrix. Fix every gauge link there except $M\ge1$ distinct positive links, no two on the boundary of one elementary plaquette. Write $M_\nu$ for their counts in the four coordinate directions, $D_0$ for the resonant overlap, $E$ for the projection onto its kernel, and
$$
 p_\#=|\det(D_0+N^{-1}E)|^{1/2},\qquad T_*=T_b(U_0).
$$
These two strictly positive reference values satisfy $c\le T_*/p_\#\le C$, independently of $N$. They only set the units of the displayed limits. The physical integrands are $p=\operatorname{Pf}(CD)$ at zero mass and $T_b=c_b^{r/2}\operatorname{Pf}(C[D+tQ_b^*Q_b])$, with $t=(bc_b)^{-1}$, $c_b=(1-b^{-1})/2$ and fixed terminal rank $r=12\cdot32^4$.

Use the conditional gauge integral over **all** fillings of these links with the original Haar, Wilson and smooth face factors. If $\beta\to\infty$ and $M^3/\beta\to0$ as $N\to\infty$, then
$$
 \lim\frac{(M^2+2\sum_{\nu\ {\rm directions}}M_\nu^2)\,p_\#}
                 {36\beta^2N^{12}T_*}
      \frac{\int T_b\,d\mu_{\beta\mid{\rm ext}}}
           {\int p\,d\mu_{\beta\mid{\rm ext}}}=1.                   \tag{1}
$$
The limit is uniform over the positions and directions in the sense that it holds along every such sequence of masks. For one spatial link the physical ratio divided by $N^{12}\beta^2 T_*/p_\#$ tends to $12$.

### The eight resonant coordinates

The two charged adjoint colors have one covariantly constant Fourier wave each, with four spin coordinates per wave. Their temporal phases cancel the spin seam. The normalized waves have site norm $N^{-2}$. All other singular values of $D_0$ are at least $c/N$ by the free symbol, which is bounded below by $c|k|$ near zero and has no other zero. The averaged kernel waves have norm one because the terminal average transports a parallel section exactly. Thus $P_0=Q_b(U_0)^*Q_b(U_0)$ is the identity on $E$ and preserves its complement. [Flat spectrum and averaging](thermal_flat_terminal_source.md)

Put $B=|D_0+N^{-1}E|^{-1/2}$. It acts by $\sqrt N$ on $E$, has $\|B\|\le C\sqrt N$, and $\|B e_x\|\le C$ for each unit site coordinate $e_x$. In the Fourier basis the last squared norm is bounded by the grid average of the inverse nonzero singular values plus $8N/N^4$ from the eight replaced zeros. The four-dimensional shell count and the linear lower bound on the free symbol bound that average uniformly. On $E^\perp$, $BD_0B$ is unitary with nonnegative Hermitian part. For any fine matrix $A$,
$$
 |\det(BAB)|^{1/2}=|\det A|^{1/2}/p_\# .
$$

Write each changed link as the left multiplier $\exp(i\theta_e\,\boldsymbol n_e\cdot\boldsymbol\sigma)$ times its reference, with unit vector $\boldsymbol n_e$ in the original color frame, Pauli matrices $\boldsymbol\sigma$ and $0\le\theta_e\le\pi$. Put $s=\sum_{e\ {\rm changed\ links}}\theta_e$. The Wilson contour representation gives
$$
 \|B(D-D_0)B\|_1\le Cs,\quad
 \|E B(D-D_0)B\|+\|B(D-D_0)B E\|\le C N^{-3/2}s,\quad
 \|E B(D-D_0)B E\|\le C N^{-3}s .                                  \tag{2}
$$
Indeed the Wilson difference splits into terms of norm $C\theta_e$ on the two endpoints of each edge. Sandwich each in the two sign-contour resolvents. Each resulting column or adjoint row decays exponentially from that edge, with uniform constants on the two supported Wilson bands. Applying $B$ to any such column costs a constant, by its site norm bound and the summability of the exponential. Applying $EB$ instead costs $C N^{-3/2}$, by the site amplitude of the eight waves. The fixed endpoint rank then proves all three estimates, including the trace norm. This uses the locality of the defining Wilson resolvent. [Contour estimate](microscopic_defect_zero_modes.md)

For small $s$, retaining only the linear Wilson-link variation in the last compression in (2) costs at most $C N^{-3}s^2$. Each link Taylor remainder is bounded by $C\theta_e^2$. Replacing the outgoing resolvent by the incoming one introduces a second marked Wilson insertion. The exterior rows give the two $C N^{-3/2}$ factors as before, and the middle Wilson resolvent has bounded norm. Summing the two link factors gives the claimed error.

For each direction set $a_\nu=\sum_{e\parallel\nu\ {\rm changed\ links}}\theta_e n_{e,3}$. In the charged covariantly constant basis the linearized forward shift in direction $\nu$ compresses to $i\,\operatorname{diag}(2a_\nu,-2a_\nu)/N^4$. The compression of the backward shift is its adjoint. Indeed the adjoint generator is the commutator with $\boldsymbol n_e\cdot\boldsymbol\sigma$. Its Cartan component has eigenvalues $\pm2n_{e,3}$ and its transverse components have zero charged-to-charged matrix elements. The same formula holds for a temporal link since the unperturbed shift acts as the identity on these parallel waves. Inserting the two shifts into the Wilson stencil gives $\mathrm{chir}\,i\sum_{\nu\ {\rm directions}}\gamma_\nu\operatorname{diag}(2a_\nu,-2a_\nu)/N^4$. On $E$, the unperturbed Hermitian Wilson operator is $-\mathrm{chir}$. The displayed variation exchanges chiralities, so the sign divided difference is $(1-(-1))/(1-(-1))=1$. Multiplication by the overlap factor $\mathrm{chir}/2$ and both $B$ factors yields
$$
 E B D B E
 =N^{-3} i\sum_{\nu\ {\rm directions}}\gamma_\nu
                   \operatorname{diag}(a_\nu,-a_\nu)
       + \text{a matrix of norm at most } C N^{-3}s^2 .             \tag{3}
$$
All eight singular values of the matrix multiplying $N^{-3}$ in the leading term are $|a|=(\sum_{\nu\ {\rm directions}}a_\nu^2)^{1/2}$ by the Euclidean Clifford relations.

### Determinant with the original contact

On $E^\perp$, the compression of $BDB$ is a unitary plus trace-norm error $Cs$. For $s$ below a fixed constant the inverse norm is at most two and the absolute log determinant is bounded by $Cs$. Taking its Schur complement changes (3) by at most $C N^{-3}s^2$ from the two off-diagonal estimates in (2). After multiplication by $N^3$, all eight soft singular values lie between $(|a|-Cs^2)_+$ and $|a|+Cs^2$, where $u_+=\max(u,0)$. The product of their square roots is thus within $C(|a|^3s^2+s^8)$ of $|a|^4$. There is a constant independent of the mask such that for sufficiently small $s$,
$$
 \left|N^{12}p/p_\#-|a|^4\right|
       \le C(s|a|^4+|a|^3s^2+s^8).                                \tag{4}
$$
For all supported fillings, multiply $BDB$ on both sides by the identity on $E^\perp$ and by $N^{3/2}$ on $E$. The scaled matrix differs from the contraction $BD_0B$ by trace norm at most $Cs$ by (2) and the fixed dimension of $E$. Its determinant modulus is at most $\exp(Cs)$ by the singular-value bound for a contraction plus a trace-class matrix. Undoing the scalings gives $N^{12}p/p_\#\le e^{Cs}$.

At the reference field, $B(D_0+tP_0)B$ acts by $Nt$ on $E$ and by a unitary $U$ plus a positive matrix $A$ of rank at most $r$ and norm at most $CtN$ on $E^\perp$. Since $\operatorname{Re}U^*\ge0$, $1+A^{1/2}U^*A^{1/2}$ has inverse norm at most one and determinant modulus at least one. The matrix inversion lemma gives $\|(U+A)^{-1}\|\le1+\|A\|$, and the determinant lemma gives $|\det(U+A)|\le e^{\operatorname{Tr}A}$. This proves the asserted two-sided bound for $T_*/p_\#$ and a uniform inverse bound for the rescaled reference lift.

The composed average changes by at most $Cs$ in operator norm. Along each monotone tree path each modified link is used at most once, the difference of its transports telescopes, and the normalized site weights in each disjoint block have squared sum one. The resulting projection difference has rank at most $2r$. Thus $t\|B(P-P_0)B\|_1\le C_r s$. With (2) and the reference inverse bound, this proves $|\log(T_b/T_*)|\le C_r s$ for sufficiently small $s$ and $0\le T_b/T_*\le C_r e^{C_r s}$ on every supported filling.

### The original conditional Haar integral

The six changed face matrices incident to any one link are conjugate to its multiplier or inverse. No changed face is counted twice. Consequently the normalized gauge-only conditional measure is a product. Each color direction is uniform on the two-sphere. Each independent angle has density proportional to
$$
 \sin^2\theta\,e^{-6\beta(1-\cos\theta)} w(\theta)^6
$$
where $w$ is the smooth central collar factor, bounded everywhere and positive at zero. With $y=\sqrt\beta\,\theta\boldsymbol n$, one factor tends in density and in every fixed polynomial moment to $(3/\pi)^{3/2}e^{-3|y|^2}\,d^3y$. Dominated convergence follows from $1-\cos\theta\ge2\theta^2/\pi^2$ and a fixed lower bound on the normalizer times $\beta^{3/2}$. In particular the centered variable $X=\theta n_3$ satisfies $\beta\mathbb E X^2\to1/6$ and $\beta^2\mathbb E X^4\to1/12$. All expectations in this paragraph use the normalized gauge-only product measure. [Original plaquette weight](gauge_weight.md)

Independence and centering give exactly
$$
 \mathbb E |a|^4
 =(\mathbb E X^2)^2
       \left(M^2+2\sum_{\nu\ {\rm directions}}M_\nu^2\right)
   +M\left[\mathbb E X^4-3(\mathbb E X^2)^2\right].                \tag{5}
$$
The relative error in replacing (5) by $(M^2+2\sum_\nu M_\nu^2)/(36\beta^2)$ tends to zero uniformly in the counts. For each fixed positive integer $l$, expansion of the centered even moments keeps terms in which every edge occurs at least twice, yielding $\mathbb E |a|^{2l}\le C_l(M/\beta)^l$. The triangle inequality in $L^{2l}$ gives $\mathbb E s^{2l}\le C_l(M/\sqrt\beta)^{2l}$. For fixed small $s_0>0$, the event $s>s_0$ requires some $\theta_e>s_0/M$, so its probability is at most $CM\exp(-c\beta/M^2)$ by the one-link Gaussian tail. Even the bound $C_r\exp(C_r\pi M)$ on the scaled densities there costs a term smaller than any inverse power of $\beta$ when $M^3/\beta\to0$.

On the remaining event take expectations in (4). Dividing its three error bounds by $(M/\beta)^2$ costs at most a fixed constant times, respectively, $M/\sqrt\beta$, $M^{3/2}/\sqrt\beta$ and $M^6/\beta^2$, by the moment bounds and Cauchy–Schwarz. All three tend to zero. The top estimate gives $\mathbb E|T_b/T_*-1|\to0$. This proves (1), including strict positivity of the conditional vacuum integral for all sufficiently large cutoffs.

For one link, (4) also proves convergence in total variation of the **normalized conditional distributions** of $y$. The top law has limiting density $(3/\pi)^{3/2}e^{-3|y|^2}$. The vacuum law has limiting density $12y_3^4(3/\pi)^{3/2}e^{-3|y|^2}$. Indeed the scaled vacuum error in (4) tends to zero in $L^1$ after multiplication by $\beta^2$, and the one-link density convergence remains $L^1$ with weight $y_3^4$ by the same Gaussian envelope. Both densities integrate to one.

At each finite cutoff the two unnormalized conditional integrals depend continuously on the frozen links. The compact gauge integral has continuous integrands: on the support the Wilson gap is uniform; at the boundary of support a vanishing smooth gauge factor multiplies a bounded Pfaffian. The denominator is positive at the resonant exterior and hence in a neighborhood. There is therefore an open set of exteriors of positive vacuum marginal probability on which the conditional ratio exceeds half its value in (1). This excludes a cutoff-uniform bound on the essential supremum over exteriors even after integrating the stated growing masks. The marginal probabilities of these neighborhoods can depend on $N$. The unrestricted ratio obtained by integrating the exteriors remains open.

[One-link spectral review](resonant_one_link_spectral_review.md) · [Haar and terminal review](resonant_one_link_integral_review.md) · [Growing-mask review](resonant_sparse_links_review.md).

Signed by OpenAI Codex.
