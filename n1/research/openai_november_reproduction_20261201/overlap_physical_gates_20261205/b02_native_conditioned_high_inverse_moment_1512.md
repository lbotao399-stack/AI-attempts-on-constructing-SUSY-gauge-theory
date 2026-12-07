# B02: cutoff-controlled conditional high-inverse moments on a native full-Haar chart

This extends the transverse Pf-weighted sublevel around the commensurate alternating Cartan pole. All link coordinates remain genuine Haar, and the weighting is the original smooth collar, Wilson and massless Pfaffian. The result is **conditional on a deliberately small full-dimensional chart**, not a bound on its ambient Gibbs probability, not a replacement gauge ensemble, and not the physical RP gate.

Keep fixed a sufficiently small commensurate coherent angle \(t\) and its escaping raw spatial modes \(\pm t/2\). Let \(S\) be the eight-dimensional exact kernel of the reference \(D_*\) at charged-periodic resonance. The hard native singulars are at least \(c_t/N\). Use the exact seam Haar parametrization \(g=U_{e_0}\), \(V_e=g^{-1}U_e\), and the Cartan left-circle orbit \(g=\exp(\varphi T)g_\perp\) from the previous result. Set
\[
 r=c_tN^{-9},\qquad a=r/N.
\]
The collective angle runs on \(|\varphi|\le r\), and the other link-log coordinates and the two coordinates of \(g_\perp\) are restricted to max radius \(a\) in genuine symmetric local balls. This chart has positive product-Haar measure at every cutoff. The stated \(r\) is chosen small enough for the earlier normalized fourth derivative bound.

## Conditional vacuum normalization and full inverse

Spread the relative phase \(\varphi\) of the coherent field over temporal links by a site-dependent color frame in the same Cartan. The coherent spatial links commute with it; all the relative temporal phase steps are \(O(|\varphi|/N)\), including the jump at the chosen seam. This is a unitary frame change, leaves the original spin AP signs untouched, and can be applied to a transverse history as well. It preserves its per-link chord distance from the coherent field at the **same** \(\varphi\). Therefore the exact overlap in this frame differs from \(D_*\) in norm by \(O_t(a)\) throughout the chart. The same conclusion holds if some transverse matrix entries are not Cartan or not spatially uniform. The eight soft singulars are all \(O_t(a)\), and the product over the hard singular slots is within a fixed factor of their reference product \(p_{\rm red}\): the log ratio is at most \(C_tN^4 N a=C_tN^4r\) by individual singular perturbation and the hard floor \(c_t/N\).

Write \(F=p_0/p_{\rm red}\) with the physical real positive orientation. On the chart \(F\le C_t a^4\) and \(\partial_\varphi^4 F\ge c_tN^{-4}\). Consequently the true unnormalized Haar angle fiber satisfies
\[
 |\{F\le s\}|\le C_tN s^{1/4}.
\]
Choosing \(s=c_t'a^4\) with small fixed \(c_t'\) leaves at least a fixed fraction of the arc above this floor, so \(\int_{-r}^r F\,d\varphi\asymp_t r a^4\), uniformly in all transverse coordinates. The ratio of the actual Wilson/collar gauge weights anywhere on the chart is bounded by \(\exp(C_tV(1+\beta)r)\); all plaquettes lie in a fixed strict positive collar region, and \(\beta\) is the prescribed logarithmic running scale. Thus for either each slice or the full chart, normalization by the real physical massless vacuum causes no unproved denominator. The transverse marginal of the conditioned physical measure is within fixed factors of the transverse bare Haar restricted to its product chart. This comparison is **after integrating over the actual angle with \(p_0\)**, not an assumption of independence of original Gibbs fields.

Among the eight soft singular slots of each invertible native field, the smallest one \(\sigma\) occurs at least four times by charge doubling and GW chiral pairing as previously established. The other four slots are \(O_t(a)\), so \(F\le C_t a^2\sigma^2\). With the denominator just proved, the physical conditional probability \(\mathbb P_\xi\) on the angle arc at any fixed allowed transverse coordinate \(\xi\) obeys
\[
 \mathbb P_\xi(\sigma/a\le z)\le C_t z^{5/2}\qquad (0<z\le1).
\]
Indeed insert \(s=C_t a^4 z^2\) into the bare sublevel length and bound \(F\) above by \(s\) in its numerator. Thus the full inverse has uniform tail \(\mathbb P_\xi(a\|D^{-1}\|>\lambda)\le C_t\lambda^{-5/2}\) for \(\lambda\ge1\). For any orthogonal high deletion \(R\), the exact \(\operatorname{Re}(RDR)=R D^\dagger D R\) gives the weaker universal scale \(\mathbb P_\xi(a^2\|(RDR|_R)^{-1}\|>\lambda)\le C_t\lambda^{-5/4}\). In particular its conditional first moment is \(O_t(a^{-2})\), uniformly even on exceptional transverse coordinates.

## Actual Schur correction and natural high-inverse scale

Now use the usual spin/color-complete fixed-rank deletion \(Q=I-R\): fixed finite raw spatial Fourier labels near zero and fixed finite raw temporal bands inside those labels, in the distributed AP frame. It is disjoint from the escaping reference kernel \(S\). Within the \(Q\)-affected spatial modes the coherent charged subblocks have a fixed \(c_t>0\) gap, because their effective detuning from the tuned longitudinal momentum is bounded away from zero; the neutral free subblock has at least the AP floor \(c/N\), and **commutes with the Fourier deletion**. Treating the neutral sector as fixed-gap would be incorrect.

Put \(J=R\ominus S\) for the retained hard space. At the reference \(D_{JJ}^{-1}=O_t(N)\): in the \(Q\)-affected charged blocks even arbitrary compressed high directions have fixed gap by the exact GW real part, in the neutral blocks the raw deletion commutes, and elsewhere no additional high deletion was used. The reference one-sided inverses \(D_{JJ}^{-1}D_{JQ}\) and \(D_{QJ}D_{JJ}^{-1}\) are \(O_t(1)\) because their charged terms lie in the fixed-gap affected spatial blocks and their neutral terms vanish. These bounds persist under the \(O_t(a)\) perturbation by the inverse identity, with loss \(O_t(Na)=O_t(r)\).

Eliminate \(J\) in the physical full matrix \(D\). Denote the resulting blocks on \(S\oplus Q\) by \(S_R,K,L,B_Q\), respectively, so \(S_R\) is the soft Schur of the actual **compressed high** \(RDR\) and the full Schur is \(S_F=S_R-KB_Q^{-1}L\). At the reference \(B_Q^{-1}\) is the \(Q,Q\) compression of the inverse on the complement of \(S\), thus \(O_t(N)\), and \(B_Q\) changes by \(O_t(a)\) using the two one-sided bounds above. It stays invertible with \(\|B_Q^{-1}\|\le C_tN\). A useful exact improvement over the square-gap argument is the following. If a unit vector \(x\in S\) has \(\|S_R x\|=s\), lift it to \(v=(x,-D_{JJ}^{-1}D_{JS}x,0_Q)\). Then \(Dv=(S_Rx,0,Lx)\), and the original GW identity gives
\[
 \operatorname{Re}\langle x,S_R x\rangle=\|S_Rx\|^2+\|Lx\|^2,
 \qquad \|Lx\|\le\sqrt{s}.
\]
Hence if \(\|K\|\le C_t a/N\), then \(\sigma_{\min}(D)\le \|S_F x\|\le s+C_ta\sqrt{s}\). The first inequality follows by lifting the same soft vector through the full hard block and using a trial vector of norm at least one. The high Schur triangular factors have uniformly bounded inverse norms because the soft-to-retained-hard couplings are \(O_t(a)\), so the event \(a\|(RDR|_R)^{-1}\|>\lambda\) implies \(s=\sigma_{\min}(S_R)\le C_t a/\lambda\) for \(\lambda\ge1\). On that good transverse set, uniformly over its angle fibers,
\[
 \mathbb P_\xi(a\|(RDR|_R)^{-1}\|>\lambda)
 \le C_t(\lambda^{-1}+\sqrt{a/\lambda})^{5/2}
 \le C_t[\lambda^{-5/2}+a^{5/4}\lambda^{-5/4}].                 \tag{1}
\]
In particular the true conditional first moment at the natural \(a^{-1}\) scale is bounded.

### An all-coordinate guarantee on a smaller chart

One can ensure \(\|K\|\le C_t a/N\) deterministically by narrowing just the transverse log radius to \(a/N\), retaining the same angle radius \(r\). Compare to the coherent field at the **same** detuning. Its mixed \(S,Q\) Schur blocks are exactly zero by disjoint spatial momenta. The perturbation is \(O_t(a/N)\); the \(J\)-inverse into \(Q\) is bounded by the one-sided statement, and the \(S\)-to-\(J\) one-sided inverse is \(O_t(Na)=O_t(r)\). The Schur difference identity therefore gives \(K=O_t(a/N)\). Everything in this smaller chart remains genuine independent-link Haar before weighting, and (1) holds at every transverse coordinate there.

### True Haar concentration on the larger transverse chart

The original transverse radius \(a\), without the extra shrink, also admits the averaged statement. At the exact coherent root the derivative of \(K=D_{SQ}-D_{SJ}D_{JJ}^{-1}D_{JQ}\) is
\[
 K'=P_S\,D'\big(P_Q-P_J D_{JJ,*}^{-1}D_{JQ,*}\big).
\]
Indeed all reference \(S\) couplings vanish at the root. Each normalized root soft row and each normalized raw Fourier \(Q\) column, lifted by the parenthesis, lie in single coherent spatial momenta and at most one folded temporal pair \(p,p+\pi\) in the charged sectors. The lifted columns have bounded norms by the fixed-gap charged and commuting neutral discussion; in the neutral sector the lift correction vanishes. Thus all these vectors have site sup norm \(O_t(V^{-1/2})\) including their unitary temporal spin/color frames. The same is true after applying either reference Wilson resolvent at \(\pm iy\), with an additional factor \(C_t/(1+|y|)\), because the resolvent is a uniformly gapped fixed-size matrix in each such coherent Fourier/folded block.

A derivative in a single independent link-log coordinate in the exact sign integral inserts a fixed-rank stencil at its endpoints. The two resolvent legs just estimated make the coefficient of every individual link variable in every \(K'\) matrix entry at most \(C_t/V\). The collective common \(g_\perp\) coordinates and the common angle coordinate individually preserve spatial translation at the coherent base, so their linear contributions to \(K'\) are **exactly zero**. After the exact Haar disintegration the remaining transverse link logs in their symmetric balls are centered independent variables (the Haar log density in each ball is even). The real and imaginary scalar terms in each \(K'\) entry are consequently sums of \(O(V)\) independent summands bounded by \(C_t a/V\). Hoeffding's exponential bound at threshold a fixed multiple of \(a/N\), and a union bound over the fixed-dimensional \(S,Q\) entries, give
\[
 \mathbb P_{\rm Haar,\xi}(\|K'\|>C_t a/N)\le C_t e^{-c_tN^2}.
\]
Independence here is only in the explicitly restricted product **base** measure, not in the physical weighted law.

This good transverse event can be chosen simultaneously for all \(|\varphi|\le r\). Indeed Taylor expansion of \(K\) along the straight combined logarithm direction from the reference gives uniform remainder \(O_t(N^3r^2)\ll a/N\). For this crude bound use first and second Wilson-sign derivatives bounded in the max-coordinate norm by the finite stencil and the fixed gap; differentiating the \(J\)-hard inverse twice costs at most \(O_t(N^3)\), and all these inverses exist throughout the chart by \(Na\ll1\) (or \(Nr\ll1\) in an undispersed coordinate estimate). The linear angle term is zero as above; the linear independent transverse variables do not vary when \(\varphi\) is changed on a fiber. Thus the same event controls \(K\) on its entire arc.

By the actual physical transverse marginal comparison, the exceptional event still has probability \(O_t(e^{-c_tN^2})\) under vacuum weighting restricted to this native chart. On good fibers use (1). On exceptional fibers use the earlier universal GW square-gap bound, whose conditional mean at the natural scale is \(O_t(a^{-1})\); multiplying by the exponential exceptional probability is negligible because \(a\asymp N^{-10}\). In fact the same averaged conditional tail (1) holds up to constants after absorbing the exceptional \(\exp(-c_tN^2)\min(1,(a\lambda)^{-5/4})\). In particular
\[
 \mathbb E_{\text{native Pf Gibbs}\,\mid\,\text{full chart}}\,[a\,\|(RDR|_R)^{-1}\|]\le C_t
\]
uniformly in cutoff for this standard fixed raw deletion. This is an actual averaged local high-inverse estimate rather than an upper bound on the bare coherent seam alone.

The physical conditional chart has polynomially small coordinate widths and its unrestricted Gibbs weight may be exponentially small; nothing here compares its integral with the entire physical-law Pfaffian or proves ambient RP. The constants depend on the fixed coherent angle and the specified finite raw band, not on \(N\).
