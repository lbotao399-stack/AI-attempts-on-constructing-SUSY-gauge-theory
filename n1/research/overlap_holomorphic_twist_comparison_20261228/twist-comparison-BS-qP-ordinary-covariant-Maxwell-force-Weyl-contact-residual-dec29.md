# Covariant ordinary Maxwell force reduction and local current Weyl residual

This is a new source-level check of the nonlinear current-spectator completion, distinct from the prior held linear-current background and pure-gradient analysis. It shows exactly one genuine non-gradient local residual and its marginal residue. It does not claim that the actual original high qP or even all ordinary finite terms equal zero.

## 1. Upgrade the linear Maxwell identity before dropping gauge force terms

For the ordinary raw current \(J_\mu=s\,\Gamma(F)\gamma_\mu X\), \(\Gamma(F)=\frac12F_{ab}\gamma_a\gamma_b\), use the full covariant Bianchi and derivative, \(D_\mu=\partial_\mu+(g/2)\operatorname{ad}a_\mu\) in same raw convention. In the gauge-invariant contracted current a total derivative equals the sum of covariant derivatives. Clifford multiplication gives the exact ordinary identity
\[
\partial_\mu J_\mu=s\left[-(D_a F_{ab})\cdot\gamma_b X
                     +\Gamma(F)\cdot\gamma_\mu D_\mu X\right].
\]
This is the full covariant version of the previously checked linear Maxwell-spectator identity. For the genuine compact shell profile f and a fixed **free** compatible spectator spin polynomial, \(\gamma\partial X=0\), hence \(D_\mu X=\partial_\mu X+(g/2)[a_\mu,X]\). Integrate the exact divergence:
\[
\int\partial_\mu f J_\mu=s\int f(D_aF_{ab})\cdot\gamma_b X
-s(g/2)\int f\,\Gamma(F)\cdot\gamma_\mu[a_\mu,X] .
\]
The second term is a genuine covariant Weyl residual of a fixed free spectator, not the lower pure-gradient term. If the actual external equation is imposed covariantly then its own induced transformations and source corrections must be retained; do not set the commutator contribution separately to zero.

In the same raw ordinary convention \(S_g=\int F_{ab}^2/16\), functional derivative \(\delta S_g/\delta a_b=-(D_aF_{ab})/4\). In a complete gauge-fixed ordinary functional with other action \(S_{\rm rest}\) (matter, gauge fixing and ghost or any actual gauge-covariant completion), exact IBP for the held exterior coefficient \(f\gamma_b X\) gives
\[
s\langle f(D_aF_{ab})\cdot\gamma_b X\,Y\rangle
=-4s\left\langle \delta_{f\gamma X}Y-Y\delta_{f\gamma X}S_{\rm rest}\right\rangle .
\]
The exterior parameter is independent of the integrated fields here; its true odd order is polarized after the even functional identity. This relation includes normalizer/contact terms if normalized. In perturbation theory it means the nonlinear **Wilson gauge-action force** term cancels the variation of \(S_{g,3}\) coming from the linear-force Gaussian IBP of the same complete product. It does NOT cancel the variation of the P curvature itself, the matter action, or the gauge-fixing/ghost source; the latter must be handled by the genuine complete Ward. In a true background-covariant ordinary gauge organization, the difference from a fixed Lorenz gauge must be included (no naive gauge-fix deletion). This is a source reorganization, so do not add the gauge-cubic line diagram to its force replacement again.

The original lattice counterpart has the exact undivided gauge FE (3),(4) of Schedule FE 674823e519b703f01a1f50f78ac91f3258a65b38, including \(\dot D\) insertions, \(B\) two-deletion, scalar/trace and variations of all true transports. The actual physical high current divergence/force normalization and full proper/source identity to this ordinary expression are still required. The continuum identity alone does not establish them.

## 2. The non-gradient current residual from exact same-dual curvature contact

For the usual selected current spectator, the held output row1 of \(\gamma_\mu X\) is parallel to its null momentum, hence the local classical background in §1 first term is pure gradient. But \(\Gamma(F)\gamma_\mu[a_\mu,X]\) sees also the other **row0**. Compute its exact contact with the P highest curvature \(F_{nm}\) using the same raw gauge covariance \(\langle a_a a_b\rangle=4\delta_{ab}/k^2\). The mixed gamma numerator is
\[
{4\over k^2}(\gamma\cdot k)\left[(k\cdot n)(\gamma\cdot m)-(k\cdot m)(\gamma\cdot n)\right].
\]
The upper two-by-two chirality block is exactly \(8 E_{10}\), momentum-independent, not merely an angular identity. The exact symbolic checker verifies all four upper entries before division by \(k^2\); hence the position distribution is the actual local δ contact with that factor. The lower chirality is not the same and is not used on the selected current row. This same-duality local contact is crucial: at separated roots it disappears, but f in the shell Ward is identically 1 near P, so it cannot just be dropped.

Thus the covariant Weyl residual in this branch becomes a genuine local ordinary P-root term: P curvature line contacting the current F, current A contracted to the responding hard spin, and other P spin a literal spectator. The remaining current row is \(\tilde b_e=(\gamma_\mu)_{0,s_e}\), explicitly \(\tilde b_{0,1}=(-i,-1,0,0)=n\), \(\tilde b_2=(0,0,-i,1)=-m\). It is not parallel to the previous external null direction; the earlier pure-gradient proof for row1 cannot eliminate it. When derivatives act on the P curvature contact they differentiate the actual product \(f a X\). Since f=1 near the contact root, the curvature derivative factors are evaluated at \(-k+\ell\) rather than \(-k\); hard responding derivative momentum is \(q+k\). This is the literal local source distribution, not a pointwise angular discard.

The color is \(\epsilon_{DCe} (T_C)_{Ad}\) contracted with the original P color and actual odd permutation, opposite to the earlier curvature-connector color \(\epsilon_{DeC}\). Exact color sum for every responding spin and d,e,f permutation is +1 before literal P coefficient (the former curvature connector had −1). In common **stripped** ordinary units relative to the earlier held Maxwell background (−4s and raw gauge covariance4, two shared stripped vertices), the local residual coefficient is 2: current curvature contact 8 times raw gauge line4 times −s versus −4s times raw gauge line4. P b normalization common cancels. The raw (g/2) adjoint normalization must be the SAME on both vertices; we are comparing ordinary relative units, not claiming this as selected physical current normalization.

## 3. Exact local marginal kernel and a useful covariant cancellation check

With \(q=u\,dir_d,\ell=v\,dir_e,p=k+q\), the stripped response numerator for this local residual is \(i(\gamma\cdot p)(\gamma\cdot\tilde b_e)\) and denominator \(k^2 p^2\). Multiply each actual P coefficient by2, the signed +1 residual color, the literal hard derivative h(p), curvature derivative product c(−k+ell), and unchanged spectator. Extract u^d v^e with original \((-i)^{d+e}\). The exact homogeneous leading −4 angular residues in the six permutations (d,e,f)=(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0) are
\[
0,\quad0,\quad0,\quad1/3,\quad-1/9,\quad-1/9,
\qquad \text{total }+1/9.
\]
This is a genuine nonzero local ordinary source kernel. It cannot be dropped as a pure-gradient response.

Independently split the preceding ordinary gauge mixed response into P-clover variation, Wilson force cubic variation and background-gauge-fix variation (all with same prior source/color factor, pre force-reorganization), and compute their exact sphere residues:
\[
\begin{array}{c|rrrr|r}
(d,e)&(1,2)&(2,1)&(0,2)&(2,0)&\mathrm{sum}\\
\mathrm{clover}&-1/3&1/9&0&1/9&-1/9\\
\mathrm{Wilson\ force}&1/3&-1/9&-1/18&-1/18&1/9\\
\mathrm{gauge\ fix}&0&0&0&0&0
\end{array}
\]
The old full gauge response total is zero as before. In the exact covariant force reorganization of §1 the Wilson-action variation is canceled by the actual nonlinear force term, rather than independently retained. The residual current Weyl contact contributes +1/9, exactly canceling the remaining P clover term −1/9 in the selected marginal sphere sum; hard sequential spin residue and gauge-fix residue are both zero independently. This is a non-fitted UV log consistency of the covariant organization (not equality of all integrands; clover and residual differ pointwise, their sphere means cancel). It is also a precise check that a local pure-gradient reduction cannot simply discard the current nonlinear covariant Weyl correction.

The massless local residual still requires the true proper extension, matching relative covariant spin/EOM source and current/force/contact/ghost field normalization; in a scaleless ordinary loop neither finite part nor regulator dependence follows from zero net log. The prior Gaussian soft endpoint/outer profile issue likewise remains. The resulting proof does not claim that the new covariant angular cancellation computes the complete ordinary qP or physical Q2. No score.
