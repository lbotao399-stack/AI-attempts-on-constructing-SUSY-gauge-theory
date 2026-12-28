# Exact transverse-color lower-source-Hessian terms at the first E-mirror axis Fourier blocks

Same original E-mirror test, physical source, color normalization, and first-step flat classical K0 as independently accepted parallel-color note. Primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02. This computes K^O_2:K^S_0 in the two colors perpendicular to the Cartan background only, not the curved stationary transverse Hessian K^S_1,K^S_2.

In unit angular Landau gauge A0(x)=−epsilon b x1 e, A3(x)=−epsilon b x2 e, other links zero, oriented plaquette angles are epsilon b (01), −epsilon b (23). The physical left clover L1=F01+F23 is identically zero at that background, including the sine factors; all other L also vanish. The exact Hessian of O_E is therefore the difference of squared first derivative rows, global factor 8/t_s², and no curvature second derivative term multiplied by L.

For a root-based four-edge loop, denote epsilon b times integer P its total angular phase and epsilon b times integer θ its prefix phase at the insertion of a positive-link tangent: before the edge for positive traversal; after transporting the inverse edge for negative traversal. Let s be the traversal sign. For η perpendicular to the Cartan e, the derivative of the loop is \(s\,\operatorname{Ad}(\exp(e\epsilon b\theta))\eta\,\exp(e\epsilon bP)\). Its imaginary part is exactly rotation of η in the perpendicular plane by epsilon b(2θ−P), from quaternion multiplication and ηe=−eη. On the two complex helicity eigenlines each occurrence has derivative multiplier s exp(±i εb(2θ−P)). The Fourier phase of the tangent is evaluated at its positive-link coordinate. Average the four rooted quadrant loops, with their signed plane orientations, to obtain the actual clover derivative. The transverse directions i=0,2,3 have no midpoint Fourier phase for p along axis 1. For p=π/2 the positive-link coordinate phase is i^{x1}; for p=π it is (−1)^{x1}.

Let r0,r1,r2 be the Taylor coefficients of the clover derivative row in epsilon b for one positive helicity. The finite original quaternion loop incidence gives at p=(0,π/2,0,0):
\[
\begin{array}{c|c|c}
i & L_1 & L_2\\\hline
0 & (-i,0,i/2)&(0,0,0)\\
2 & (0,0,0)&(0,0,0)\\
3 & (0,i,0)&(-i,0,0)
\end{array}
\]
The opposite helicity flips r1 and does not change the epsilon² coefficient of squared norm, \(2\operatorname{Re}(\bar r_0r_2)+|r_1|²\). Thus i0 contributes −1, i3 contributes +1 and i2 zero. The actual flat K0 transverse stiffness is common K on i0,i2,i3 at this momentum; its longitudinal i1 is killed by the actual flat gauge identity. Consequently the entire transverse-color K^O_2:K^S_0 contribution in this block is exactly zero. The nonzero i3 first-order response is a genuine non-Abelian clover rotation that would be missed by applying scalar cosine to every color.

For p=(0,π,0,0), both at-flat clover rows vanish on the transverse space by the midpoint cosine, but the exact background first-order L1 derivative is i on both i0 and i3 for one helicity, zero on i2; L2 is zero there. The squared-norm difference coefficient is +2 per transverse-color helicity. Summing the two helicities and converting b=t_s/4 yields \(4\cdot 8b² K/t_s²=+2K\) for the actual lower term in this block. Here both K^O_0 and K^O_1 vanish on the flat transverse directions, but this note does not assert the entire curved action contraction absent without checking possible longitudinal contributions in the original fixed gauge connection and off-block K^S terms. The parallel color lower term is zero.

The exact checker uses Gaussian integers, with clover derivative rows scaled by eight to account for the 1/4 average and Taylor 1/2 factors. It returns scaled squared-norm differences (−64,0,+64) and (+64,0,+64), independently of the stationary fixture numeric κ. Thus the finite opposite-color *source-Hessian* part can change the sign and cannot be recovered from a scalar Abelian cosine; no actual physical operator coefficient or transverse curved Hessian value claimed.

## Independent audit
944_ward_math: narrow ACCEPT actual transverse-color lower O2:S0 blocks. Left positive tangent prefix versus negative after inverse fixes 2θ−P via anticommuting quaternion e; four oriented quadrant average and π/2,π Fourier phases correct. Opposite helicity reverses odd coefficients only. Independent Gaussian integer PASS2 scaled differences (−64,0,64)/(64,0,64); two helicities at pπ and b=t_s/4 gives +2K. No curved transverse K^S1/2 or longitudinal off-block exclusion inferred.
