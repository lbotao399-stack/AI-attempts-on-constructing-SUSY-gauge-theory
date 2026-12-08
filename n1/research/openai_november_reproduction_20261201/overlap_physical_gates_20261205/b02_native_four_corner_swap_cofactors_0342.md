# B02: conditional swap odds on four actual overlap fields

Freeze exterior links and allow independent replacements in two physically separated sets \(A,B\), so the bare local Wilson and collar factors separate once the exterior is fixed. Keep the original positive mass, gauge law and AP. On four admitted combinations let \(D_{ij}\) be the four actual overlap matrices, \(G_{ij}=D_{ij}^{-1}\), \(L=D_{10}-D_{00}\), \(R=D_{01}-D_{00}\), \(E=D_{11}-D_{10}-D_{01}+D_{00}\). The gapped donor sign expansion places one finite-stencil endpoint difference at each separated set in the mixed term. The intervening exponentially local donor resolvents give \(\|E\|_1\le \mathrm{poly}(N)e^{-cN}\) at fixed physical separation, without a path through the collar. These are differences of four allowed histories.

A direct ordered rectangle identity is
\[
 G_{10}(D_{11}-E)G_{01}=G_{00}-G_{10}L G_{00}R G_{01}.
\]
Multiplying on the left by \(D_{00}\) and using \(D_{00}G_{10}LG_{00}=LG_{10}\) gives
\[
 \frac{\det(D_{11}-E)\det D_{00}}{\det D_{10}\det D_{01}}
 =\det(I-LG_{10}RG_{01}).
\]
The alternative \(\det(I-LG_{01}RG_{10})\) is equal: conjugate to \(l=D_{00}^{-1}L\), \(r=D_{00}^{-1}R\), use that \(l\) and \(r\) each commute with its own \((I+l)^{-1}\) or \((I+r)^{-1}\), and cycle the determinant factors. No mixed commutation of \(L,R,G_{10},G_{01}\) is assumed. The \(E\) error in actual log absolute determinant is at most \(C m^{-1}\|E\|_1\) by a determinant expansion around \(D_{11}\). The \(L\) and \(R\) endpoints are anchored at their own changed links, leaving two actual far cross-resolvents at different corners. Neither propagator is evaluated on a deleted-Pfaffian law.

Write \(P=p_{00}p_{11}\), \(Q=p_{10}p_{01}\) for the actual positive Pf magnitudes. The bounded conditional swap score is
\[
 \chi=\frac{P-Q}{P+Q}=\tanh\!\left[\tfrac12\log(P/Q)\right]
      =\frac{P^2-Q^2}{(P+Q)^2}.
\]
Up to the stated exponentially small additive error in this bounded score, the numerator has the explicit polynomial representation
\[
 \sum_{j\ge1}(-1)^j
 \operatorname{Tr}\!\left[(\wedge^j L)C_j(D_{10})(\wedge^j R)C_j(D_{01})\right],
 \qquad C_j(D)=\det D\,\wedge^j D^{-1}.
\]
The denominators are exactly the original \((P+Q)^2\). The cofactor identity is Jacobi's complementary-minor formula. If all four histories are admitted but a bare factor vanishes, use the actual pair density in the covariance integral (or take the corresponding limit); no division by the bare collar is needed.

For a normalized density \(\mu_{ab}\) on the two changing regions with exterior fixed, put \(\Delta F=F(a)-F(a')\) and \(\Delta G=G(b)-G(b')\) for the two region observables. Then
\[
 \operatorname{Cov}(F,G\mid{\rm exterior})
 =\tfrac14\int\Delta F\Delta G(\mu_{ab}\mu_{a'b'}-\mu_{ab'}\mu_{a'b}).
\]
The bare local factors cancel in the pair odds wherever both products are nonzero. Consequently the absolute conditional covariance is bounded by \(\tfrac12 E_{\mu\otimes\mu}|\Delta F\,\Delta G|\,|\chi|\). This is a saturated conditional test with the actual two histories and original marks. It needs a source-normalized bound on this weighted swap expectation and, for the ambient covariance, an additional bound on the covariance of the conditional means. Gauge rotations of the endpoint frames alone cannot annihilate the weight: a local plaquette-gradient and its Lie-algebra chord transform together and their dot product is \(-\sin^2\theta\). No reflection-positivity or score conclusion is asserted.
