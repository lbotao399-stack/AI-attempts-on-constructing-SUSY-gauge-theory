# Pure BF two-loop marked product u star u: all three topologies and independent derivation sign check

Dedicated LLC–lattice twist comparison, formal target only. Exact LLC v2 main.tex blob03cf6561b8a6c42e03b77ed6a5c686c1da0d7363 at commit f927e3492c1c8b730026041478fcc8ab62741a4a, immutable eq-productedges, eq-product2A (paper (6.33)), eq-2-34 (marked one-loop), eq-2-16 (Q1), eq-A-16/17 (corrected signed component derivative), exact Leibniz (6.16). Pure BF, \(u=\sum b_A^2\), g in the original coupling normalization. The two odd auxiliary coefficient measures must be applied in their written order, and their sign is independently checked below without assuming this convention. No actual lattice product coefficient is asserted.

## 1. Exact two-loop marked topologies

The original full physical edge order includes the final auxiliary marked edge, and the three topologies are fan (13,14,23,24,34), \(\Gamma_A=(12,13,23,24,34)\), \(\Gamma_B=(12,14,23,24,34)\), with A and B at vertices3 and4. These are the exact three terms of (6.33), not just one chosen connected diagram. For b-only roots A=B=u, the component graph is pure BF: any matter path with an endpoint at b-only source must use a c spoke there, and matter internal links cannot connect to a pure b surviving endpoint; in the two independent fan components each vertex has two c spokes, in the asymmetric tree pure output demands b/c throughout. Thus the given component extraction with the correct pure propagator refers only to pure BF.

At zero displacement \(\delta u/\delta C=-2ig\,b\) and \(\delta^2u/\delta C\,\delta C=2(-ig)^2\delta=-2g^2\delta\). Use \(D_{2}(b_X,b_Y)=(\partial_{+\dot a}\partial_{+\dot b}b_X)(\partial_+{}^{\dot a}\partial_+{}^{\dot b}b_Y)\).
- The \(\Gamma_A\) term vanishes: both derivatives with respect to the A insertion coordinate act on its residual letter polynomial after two b differentiations; this is a constant. All displacement exponents reduce at zero for undifferentiated input u.
- The \(\Gamma_B\) term retains one b from A and one output b from its one auxiliary measure. Its fixed factor in eq-product2A is \(-1/(32\pi^2)^2\), integral \(\int r_1 r_2 r_4=1/24\). The input factors \((-2ig)(-2g^2)\) and output coefficient \(1/(ig)\) multiply to \(4g^2\); color \(C_{XZR}C_{RYZ}=C_A\delta_{XY}\) after the B Hessian. Hence \(\Gamma_B=-C_Ag^2/(6144\pi^4)\sum_X D_2(b_X,b_X)\).
- The two-component fan term in (6.33) has prefactor \(1/[2(32\pi^2)^2]\). Both A,B are entirely consumed, so \(\partial_3\) kills their remaining coefficient and the two dotted factors are \(r_1r_3(\partial_1\wedge\partial_2)(\partial_2\wedge\partial_1)=-r_1r_3(\partial_1\wedge\partial_2)^2\). The exact integral of \(r_1r_3(1-r_2-r_4)\) is \(1/24\). Both root Hessians give \(4g^4\) and each output b contributes its single \(\vartheta^{(i)}/(ig)\), so before the two auxiliary measures the coefficient is \(-4g^2\vartheta^{(1)}\vartheta^{(2)}\). The written ordered odd measures act rightmost first; extraction of \(\vartheta^{(1)}\vartheta^{(2)}\) gives −1 (the second left derivative crosses odd \(\vartheta^{(1)}\)). Same for each degree-three odd top-form auxiliary variable of the exact LLC encoding. Thus the coefficient after the two measures is \(+4g^2\), and the dotted reversed product gives the remaining minus. Color \(C_{XYZ}C_{UYZ}=C_A\delta_{XU}\), giving \(\Gamma_{\rm fan}=-C_Ag^2/(12288\pi^4)\sum_X D_2(b_X,b_X)\).

Summing the three terms, with SU2 \(C_A=2\):
\[
 \boxed{[\hbar^2](u\star u)=-\frac{g^2}{2048\pi^4}\sum_A
           (\partial_{+\dot a}\partial_{+\dot b}b_A)
           (\partial_+{}^{\dot a}\partial_+{}^{\dot b}b_A).}
\]
This is a literal marked representative product, not a quantum cohomology class of u (u has nonzero Q1).

## 2. Independent sign check from the exact ordered derivation equation

Because ambiguous auxiliary measure ordering could otherwise change the first fan sign, the companion exact rational checker verifies the sign by a separate coefficient of \(Q(u\star u)=(Qu)\star u+u\star(Qu)\), using **only one auxiliary measure at a time** in Q1 and m1. It is not inferred from the desired two-loop answer.

Write \(m_i=[\hbar^i]\star\); use the already corrected \(Q_1 u=(g^2/16\pi^2)\sum (b_{a,+}c^a_- - b_{a,-}c^a_+)\) and \(m_1(u,u)=-g C_{XYZ} b_{X,+}b_{Y,-}b_Z/(8\pi^2)\), choose \(\epsilon^{+-}=1\) for this component test (simultaneous reverse leaves squared-order result unchanged). The derivative signs and coefficient assignments are the actual eq-2-16 shifted two endpoint rule and eq-2-34 marked rule, using the original \((-z/2)^m/m!\) derivative-letter extraction. The test monomial is \(b_{1,+}\,b_{2,--}\,c^3_+\) (indices1,2,3 color; plus/minus dotted).

At order \(\hbar^2\):
\[
 Q_0m_2(u,u)+Q_1m_1(u,u)+Q_2(u^2)
  =m_1(Q_1u,u)+m_1(u,Q_1u).
\]
No Q2u term, since too few spokes. The raw Q2(u²) contains an undifferentiated spectator b, hence has zero target coefficient. Likewise m1(Q1u,u) leaves one undifferentiated b in its second insertion, which is fixed at origin and not differentiated by the marked insertion shift. Both target coefficients vanish exactly.

For Q1 m1, the spectator must be the plus-derivative b1. The two consumed slots are \(b_{Y,-},b_Z\), and both ordered assignments appear. Original Q1 shifts \(x_1=(1-r_1)z_1+r_1z_2,\ x_2=r_2z_1+(1-r_2)z_2\). Extra minus derivative from a consumed input jet distributes onto the two endpoints with the literal coefficients \((1-r_1),r_2,r_1,(1-r_2)\) depending on its spoke. Their simplex moments are \(1/3,1/6,1/6,1/3\). The independent signed color tensor \(\sum C_{1YZ}T_YT_Z=-T_1\); reverse assignment gives \(+T_1\). The endpoint order coefficients (b first vs c first) and dotted alternating contraction then give the signed sum \(1/3-1/6-1/6+1/3=1/3\) times the prefactor \(+g^3/(512\pi^4)\). Thus \([b_{1,+}b_{2,--}c^3_+]Q_1m_1= g^3/(1536\pi^4)\).

For m1(u,Q1u), contract either the b or the c derivative at the second insertion. If b is contracted, its residual c must be \(c^3_+\), thus its b derivative is minus. The output and surviving A derivative distribution gives the two moments \(1-r_1\) and \(r_2\), with color and dotted signs reinforcing. Their integral sum is \(1/2\) and coefficient \(g^3/(512\pi^4)\). If c is contracted, its residual b is \(b_{1,+}\) and the vertex output is \(c^3_+\); the additional minus derivative must hit the A b, with r2 moment1/6. The auxiliary odd factor from \(\delta C\,c=\vartheta/(ig)\) passes the output odd c exactly once; its sign together with \(C_{321}=-1\) yields coefficient \(g^3/(1536\pi^4)\). Hence the total target coefficient in m1(u,Q1u) is \(g^3/(384\pi^4)\). The checker enumerates all color/slot choices and the differentiated displacements, not just these surviving assignments by hand.

The exact required \(Q_0m_2\) target is therefore \(g^3/(512\pi^4)\). The relative Q0 of \(\sum D_2(b_A,b_A)=2\sum(b_{A,++}b_{A,--}-b_{A,+-}^2)\) has this target coefficient \(-4g\), from \(Q_0b_{2,++}=-2g[c_+,b_+]_2+\cdots\). Thus m2 scalar must equal \(-g^2/(2048\pi^4)\). This independently selects the negative two-component fan sign and rejects the opposite interpretation of the written auxiliary measure order. It also cross-validates the first marked and Q1 component signs in a nontrivial second-order product consistency check. No Q2 sign was inferred here from a target that happens to omit its term; the corrected signed Q2 remains independently fixed by Appendix A.

This comparison is an additional explicit original marked kernel test for the physical \(F_{++}^2\) pair and source derivative/contact normalization at total dimension8. The actual lattice marked finite-part matrix and higher weak coefficient on that pair are still unproved. In particular a formal nonzero representative product is not the exact physical chiral ring relation or a genuine d2 on a Q1 survivor.
