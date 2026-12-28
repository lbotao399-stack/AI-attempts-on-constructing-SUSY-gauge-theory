# Complete relative two-curvature/one-spin dotted-scalar marked response chamber

December 28, 2026. Extension of the independently accepted ordinary two-arm component calculation. Second ordinary component calculated with the opposite marked ordering; no actual lattice coefficient is inferred. Primary and conventions exactly those of the companion ordinary first and second marked background notes, LLC v2 Eq2.34 and corrected Eq-A-16. All operators here are relative classical jet representatives, not densities modulo total derivatives.

## 1. Finite chamber dimension

The target pure BF field count at the first marked interaction between u and c1 is exactly two commuting b letters and one odd c derivative: there are three input b slots and one input c derivative, one bcc vertex, and two b-c contractions. No independent matter term is present. On the declared classical relative physical chamber, \(\partial_{+\dot a}c\) is a right Weyl spin letter (engineering weight 3/2), b is the highest self-dual curvature (weight2), and extra holomorphic derivatives have weight1 and undotted weight1/2. The total physical weight \(17/2\) and highest undotted weight \(7/2\) therefore require three extra holomorphic derivatives distributed among these three letters. Free Weyl EOM makes the differentiated right spin fully symmetric in its dotted indices; curvature holomorphic derivatives are commuting and symmetric. No antiholomorphic derivative occurs in the relative chamber. The undifferentiated ghost is not a physical letter.

There is a unique invariant rank-three SU2 adjoint color tensor up to scalar, the antisymmetric \(\epsilon_{ABC}\). One elementary proof: the adjoint is the standard real SO3 vector, and rotations by π around coordinate axes force a rank-three invariant to have one occurrence of each of the axes. A rotation by π/2 around any coordinate axis interchanges two of the remaining axes with one sign, forcing complete antisymmetry. Epsilon is invariant under all rotations. Thus no symmetric d-tensor or a second invariant color contraction exists. The two b letters are even and interchangeable with no Fermi sign; the one remaining c slot is odd and there is no second odd slot to switch. Interchanging the two b slots therefore forces complete antisymmetry of their combined alternative derivative placements in the color contraction.

If derivative counts on the b letters are a,b and on the spin letter k, then \(a+b+k=3\). Their dotted symmetric tensor ranks are \(a,b,k+1\), summing four. Invariant dotted tensors of rank four are spanned by the three pairings of two epsilon tensors (one relation). For example the Cartan weight-zero space in four copies of the spin-1/2 doublet has six basis vectors, those with two plus and two minus entries. The raising equations on the four vectors with three plus and one minus have the unsigned incidence matrix of choosing the two minus positions: each column is indexed by a pair of positions and nonzero in exactly its two position rows. Its four rows are independent (a row relation would say \(c_i+c_j=0\) for every pair, forcing zero). Hence the invariant space has dimension at most two, and two epsilon pairings are manifest independent. Symmetric slots prohibit a contraction of two of their own indices.

Classify the rank allocations:
- (a,b,k)=(1,2,0) and swap: the sym² b must use one index paired with the sym¹ b and one with the spin; unique invariant.
- (0,2,1) and swap: two sym² tensors pair uniquely; unique invariant.
- (1,1,1): the two sym¹ b slots must couple symmetrically to the spin sym²; this vanishes by antisymmetric color and exchange of the two identical once-differentiated even b slots.
- all other distributions (up to b swap) have one symmetric rank≥3 and at most one index outside it, which cannot contract without a forbidden within-slot pair.

Thus exactly two independent relative dotted scalars with this field count and engineering/spin weight remain, before taking any quantum cohomology:
\[
\begin{split}
 T_1={}&\epsilon_{ABC}
  (\partial_{+\dot a}b_A)
  (\partial_{+\dot b}\partial_{+\dot c}b_B)
  (\partial_{+\dot d}c^C)\,
       \epsilon^{\dot a\dot b}\epsilon^{\dot c\dot d},\\
 T_2={}&\epsilon_{ABC}b_A
   (\partial_{+\dot a}\partial_{+\dot b}b_B)
   (\partial_+{}^{\dot a}\partial_+{}^{\dot b}c^C).
\end{split}\tag{1}
\]
They are independent since their distributions of b-derivatives differ; more concretely the component \(M_1=b_{1,+}b_{2,--}c^3_+\) has coefficient -1 in T1 and zero in T2, and \(M_2=b_1 b_{2,--}c^3_{++}\) has coefficient +1 in T2 and zero in T1. Here \(\epsilon^{+-}=+1\), and all displayed colors are literal positions in one invariant completion, not independent noninvariant detectors. Total derivatives are kept as genuine local jets; possible Leibniz relations expressing a combination as a total derivative do not set it to zero. This is a **cochain chamber**, not a claim both classes survive Q0.

## 2. Second component in the ordinary forward ordering

Use exactly the companion note's \(U=f^2,\ H=(\partial_n f)X_--(\partial_m f)X_+\), normalized input u=U/64, c1=H/(64ρ_Xπ²), output conversion 32ρ_X and hence raw-to-target factor 1/(128π²). The new target raw output is \(f_1(\partial_m^2f_2)(\partial_n X_{3,+})\). In \(U(x)H(0)\), a gauge-gauge cross tree leaves the spin spectator at the fixed H root, undifferentiated. A mixed gauge-spin tree leaves a once-differentiated curvature at that fixed root, while the target has curvature derivative counts 0 and 2. Both zero. Endpoint covariant source completions are included in the ordinary relative kernel of the companion note. Thus the cross-root ordinary forward term has zero M2 coefficient.

## 3. Ordinary reverse ordering, gauge-gauge arm

In \(H(x)U(0)\), the undifferentiated U spectator can now be color1. H's spin spectator must be color3,+ with first soft n derivative, supplied by Taylor factor \(p_n(x)\). The H gauge term has sign minus and derivative \(\partial_{x,m} f_3(x)\). The external background f2 has harmonic second m derivative with normalized polynomial \(p_m(z)^2/2\). The two contracted gauge slots give color \(\epsilon_{321}=-1\); the O root gives two choices. As in the companion note the raw overall factor after the log coefficient is \(g\epsilon_{321}/(2\pi^2)\).

For P2=(X²+XY+Y²)/6, X=p_m(x), Y=p_m(y), apply
\[
 \mathcal L'=\partial_{x,n}\partial_{x,m}\partial_{y,m}
               -\partial_{x,m}^2\partial_{y,n}
\]
to \(P_2\log R\). At y=0 all derivatives hitting only the log cancel. The cross terms are
\[
 P_{x,m}\partial_{x,n}\partial_{y,m}\log R+
 P_{y,m}\partial_{x,n}\partial_{x,m}\log R
 -2P_{x,m}\partial_{x,m}\partial_{y,n}\log R
 =-2p_m NM/R^2 .
\]
The remaining terms
\(P_{x,m\,y,m}\partial_{x,n}\log R-P_{x,m\,x,m}\partial_{y,n}\log R=N/R\).
Multiply the soft spin spectator \(p_n\) and average: \(-2/24+1/4=1/6\). Therefore raw contribution \(-g/(12\pi^2)\), normalized \(-g/(1536\pi^4)\).

## 4. Ordinary reverse ordering, mixed gauge-spin arm

The H spectator is now the color2 \(\partial_m f_2(x)\) term, with Taylor factor p_m to supply its second m derivative. Its hard spin is dotted+ and the sign of H is minus. Gauge hard line at fixed U has color1 and external soft spin is color3,+, with linear n derivative, \(X_3(z)=p_n(z)X'_3\). The same exact positive-exponent Majorana crossed covariance as the companion note now has spin at x and gauge at y; its sign is unchanged since the gauge slot is even. Before curls the raw covariance is
\[
 -2g\epsilon_{312}\int G_0(y-z)
       (\gamma^\rho\gamma_\nu)\partial_{x,\rho}G_0(x-z)X_3(z)\,dz .
\]
Curl at y, two U choices and the minus H give \(+4g\epsilon_{312}\) multiplying the covariant derivative matrix of the convolution; the log coefficient makes this \(-g\epsilon_{312}/(4\pi^2)\). The exact same native gamma blocks now give
\[
       (\gamma^\rho\gamma_m)_{\dot+,\dot+}=0,\qquad
       (\slashed{x}\gamma_n)_{\dot+,\dot+}=2N .
\]
Hence its derivative operator on \(P_1\log R\), \(P_1=(p_n(x)+p_n(y))/2\), is \(-2\partial_{y,m}\partial_{x,n}\). At y=0 this gives
\(-4p_n NM/R^2+2M/R\). Average with remaining Taylor spectator p_m: \(-4/24+2/4=1/3\). Color \(\epsilon_{312}=+1\) gives raw \(-g/(12\pi^2)\), normalized \(-g/(1536\pi^4)\). So the combined ordinary M2 coefficient of the reverse ordering is \(-g/(768\pi^4)\).

## 5. Independent exact formal reverse target

Eq2.34 with A=c1, B=u and derivatives in A at z1, output shifted by \(r_1 z_1+(1-r_1)z_2\), surviving A shifted by \(r_2(z_2-z_1)\). For M2 the untouched B spectator is b1. The surviving A derivative plus the explicit ∂A in the kernel gives its required order-two jet, so the consumed derivative in A MUST hit the surviving interaction output (z1 moment r1, integral1/6), not the surviving A.

If the consumed A slot is b of color3 with derivative −, its residual c has derivative + and the kernel's ∂A must be +; the surviving output b color2 has derivative − twice. Thus color ε231=+1, C1's dotted sign ε^{-+}=−1 and kernel ε^{-+}=−1. Exact component prefactor for the marked contraction is −1/16 times C1's 1/16, the same as the already verified forward assignment (there is no extra odd cross for the b hit). Multiply the signs and moment1/6 to get \(-g/(1536\pi^4)\).

If consumed A slot is c of color2 with derivative +, its residual b has derivative − and the kernel ∂A is −; surviving output c color3 has derivative + twice. Color ε321=−1, C1 dotted sign ε^{-+}=−1, kernel ε^{+-}=+1. The odd auxiliary coefficient derivative passes the output odd c once; the prefactor is again \(-1/16\) times C1's 1/16 with the independently verified corrected Appendix-A minus. The moment1/6 again gives \(-g/(1536\pi^4)\). The sum is exactly the ordinary reverse result. The formal forward target is zero for the fixed B derivative spectator reasons of §2.

## 6. Complete marked response in this relative chamber

Combine the earlier independently checked M1 result and these M2 values, and use their independent components in (1). In the same literal relative representative and marked ordering prescription,
\[
 \boxed{\quad
 m_1(c_1,u)+m_1(u,c_1)
    =-\frac{g}{384\pi^4}T_1-\frac{g}{768\pi^4}T_2 .
 \quad}
\]
This is the full two-b/one-spin highest undotted, dotted-scalar relative chamber. The pure BF formal output is exactly in this chamber. For the ordinary cross-root first-weak maximal tree, the only possible alternative three-letter odd count is three spin; connecting both gauge roots then would require a free same-highest gauge-gauge edge (one Aλλ vertex has only one gauge leg), which is zero in this separated ordinary kernel. No claim about arbitrary physical proper contact/alias outputs follows. The two ordinary calculations reproduce the two formal marked components without using the target values to infer signs. This remains an ordinary relative/EOM benchmark. The actual original lattice weak1 source/receiver and covariant equation transfer, elementary relative weak rate, and individual raw Q2 cochain matching remain open; no d2 survivor or score.
