# Both arrows of the pure two-letter complex in the selected physical theory

**Conditional result.** On the selected $SU(2)$ separated quotient, the highest curvature square, the two highest-current components and the dotted gluino scalar with their holomorphic total derivatives carry the same three-term complex as [the pure relative tree classes under the triangle](twist.md#3-the-complete-pure-relative-two-letter-sector). In compatible component units **both** signed leading coefficients agree. The exact physical module admits a chain isomorphism after a specified finite rescaling. Its only internal cohomology is the undifferentiated dotted scalar. We make no assertion here about its incoming boundaries from all other physical operators.

## 1. Physical hypotheses, signs and the exact module

Use the original massless adjoint-overlap trajectory with four spin cuts, no external center background, zero angle and the selected $e=0$ quotient. Assume all hypotheses of the following research results on the very same charge, current and centered separated fields.

* [Algebra `1, (13), (17) and (22)](../overlap_supercharge_algebra_dec25.md), with the value $\kappa_1=-4r_A/3$ just after (22). We denote its $a,r$ by $a_Q,r_A$.
* [Exact curvature square (1)–(2)](../overlap_np_curvature_square_dec26.md) and [conditional leading result (A)](../overlap_np_physical_curvature_leading_conditional_theorem_dec26.md). In particular $\kappa\ne0$, $r_A\ne0$ and $a_Q>0$. Use the [inverse dotted correction](../overlap_np_curvature_kappa_rA_leading_coefficient_audit_dec26.md) and the [positive current amplitude](../overlap_np_curvature_cross_family_clarification_dec26.md).
* [Short-distance theorem 1](../overlap_short_distance_dec25.md) on fixed separated smooth profiles with the nonzero leading component amplitudes used in (A). For the absolute leading comparison in section 3 add the joint hypotheses of [the signed four-root bridge, sections 1–6](../../overlap_np_signed_bridge_20261228/np-qO-same-physical-four-root-signed-absolute-bridge-frozen-dec28.md). The result in section 5 there supplies the signed physical coefficient in its calibrated coupling. We do not reprove that estimate.

Set $k_i=\partial_{+\dot i}$ and
$$
 O=O_{++++},\qquad V_i=J_{+\dot i+},\qquad M=\bar\varphi,\qquad
 d=q_-,\qquad L(V)=k_2 V_1-k_1 V_2 .
$$
Thus $\epsilon_{-+}=-1$, the dotted **lower** $\epsilon_{\dot1\dot2}=-1$, the dotted **upper** $\epsilon^{\dot1\dot2}=1$, and $\partial_+{}^{\dot i}V_i=L(V)$. The exact identities on this domain are
$$
 \boxed{\quad d O=\kappa L(V),\qquad
        d V_i=\eta k_i M,\quad \eta=-\tfrac23 a_Q r_A,\qquad d M=0 .\quad}   \tag{1}
$$
The middle equality is worth checking. In Algebra (22) put $\gamma=-,\ \alpha=\beta=+$. The first epsilon is zero, the second is $-1$, and the prefactor is $+2r_A a_Q/3$. No trace improvement survives in $J_{+\dot i+}$. The first equality is the curvature-square theorem and the last is Algebra (13). Charge and spin exclude a number in these components. A derivative of a profile keeps its support. Use the very same separated shell and move derivatives onto tests to extend (1) to **every finite** polynomial in $k_1,k_2$. This statement needs no independent renormalization of those total derivatives and no coincident insertion.

**Independence.** Under the stated separated free comparisons these four generators have no polynomial relations over $R=\mathbb C[k_1,k_2]$. Their three chiral charges are distinct modulo four, leaving only the current pair to test together. For any proposed relation choose its top homogeneous degree $m$. Apply it on scaled fixed smooth profiles, with the appropriate power of the reference length to remove $m$ derivatives, and test the reflected separated norm. Lower derivatives are suppressed by powers of that length. Within each charge sector divide by the same nonzero native free amplitude on both sides of the norm. The fixed-profile comparison applies to the finite list of differentiated profiles, including derivatives higher than the number of seminorms in the theorem, because the input profiles are smooth and the list is fixed. The resulting top relation would have zero separated free norm.

For clarity, nonvanishing of the free polynomials can be checked on two-particle amplitudes. On the complexified null shell use momenta $\lambda\tilde\lambda,\mu\tilde\mu$, so $k=\lambda_+\tilde\lambda+\mu_+\tilde\mu$ up to a common nonzero Fourier factor. The highest curvature has wavefunction proportional to $\lambda_+^2$ and the dotted spinor to $\tilde\lambda_i$, by the free Maxwell and Weyl polarizations. The two scalar sectors thus read a nonzero multiple of $\lambda_+^2\mu_+^2$ and of $\det(\tilde\lambda,\tilde\mu)$ respectively on equal color. The current pair reads $\lambda_+^2\tilde\mu_i$. The total $k$ varies on an open set and for fixed generic $k$ the vector $\tilde\mu$ can be varied freely by changing $\tilde\lambda$. Thus a zero amplitude forces every top coefficient to vanish. One can test on the physical cone first. A polynomial identity in spinors and their complex conjugates on an open real patch extends to independent complex spinors by writing real and imaginary parts. In the free norm a nonzero amplitude on an open patch is detected by suitable smooth positive-time smears with reflected support disjoint, by the positive two-particle spectral integral. Color sums give a positive multiplicity. This contradicts a top relation and proves the assertion. It also detects $L(V)$ without an assumption that a nonzero coefficient alone makes its target nonnull.

It follows that (1) is a subcomplex with free modules $R,R^2,R$. Squaring is zero by commutation of the two derivatives. Its cohomology is $\mathbb C M$ by the Koszul calculation. In particular
$$
 k_i M=d(V_i/\eta),\qquad
 k_2V_1-k_1 V_2=d(O/\kappa).
$$
The second identity agrees with the [earlier class-pair consequence](../../overlap_np_signed_bridge_20261228/np-qO-relative-class-pair-lift-dec28.md). The first also shows why keeping the two current components and the scalar matters. On this subcomplex one can contract every remaining homogeneous monomial explicitly. In standard Koszul coordinates $e_i=V_i/\eta$, $e_1\wedge e_2=-O/(\kappa\eta)$, the differential is $\sum k_i\iota_i$. Its anticommutator with $\sum e_i\wedge\partial_{k_i}$ is polynomial degree plus exterior degree. Divide by that sum off the constant. The wedge here is notation for **module coordinates**, with no multiplication of physical currents asserted.


## 2. One loop in the canonical triangle convention, both directions

Use the [Li–Liu–Chang source](https://github.com/lbotao399-stack/All-loop-holomorphic-kernels/blob/f927e3492c1c8b730026041478fcc8ab62741a4a/main.tex) at blob `03cf6561b8a6c42e03b77ed6a5c686c1da0d7363`, lines 144–152, 166, 1679, 1937–1960, 1987, 2447 and 4058–4075. The sign of the first arrow is independently given in the [earlier LLC benchmark](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2d9a93b82e8fe94a80917591c10a662a6266500f/n1/research/overlap_adjoint_20261205/overlap_np_llc_benchmark_dec26.md), blob `37c14858fe822be588ceb002fb2cffb6d21a86d5`. We give the second contraction including the differentiated input, so its relative normalization does not rely on identifying two papers' loop units.

For both take $I_v=-g f_{abc} b_{a,v}c_v^b c_v^c/2$, rooted insertion at vertex 3 and edge order $\Delta_{12}\Delta_{13}\Delta_{23}$, acting from the right. Each edge operator is $\partial_{b_v}\partial^L_{c_w}+\partial^L_{c_v}\partial_{b_w}$ with contracted color. Suppress coupling and $\sum_a$ in the following Wick table, which includes the vertex halves:
$$
 \begin{array}{c|c|l}
  \text{root}&\text{letter hit by edge 23 at root}&
            g^{-2}\Delta_{12}\Delta_{13}\Delta_{23}(I_1 I_2\,\text{root})\\ \hline
  b^a b^a & b & 2C_A(c_1^a b_2^a-b_1^a c_2^a)\\
  b^a c^a & c & C_A c_1^a c_2^a\\
  b^a c^a & b & C_A c_1^a c_2^a
 \end{array}                                                               \tag{2}
$$
For example if the second spoke hits the root $c^a$ first, the remaining root $b^a$ contracts with $c_1$ and the internal edge removes $b_1,c_2$. The derivative of $c_2$ crosses the surviving $c_1$, and the color contraction is $\sum_{a,x}f_{x a d} f_{a x e}=-C_A\delta_{de}$. If it hits $b^a$ first, the derivative of the root $c^a$ crosses the surviving $c_2$ at that step, and the internal edge removes $c_1,b_2$ with the same final sign. The [direct exterior calculation](check_dictionary.py) checks both Wick assignments separately.

The overall coefficient is $-1/(2!\,8\pi^2)$. The area of the triangle is $1/2$, and its two source momenta become $-\partial_i/2$ on their respective output letters. The first row therefore gives $-C_Ag^2 L(J)/(32\pi^2)$ with $J_i=b^a\partial_i c^a$. For the root $b^a\partial_i c^a$ each derivative on the contracted root $c$ acts by $-2 y_{v3,i}$ on the exponential for its spoke, by the right endpoint sign of the displacement. The **sum** of the two spoke currents is $\lambda_1+\lambda_2$ by conservation. Thus the two identical Wick coefficients contribute the single multiplier $k_i$ at every point of the triangle. The remaining dotted product is $2S$, $S=\partial_1c^a\partial_2 c^a$. This gives
$$
 Q_1 B=-\frac{C_Ag^2}{32\pi^2} L(J),\qquad
 Q_1 J_i=-\frac{C_Ag^2}{64\pi^2} k_i S,\qquad Q_1S=0 .                        \tag{3}
$$
The ratio in (3) agrees with [the independent unit calculation (6)](twist.md). The letter count or fan support eliminates higher $Q_n$ on these bilinears in this prescribed perturbative complex.

On the physical slice of the **free dictionary**, $4b=f_{++}$ and $\partial_i c=2\bar\lambda_i$ in LLC units. The BV completion before restriction includes the old gluino equation source, as explained in [the first jet](../../overlap_np_signed_bridge_20261228/np-E12-actual-gauge-CE-centered-KT-firstjet-pure-BF-Q1-dec28.md). The three bilinears $f^2,f\bar\lambda,\bar\lambda_1\bar\lambda_2$ are $16B,2J,S/4$ with the same color sums. Thus each coefficient in (3) is multiplied by eight. In the benchmark's compatible frame $L_{\rm spin}=\mathrm{diag}(1,-1)$, $D_{\rm spin}=i\sigma_1$ on dotted indices, the lower-minus charge changes sign. The dotted curl and alternating scalar are preserved, and the gradient transforms covariantly. With the **phase and norm stripped** native charge $d/(\sqrt{a_Q}e^{i\theta})$, the remaining charge conversion from LLC is $-\rho_X/\rho_F$ in the notation there. Both ratios of successive raw-component fields are $\rho_F/\rho_X$. Consequently the two predictions in raw native component units are
$$
                      +\frac{C_A g^2}{4\pi^2},\qquad
                      +\frac{C_A g^2}{8\pi^2}.                              \tag{4}
$$
This is the conversion to $f_{\rm raw}X_{\rm raw}$, whose component-sum amplitude in the physical $V_i$ is $\sqrt{a_Q}e^{i\theta}/2$. A coefficient for an unstripped physical current has different units.

## 3. Comparison on the same physical scale

Let $o,m$ denote the signed amplitudes of the physical $O,M$ on the raw component sums $f_{\rm raw}^2,X_1 X_2$ at an interior weak level. Set $p=\sqrt{a_Q}e^{i\theta}$ and define
$$
 \widehat O=O/o,\quad \widehat V_i=2V_i/p,\quad
 \widehat M=M/m,\qquad \widehat d=d/p .
$$
This is a definition of units at each reference level, with no extra continuum limit inside the identity. Write $A,D$ for the two coefficients of (1) in these units. Then exactly
$$
 A=\frac{\kappa}{2o},\qquad D=-\frac43 r_A m e^{-2i\theta},\qquad
 \frac{A}{2D}=-\frac{3\kappa e^{2i\theta}}{16r_Ao m}.                         \tag{5}
$$
On the **old** fixed-ratio readings the relative theorem (A) cited above already gives $A/(2D)\to1$. The combination is independent of the separate raw spin amplitudes for the same leading field/charge dictionary. In particular the agreement tests two different physical Ward equations. A common rescaling of the loop unit alone cannot fix a wrong ratio.

On the **common** calibrated readings use the signed bridge sections 3–5, including its mirror component test. It supplies
$\kappa/o_2=(g^2/\pi^2)[1+o(1)]$ and
$-r_A m_2 e^{-2i\theta_2}=3g^2/(16\pi^2)[1+o(1)]$.
Substitute the same subscript 2 throughout (5). In its $g^2=4/\beta$ coordinate this gives
$$
             A=\frac{g^2}{2\pi^2}[1+o(1)],\qquad
             D=\frac{g^2}{4\pi^2}[1+o(1)] .                                 \tag{6}
$$
These are precisely (4) for $C_A=2$. For instance, with the old unscaled charge and current $d V_i/\partial_i\widehat M$ has coefficient $-2a_Qr_A m/3$, with the sign fixed by (22). Changing that sign would reverse the ratio. We used fixed-profile physical identities after the cutoff and volume limits. No bare comparison of two independent moving cutoff fields was made.

**Exact elementary chain comparison.** Consider the three-term polynomial complex in raw units with arrows $A_0,D_0$ given by the two leading numbers in (6), at a positive coupling. Send its three levels to the hatted fields, multiplying them respectively by
$$
                         1,\qquad A/A_0,\qquad AD/(A_0D_0).
$$
By (1) and (5) this is an exact $R$-linear isomorphism onto the indicated physical subcomplex, and all three factors tend to one. This statement specializes the loop-counting factor to one in a finite polynomial expression. It does not invert a formal perturbation parameter in an $\hbar$-adic ring. If all levels were required to come from just two multiplicative letter factors, the middle factor squared would have to equal the product of the outer two. That is equivalent to $A/(2D)=1$ **exactly**. More precisely, the relative error in that relation is the rightmost expression in (5) minus one. Neither that equality at a fixed scale nor a quantum transformation preserving general products is proved. The isomorphism permits independent composite normalizations. The actual finite action, auxiliary contacts, operator mixing, all other spin channels and separately marked defects remain subject to the [source tests](sources.md). Even on these generators (6) supplies a leading comparison, not an all-orders physical expansion.
