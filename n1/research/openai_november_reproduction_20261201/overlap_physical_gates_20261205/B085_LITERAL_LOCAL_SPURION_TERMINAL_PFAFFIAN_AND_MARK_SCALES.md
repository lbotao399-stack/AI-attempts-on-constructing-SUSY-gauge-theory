# B08.5: the literal local physical mass spurion in the original terminal Pfaffian

December 6, 2026. Use the actual massless half-normalized AP adjoint overlap \(D\), original charge matrix \(C\), fixed terminal width \(b\asymp N\), original coisometry \(Q=Q_b\), \(P=Q^\dagger Q\), \(c_b=(1-b^{-1})/2\), \(\alpha=1/(bc_b)\), \(A=D+\alpha P\). Gauge fields, blocked gauge fibers and the Wilson/collar factor are always the original ones. This gives the literal **doubled physical local mass insertion** of main's [local physical mass source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fd88b0ee9bd0fd9a021c793f6ba4911b25dcc907/n1/research/overlap_adjoint_20261205/local_mass_spurion_full_sources.md) in the [actual Gaussian terminal kernel](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fd88b0ee9bd0fd9a021c793f6ba4911b25dcc907/n1/research/overlap_adjoint_20261205/fixed_resolution_saturation.md), including its transformation back to the fixed-contact mass convention. It gives true raw paired pressures and clarifies their physical scales, not a cutoff-uniform renormalized-mass identification.

## Literal Gaussian representative, auxiliary removal, and full contacts

The original Berezin exponent is positive. The auxiliary \(\chi\) has quadratic matrix \(-C\), divided by \(\operatorname{Pf}(-C)\), and the physical onsite multiplicative source \(m=m(x)\) acts as \(\tfrac12(\lambda+\chi)^TCm(\lambda+\chi)\). The stipulated original terminal Gaussian acts on \(\lambda\), not on \(\lambda+\chi\): its shifted part is
\[
 \tfrac{1}{2c_b}(\Psi-b^{-1/2}Q\lambda)^T C_b(\Psi-b^{-1/2}Q\lambda).
\]
This gives the genuine pivot \(A\) in the fine quadratic matrix at \(\Psi=0\). There can also be an actual odd external row \(\eta\) testing \(\lambda+\chi\). For real \(\|m\|_\infty<1\) take \(R=(I-m)^{1/2}\) in its branch at zero. First remove the auxiliary \(\chi\) while the terminal contact is still expressed in original \(\lambda\). The fine quadratic matrix becomes \(C[A+m(1-m)^{-1}]\), the physical odd source becomes \(\eta^T(1-m)^{-1}\lambda\), and the scalar \(\Psi\) and \(\eta\) contacts both remain. Change \(\lambda_{\rm old}=R\lambda\); the Berezin Jacobian cancels the auxiliary Pfaffian ratio exactly. The full unnormalized terminal density with these sources is then
\[
 \begin{split}
 c_b^{r/2}\exp\!\bigg[
 \frac{1}{2c_b}\Psi^TC_b\Psi
 -\frac12\eta^TC^{-1}R^{-2}\eta
 \bigg]
 \int d\lambda\,
 \exp\!\bigg[
 \frac12\lambda^TC\widetilde A_m\lambda
 +\eta^T R^{-1}\lambda
 -\frac{1}{\sqrt b\,c_b}\Psi^TC_bQR\lambda
 \bigg],\qquad
 \widetilde A_m=m+RAR .
 \end{split}
\]
Here \(r\) is the original full terminal complex Grassmann dimension; \(C_b\) acts on that space. Terminal spin/color orientation and all AP signs are inherited from the literal \(Q\) and \(C_b\). In particular the top-word scalar is \(c_b^{r/2}\operatorname{Pf}(C\widetilde A_m)\). The entire pivot contact \(\alpha P\) is conjugated. At constant \(m\), \(\widetilde A_m=D_m+(1-m)\alpha P\), whereas the original **fixed-contact convention** at that bare mass is \(D_m+\alpha P\). To get that convention from the doubled insertion, use the exact original-source compensation: before congruence replace \(Q\lambda\) in the terminal shift by \(Q R^{-1}\lambda\). After the change of variables that shift is exactly the original \(Q\lambda\), the retained contact is again \(\alpha P\), and the resulting pivot is \(D_m+\alpha P\). The genuine external physical odd row and its explicit auxiliary contact remain as shown. These are two exactly related source frames, not interchangeable derivatives without their contact compensation. None of these steps divides by the original Pfaffian, so all raw null configurations remain represented.

## Two literal matrix marks and all first/mixed row jets

For \(m=s f+t g\) with real scalar multiplication profiles, the exact first mass jet and true mixed matrix contact in the fixed-\(\lambda\)-blocking physical insertion are
\[
 B_f=f-\tfrac12(fA+Af),\qquad
 K_{fg}=-\tfrac14[f,[g,A]].
\]
Their true skew matrices are \(CB_f\) and \(CK_{fg}\). The mixed expression uses \(R_s=-f/2\), \(R_t=-g/2\), \(R_{st}=-fg/4\). In the fixed-contact compensated frame these two formulas replace \(A\) by \(D\) and keep the separate \(\alpha P\) fixed. The physical coarse odd row \(QR\) acquires \( -Qf/2\) at first order and \(-Qfg/4\) at mixed order in the doubled physical frame, or is fixed in the compensated frame. The external physical \(\eta^TR^{-1}\) row jets are \(+f/2\) and \(+3fg/4\), and the auxiliary scalar contact has jets \(f\), \(2fg\) inside \(R^{-2}\). The unchanged scalar terminal factor is not silently differentiated. Thus mixed coincidence, row-rescaling, and block-contact terms are explicit; multiplying the two already normalized logarithmic field derivatives is not the raw coefficient.

At complete terminal degree, expand the external Gaussian contacts and pair the remaining \(2q\) fine source rows into \(q\) marked decomposable bivectors in the fine Grassmann integral. Choosing fixed ordered pairs reproduces exactly the ordered product of all \(2q\) rows; charge rotations or changes of the Berezin order are not made. Each row derivative is treated with its actual matrices above. The first jets use bounds for \(B_f,B_g\); a term that uses \(K_{fg}\), one mixed source row, or one differentiated external contact consumes the corresponding single derivative coefficient, not two independent inverse pairs.

For \(k\) distinct raw skew marks \(M_1,\ldots,M_k\) on one actual fine Pfaffian, the exterior-cofactor bound is
\[
 \left|[z_1\cdots z_k]\operatorname{Pf}(\mathcal A+\textstyle\sum_i z_i M_i)\right|
 \le \frac{b^k D_k(A)}{2^k}\prod_i\|M_i\|_1,\qquad
 \mathcal A=CA,\quad D_k(A)=b^{-k}\!\!\prod_{\rm all\ but\ k\ smallest\ pairs}\!\!\sigma_j(A).
\]
Indeed unitary skew Takagi for each mark expands it into unit decomposable bivectors with coefficient sum \(\|M_i\|_1/2\); its signs do not change those sums. For one choice of \(k\) bivectors, their \(2k\)-fold wedge has volume at most one. Choose a unitary congruence basis containing their span as the first slots. After those slots are saturated, the remaining raw Pf is the complementary compression of \(\mathcal A\), bounded by the product of its largest unremoved paired singular values. Singular compression is contractive in every ordered singular value, so this is at most \(b^kD_k(A)\), also at null fields. This proof accounts for repeated fine coordinates by Grassmann exclusion and has no ambient volume combinatorial factor. A fixed pair of explicit external rows has skew trace norm \(\le2\|u\|\|v\|\), so the same proof applies without a new inverse moment in a scalar-contact term. In particular, \(q\) terminal row-pair factors and two genuinely distinct mass marks use the true \(D_{q+2}\); a mixed matrix contact uses \(D_{q+1}\). The same-field square of a normalized derivative is not covered by this argument. If the actual gauge part is also marked, its derivatives must be retained separately, as here it was fixed.

## Exact terminal and physical mass scales, including a useful separated-contact bound

Scalar multiplication by \(f\) has trace norm \(12\sum_x |f(x)|\) in the original complete fine spin-color space. Hence \(\|B_f\|_1\le(1+\|A\|)\|f\|_1\). An unmarked unit terminal row carries the exact \(O(b^{-1/2})\) fine norm. Since the true disjoint cell row weight is \(b^{-2}\), the diagonal block of \(P\) at every fine site is \(b^{-4}I_{12}\), irrespective of the actual path transports. In particular
\[
 \|Q f\|_{\rm HS}^2=12\,b^{-4}\|f\|_{\ell^2}^2,\qquad
 \|f P g\|_1\le12\,b^{-4}\|f\|_{\ell^2}\|g\|_{\ell^2}.
\]
The actual \(QR\) first row jet including its original terminal coefficient is therefore \(O_M(b^{-5/2}\|f\|_{\ell^2})\) in Hilbert--Schmidt, and the same formula with \(fg\) prices its mixed row; \(\sqrt r\) converts this to trace norm if wanted. Each pair of unmarked terminal odd rows supplies \(b^{-1}\), cancelling the exact corresponding \(b\) in paired deflation. This is the literal cutoff-uniform row-unit conversion, not a pointwise inverse moment assumption.

For profiles supported in disjoint physical regions separated by \(\gtrsim b\) fine links, \(fg=0\) and the genuine overlap locality gives \(\|f D g\|_1\le C e^{-c b}\|f\|_1\|g\|_\infty\) (or the reverse profile bound). The terminal contact part instead has the exact following polynomial price:
\[
 \|K_{fg}\|_1
 \le C e^{-c b}(\|f\|_1\|g\|_\infty+\|g\|_1\|f\|_\infty)
      + C\alpha b^{-4}\|f\|_{\ell^2}\|g\|_{\ell^2}.
\]
The auxiliary mixed eta and \(QR\) contacts vanish for this disjoint support; independent first row/contact products still occur and are kept. A physical smooth mass amplitude is \(f=O(b^{-1})\) on \(O(b^4)\) sites (fine-to-physical lattice spacing is a fixed multiple of \(b^{-1}\)); then \(\|f\|_{\ell^2}=O(b)\) and the last upper is \(O(b^{-3})\). Its raw one-mark mixed-contact cost after the actual extra paired factor \(b\) is \(O(b^{-2})\) in the normalized pressure comparison, conditional on the true relative deflated normalizer. In the compensated frame the \(\alpha P\) term is absent and the separated fine contact has the exponential price. This quantitative absence of a large **mixed contact** is not a bound on the two separate broad marks: \(\|B_f\|_1=O(b^3)\) with precisely these physical units, and the general two-mark trace bound then costs \(O(b^8)\) even after terminal row cancellation. That is a real open problem of rooting/signed cancellation or identifying the appropriate complete renormalized local mark, not resolved by merely invoking two distinct inverse pairs.

For comparison at \(O(1)\) fine sites with local physical amplitude \(O(b^{-1})\), \(\|B_f\|_1=O(b^{-1})\); the two-mark estimate truly costs \(O(1)\) at any fixed terminal degree conditional on the requisite original deflated partition ratio. This is a statement about a finite number of local probes, not a physical-volume smearing bound or a soft-mass acceptance proof. Logarithms after the genuine conditional integration must still subtract a product of **integrated** first pressures; no equal-field logarithm substitution is authorized.

No original physical source was substituted and no higher-fermion terms dropped from this finite polynomial mapping. It does not supply the missing true scale of broad connected responses or identify the actual full critical renormalized soft mass. No B08.5 closure or score change.


## Broad first scalar body mark: the apparent fine volume cancels exactly

The trace-norm obstacle for two separate broad marks above is only a crude bound. For the **actual top scalar** single mark there is a cutoff-independent rank reduction, even for a broad physical profile. On the original regular field put \(S=A^{-1}\). Charge Pfaffian differentiation and literal \(B_f\) give
\[
 \frac{\partial_s p(C\widetilde A_{sf})|_0}{p_A}
 =\tfrac12\operatorname{Tr}(S B_f)
 =\tfrac12\operatorname{Tr}[f(S-I)]
 =\tfrac12\operatorname{Tr}[f(\operatorname{Re}S-I)] .
\]
The cyclic trace is over the full fine operator; the last equality uses \(S^\dagger=\Gamma S\Gamma\) and real \(f\) commuting with \(\Gamma\). This does not assert sitewise cyclicity before the full trace. There is an exact finite-rank cancellation of the apparent bulk:
\[
 \operatorname{Re}S-I
 =\alpha(1+\alpha)S^\dagger P S-\alpha(S^\dagger P+P S),
\]
since \(\operatorname{Re}S=S^\dagger(D^\dagger D+\alpha P)S\) and \(DS=I-\alpha PS\). Both surviving ranges are contained in the sum of the original \(P\)-range and the range of \(S^\dagger P\), hence the correction has rank at most \(2r\). With the original energy inequality \(\alpha S^\dagger P S\preceq\operatorname{Re}S\), the trace norm is bounded by \(C_r\|S\|\): the first positive factor has trace at most \(r\|S\|/\alpha\), while \(\|PS\|_1\le r\|S\|\). One obtains the actual raw one-pair bound
\[
 \left|\partial_s p(C\widetilde A_{sf})\big|_0\right|
 \le C_r\, b\|f\|_\infty\, D_1(A)
\]
on original regular fields. In the fixed-contact frame \(D_m+\alpha P\) there is in addition \((\alpha/4)\operatorname{Tr} S\{f,P\}\), paid by the same finite-rank norm. The bound holds in that convention too. In particular the bare trace does not lose \(b^3\) at this scalar degree.

For an original singular pivot the exact kernel is an orthogonal reducing space: \(\ker A=\ker A^\dagger=\ker D\cap\ker Q\), as follows from the original positive Hermitian part. If it contains at least two Kramers pairs, the actual raw first mark vanishes by Grassmann exclusion. For exactly one pair, add \(\epsilon I\) at that fixed history; the actual raw coefficient converges to \(\tfrac12 p_{\rm red}\operatorname{Tr}(\Pi_0 f)\). Indeed the limiting inverse there is \(\epsilon^{-1}\Pi_0\), the original p-body is \(\epsilon p_{\rm red}+O(\epsilon^2)\) with its positive orientation, and \(\Pi_0 A=\Pi_0 D=0\) with annihilation also on the other side. No error multiplied by the box dimension remains in the leading exact raw coefficient. This yields precisely the same bound since \(p_{\rm red}=b D_1(A)\), on the original null fields as well.

After integrating absolute coefficients on the true conditional fiber, the scalar contact \(c_b^{r/2}\) cancels the same normalizer. Thus the actual first scalar pressure loses only \(C_r b\|f\|_\infty\) times the **actual** one-pair deflated relative partition, even at a broad physical \(f=O(b^{-1})\). This establishes the literal scalar first mark's physical matrix scale, conditional only on that original normalized deflation supplier; it does not claim a corresponding two-mark bound or every complete connected higher source at the same scale.

The exact full-source verifier replays 22,176 identities, including all even selected external terminal and physical-source coefficients of a doubled Grassmann fixture. The scalar first-mark rank cancellation is analytic.


## Broad raw second scalar: delete one skew pair before estimating the actual bulk

For clarity this subsection uses the literal fixed-\(\lambda\)-blocking physical frame above. By the exact Pfaffian congruence on regular fields its scalar pressure is
\(p(C\widetilde A_m)=\det(R)\,p(C[A+m(I-m)^{-1}])\).
Consequently all scalar mixed local contact terms collapse to
\[
 \partial_{st}\log p(C\widetilde A_m)|_0
 =-\tfrac12\operatorname{Tr}[(S-I)f(S-I)g].
\]
Indeed differentiating the congruence gives \(\frac12[-\operatorname{Tr}fg+2\operatorname{Tr}Sfg-\operatorname{Tr}(S f S g)]\), equal to the displayed expression for commuting profiles. The raw coefficient is \(p_A\) times this plus the product of the two **same-field** scalar first logarithmic derivatives; that product cannot separately be estimated by \(D_2\).

Decompose \(S=S_1+S_R\) by keeping the lowest skew Takagi inverse pair of \(CA\) in \(S_1\) (multiply the inverse skew block back by the unitary \(C\)). Then \(S_1 C^{-1}\) is rank two and skew, \(\|S_1\|_1=2/s_1(A)\), \(\|S_R\|=1/s_2(A)\), using the actual increasing paired singulars. Put \(L_R=S_R-I\). The pure \(S_1^2\) terms in the **raw** coefficient cancel exactly:
\[
 \tfrac14\operatorname{Tr}(S_1 f)\operatorname{Tr}(S_1 g)
 -\tfrac12\operatorname{Tr}(S_1 f S_1 g)=0 .
\]
Indeed on the two skew inverse slots the original \(Cf,Cg\) are skew scalar blocks, and the square would have to use the same pair twice. This does not delete the original underlying soft source site or require any true overlap angle to vanish.

There is a useful bound on the remaining first scalar traces without using a fine trace-norm sum. The Hermitian part \(\operatorname{Re} S_R-I\) has rank at most \(2r+4\) (even \(3r+4\) suffices) by the previous \(\operatorname{Re}S-I\) identity, and norm at most \(\|S_R\|+1\). For real \(f\) the imaginary trace is controlled by \(S_R-\Gamma S_R^\dagger\Gamma\): this has rank at most four because the full \(S\) is \(\Gamma\)-Hermitian and the defect is sourced only by the removed rank-two pair. Its own norm is at most \(2\|S_R\|\), not a bound involving \(\|S_1\|\). Hence
\[
 |\operatorname{Tr} f L_R|\le C_r\|f\|_\infty(1+\|S_R\|).
\]
All mixed cross terms involving \(S_1\) and \(L_R\), and all the products of remaining first traces, are bounded by \(C_r p_A\|f\|_\infty\|g\|_\infty/(s_1s_2)\) since \(\|A\|\) is bounded. The only bulk term left is
\[
 -\tfrac12 p_A\operatorname{Tr}(L_R f L_R g).
\]
It can be estimated in absolute value by \(\tfrac12 p_A\||g|^{1/2}L_R|f|^{1/2}\|_{\rm HS}\,\||f|^{1/2}L_R|g|^{1/2}\|_{\rm HS}\), also for signed real profiles. For disjoint supports the identity in \(L_R=S_R-I\) drops from these two separated blocks. Thus all other terms have the **dimension-free actual physical** price \(C_r b^2\|f\|_\infty\|g\|_\infty D_2(A)\), which is \(O(D_2(A))\) for the broad physical mass amplitudes, and there is only one identified one-pair-removed offdiagonal propagator pressure left.

This remains a valid raw statement on exact null fields: the coefficient is identically zero with three or more original null Kramers pairs. Otherwise use \(A+\epsilon\Pi_0\) on the original reducing kernel, preserving \(\Gamma\) and charge. The real-part finite-rank identity on the orthogonal complement is unchanged; on the kernel it adds only \((\epsilon^{-1}-1)\Pi_0\), at most four extra complex directions with the permitted norm. Take \(\epsilon\downarrow0\) in the raw polynomial, with a limit or upper limit for the separated term; with one original null pair it vanishes, and with two it can contain the exact remaining null residue. This extension does not assume dividing by \(p_A=0\). At positive-body regular fields the separated term is still genuinely under the original \(p_A\) law, not a volume-free claim about that law. The integrated logarithm subsequently subtracts the two **integrated** first marks. Bounding the remaining propagator pressure and matching the complete local renormalized mass remain unresolved.
