# Signed Ward identification in the original Wronskian chart

This isolates a relative actual-measure task from the three-knob construction. It transports the complete original signed Ward determinant and its mass derivative, relates the two estimators, and identifies the quantitative tests still needed at the now available fitted *conditional retained* mass root. It does not claim that these tests are paid.

## 1. The physical estimator and the auxiliary Wronskian estimator are not interchangeable

Pinned current convention: original_condition.md lines 52–65 and 79–87 in the accepted numerator source registry at f8a66b7bac4860f046683220c4a23f2fb3bf5db2, sibling current_and_ward.md, and full_ward_numerator_calibration.md equations (2),(5) and the two readout identities after (5). Use those original two projections, all clover leaves, \(\beta_N=4\log N\), \(t=N/3\), \(3\mid N\ge36\), every physical signed factor and independent integration. Write \(c,\tau,s\in\mathbb R^2\) for the original **normalized** amplitude columns, or put hats on each for the common unnormalized columns. All displayed quotients are invariant when all columns have hats instead. Let
\[
 u=s+2\tau=(\partial_0^c c_2,\partial_0^c c_1),\quad
 P=\det(\tau,s)=\det(\tau,u),\quad
 \delta=\det(c,\tau),\quad
 W=\det(c,u)>0 .
\]
The \(2\tau\) identity is the exact \(S_0=\gamma_0\chi-2T_0\) Clifford relation in the pinned original spinor convention. \(W>0\) on the real cap is the accepted B08.2 full-current Wronskian, not positivity inferred from a fixed gauge field. Thus \(W=\widehat W/Z_N^2\) for the original independent-history determinant. The two estimators are
\[
 \boxed{\mathfrak m=\frac{P}{\delta},\qquad F_{\rm aux}=\frac{2P}{W}.}
\]
The former is the **two-parameter** Ward solution \(s+A\tau+\mathfrak m c=0\) when \(\delta\ne0\); the latter exists on the whole real cap. With the actual Ward mixing \(A=(s_1c_2-s_2c_1)/\delta\), one has \(W=(2-A)\delta\), hence \(F_{\rm aux}=2\mathfrak m/(2-A)\). Exact zeros agree only at admissible \(\delta\ne0\), and small auxiliary physical \(NF_{\rm aux}\) does not give small \(N\mathfrak m\) without control of \(\delta/W\) (or the mixing). Algebraic negative control: \(c=(1,0)\), \(\tau=(0,N^{-2})\), \(u=(-1,1)\) has \(W=1\), \(\delta=P=N^{-2}\), \(NF_{\rm aux}\to0\) but \(\mathfrak m=1\). This is a logical scale control, not a physical Wilson counterexample.

Let \(\mu\) be the independently computed retained mass candidate *converted to the original fine mass units on the same history*; \(\widetilde M_q/L\) is the natural free one-step conversion, not a proved interacting source identification. Fix a nonzero proposed reference coefficient \(b\) for current mixing (e.g. \(b=2-A_{\rm ref}\), not \(W/\delta\) chosen after evaluation). Define the full local target residual column \(r=u+\mu c-b\tau\). The **actual** exact Wronskian-relative reductions are
\[
 e_c=\frac{\det(c,r)}{W},\qquad e_\tau=\frac{\det(\tau,r)}{W},
 \quad
 \boxed{\delta=\frac{W}{b}(1-e_c),\qquad
  \mathfrak m=\mu+\frac{b\,e_\tau}{1-e_c},\qquad
  F_{\rm aux}=\frac{2\mu(1-e_c)}{b}+2e_\tau.}
\]
In particular \(e_c\) is independent of \(\mu\). A sufficient same-family bound \(|e_c|\le\kappa<1\) and \(N|b e_\tau|\to0\) gives both original admissibility and \(N(\mathfrak m-\mu)\to0\), without an independent absolute determinant floor or an assumption on the actual \(A\). The benchmark reference \(b\) still has to be justified and these bounds shown. For differentiable \(b\), the exact mass-response error is
\[
 \partial_m\mathfrak m-\partial_m\mu=
 \frac{b'e_\tau+b\,e_\tau'}{1-e_c}
 +\frac{b\,e_\tau e_c'}{(1-e_c)^2}.
\]
Thus a fitted retained-coordinate slope transfers only after bounding the **relative** signed derivative errors, not from its positivity alone. This complements the separate single mixed Schur derivative in the Mass lane.

## 2. True two-history transport and the mass-dependent wave Euler term

At each original block define the transferred **unnormalized insertion density** \(\mathcal P[O]\) by integrating the original fine gauge field and Majorana variables against the exact actual gauge/body kernels with the full original insertion \(O\). The normalized kernels have integral one: the gauge statement is the original conditional tag kernel, the fermion statement is #157 dcca26f87e9dd50114da3be53f0aa06591ec14cc, 01/composed_kernel_and_gap.md eqs. (13),(14). Therefore the total coarse Berezin and gauge evaluation of \(\mathcal P[O]\) is exactly the original signed \(I[O]\), including when the integrand's Pfaffian vanishes on individual fields. No pointwise division by \(\mathcal P[1]\), \(\operatorname{Pf}(D_W)\) or an absolute measure is used. Original source rows may include all gauge-dependent clover components; original time derivatives and ordinary products are transported by their prescribed insertions, not by multiplying conditional expected currents.

For any two columns \(O_1,O_2\) of ordered insertions and the physical projections \(\ell_1,\ell_2\), their actual raw determinant equals the tensor-product coarse integral
\[
 \det(\widehat O_1,\widehat O_2)
 =\iint_{\mathrm{coarse}\times\mathrm{coarse}}
   [\mathcal P[\ell_1 O_1]\otimes\mathcal P[\ell_2 O_2]
    -\mathcal P[\ell_2 O_1]\otimes\mathcal P[\ell_1 O_2]].
\]
The two histories are independent, even if the same symbol \(U\) appeared in the source; the denominators for normalized products are the exact \(Z_N^2\). This transports \(P,\widehat\delta,\widehat W\) and both relative defects through the same actual block without replacing them by determinants on one gauge field. Consecutive actual blocks preserve the statement algebraically whenever every evolved source density is retained.

For a gauge-only block and a fermion kernel fixed independently of \(m\), differentiation commutes with this unnormalized push at each finite regulator. If a post-push wave coordinate \(z=z(m)\) is used, with \(\chi=e^{-z/2}\xi\), \(D=12V_c\) retained generators, and all physical source rows pulled back, the differentiated transformed density has the exact extra term
\[
 \partial_m\left[e^{Dz/2}p(m,e^{-z/2}\xi)\right]
 = e^{Dz/2}p_m(m,e^{-z/2}\xi)
 +\frac{z'}{2}(D-\mathcal E_\xi)
     \left[e^{Dz/2}p(m,e^{-z/2}\xi)\right],
 \qquad \mathcal E_\xi=\sum_a\xi_a\partial_{\xi_a}.
\]
The Euler term vanishes upon the full Berezin evaluation, since the latter selects degree \(D\) exactly. This also holds after all original labelled source differentiations and in each independent history. Thus a wave-coordinate derivative cannot silently fake a physical mass-tuning derivative. If the **transfer kernel itself** varies with mass, its derivative is a separate compensated transfer insertion.

At the bare Gaussian microstep, (13) also explicitly separates the fine mass insertion's transported jets at fixed gauge field: with \(G=M^{-1}\), \(\partial_m G=-G^2\), \(\partial_m\log W=\tfrac12\operatorname{Tr}G\), and \(\partial_m D'=L^{-1}c_L^{-1}Q_LG^2Q_L^Tc_L^{-1}\). The mixed or original-source contact term differentiates by the same \(G\mapsto-G^2\) with its original sign. For induced interactions one must also differentiate the entire shifted normalized Gaussian expectation in (13); the scalar and quadratic terms alone are not a Ward mass identification.

#266 specifically preserves the original grouped mass derivative rows at each fixed base. In the tensor-product formula this can be used **after** differentiating the original finite integral, separately in each history; there is no derivative of its positive correction density or the cutoff. For relative defects with external coefficients \(\mu(m),b(m)\), retain their ordinary product derivatives as well. The complex mass chart for the physical Ward ratio must be established on its own normalizer; it does not come from analytically continuing the relative real collar.

## 3. A direct source-contact suppression and its exact signed obstacle

Equation (13) gives an exact separation of an original source pair into a direct contact made of \(G\) plus the product of two shifted retained legs. At \(t=N/3\), the direct contact between the separated original clover-current endpoints (also \(t\pm1\) for the divergence) is pointwise small in the bare first-shell pinned cap. In original-cell distance \(d\) the accretive grouped-power reference at real mass gives
\[
 \|G_{xy}\|\le\frac{\gamma}{100}\frac{\rho^d}{1-\rho},\qquad
 \|(G^2)_{xy}\|\le
 \left(\frac\gamma{100}\right)^2\rho^d
 \left(\frac{d+1}{1-\rho}+\frac{\rho}{(1-\rho)^2}\right).
\]
These follow by retaining only powers at least \(d\) in the exact inverse series; for \(G^2\) its \(r\)-th power coefficient is \(r+1\). The shorter time arc gives \(d\ge\lfloor(t-2)/L\rfloor-1\), with AP seam signs kept. Summing the original spatial projections and clover/coherent row bounds gives an explicit polynomial prefactor at fixed \(L\). This is an actual local **integrand** statement, including the mass derivative of the contact coefficient.

After integrating the retained field for the contact term, (14) restores the exact original \(\operatorname{Pf}(C_fD_W)\) with its sign. The normalized direct contact is therefore bounded by
\[
 (\text{original row polynomial})\,C_L\rho^d\,
 \Xi_N,\qquad
 \Xi_N=\frac{\int e^{-\beta S_f}|\operatorname{Pf}(C_fD_W)/\operatorname{Pf}(C_f)|\,dU}{|Z_N|},
\]
and corresponding mass derivatives have also the true derivative marked partition term. On nonnegative mass where the complete Pfaffian has fixed positive orientation, \(\Xi_N=1\); this does not cover a negatively shifted Wilson critical mass. A physical canonical transfer estimate for this **multitime** gauge-dependent functional could replace the total-variation factor, but the existing #266 single physical local marks and separated-current absolute bounds do not automatically represent a complete conditional inverse word and all its open-channel segments on the same physical Hilbert space. There is no claim that exponential decay before the signed integration, or absolute comparison to \(\Xi_N\), controls the actual W-relative test. Even if the direct contacts are paid, the transported shifted-leg residual and genuine induced multi-fermion fields must be put at the same \(W\) scale.

## 4. Specific candidate and next invoices

The independently audited full #157 cap derivative and initial actual matched one-mark wave source give an actual **conditional retained** mass coordinate \(\widetilde M_q^{\rm int}\) with \(\partial_m\widetilde M_q^{\rm int}\ge0.8L\) and \(|\widetilde M_q^{\rm int}(0)|\le C_Lg(1+|\log g|)^{30}\). Hence for sufficiently large \(\beta\) at fixed stage it has a unique real zero in \([-\gamma/2,\gamma/2]\) by the mean-value theorem. The outward Cauchy cylinders give a locally analytic root in the same incoming coupling at each fixed finite row. This candidate lies in the smaller actual **block** cap, not automatically on the original critical trajectory. Along that candidate \(\mu=0\), so the smallest target is two original-normalized signed estimates: \(e_c\) bounded strictly inside the unit interval, and \(N b\,e_\tau\to0\). If paid, they would certify an admissible physical residual without a separate determinant lower anchor. No such payment is supplied here.
