# Ordinary first weak hierarchical mass/descendant Wilson coefficient: square and one-root bridge

Signed /root/np_coefficient_rg Dec28. This is an ordinary continuum nonlocal OPE coefficient for a fixed chirality and the canonical soft external mass test, not yet a native theorem for the original Common invariant. In particular the all-root square alone is not the full coefficient; its earlier half-value is withdrawn. Primary physical field order and q normalization Charges3748d6370edb846beba2f360eb611057151418b2 (1),(3),(4), Algebra5d6e73239bb2937d3225e85794f27910c7446791 (3),(7),(8),(13),(16), free raw \(F=2F_{\rm can}, X=\sqrt2\,\lambda\). The ordinary calculation uses positive fermion exponent \(+\lambda^TC(\not\partial+g\gamma_\mu\operatorname{ad}A_\mu)\lambda/2\), canonical gauge propagator \(\delta_{\mu\nu}/p^2\), \(\Gamma=\gamma_1\gamma_2\gamma_3\gamma_4\), \(\epsilon_{1234}=+1\). The inverse in the classical response is \(G(p)=-i\not p/p^2\), not the Wick covariance; the latter is \(-G C^{-1}\).

## 1. Ordinary soft mass test and completeness

Let \(B=\lambda_1\lambda_2\) at a scalar mass insertion, with both spinors of \(\Gamma\)-chirality \(\sigma\). Set
\[
L_g=\tfrac14\sum_a F^a_{\mu\nu}F^a_{\mu\nu},\qquad L_o=\tfrac14\sum_a F^a_{\mu\nu}(*F)^a_{\mu\nu}.
\]
The soft external pair is a classical constant chiral gluino \(\lambda_0\), with the original color contraction. We compute the coefficient on \(B(\lambda_0)\) in the connected response of \(L(z)B(y)\), for \(z\ne y\), through \(g^2\). Fourier total momentum \(P\) on the gauge source, \(-P\) on the mass source, and both external spin momenta zero. The nonlocal homogeneous coefficient has dimension four. A local arbitrary finite term at \(P\) independent of momentum is a contact; it is not used. The soft limit is regular for \(P\ne0\), as checked below.

With a fixed gauge fluctuation and independent external spinor, the tree response on the original fermion field is
\[
 \lambda_A=\lambda_0-gG\gamma A\lambda_0+g^2G\gamma A G\gamma A\lambda_0+O(g^3),
\]
where \(A\) in this formula includes the adjoint action. This follows by solving the linear fermion equation in the eliminated hard slots, or from the complete shifted Gaussian with external uncontracted spin source. The scalar vacuum spin contraction of \(B\) is identically zero in the chirality-preserving ordinary perturbation ring. Its determinant does not depend on the external two same-handed spinors. The pure gauge action correction multiplying the source response of order zero is disconnected and drops. Thus the two gauge letters from \(L\) contract with the two gauge letters of the three displayed terms of the expansion of \(B(\lambda_A)\): one square (both linear shifts), and two bridge terms (a second-order shift on either slot). These are exactly the possibilities with two ordinary gauge-spin vertices. They include the genuine one-root triangle followed by its emitted spin bridge; it cannot be discarded merely by subtracting local equation vertices.

A source cubic term with one ordinary gauge-spin vertex has a local repeated-color contraction at the source and vanishes by \(f^{aab}=0\). A gauge cubic vertex and one gauge-spin vertex likewise leave two gauge lines from the quadratic color-singlet source joined to the antisymmetric gauge cubic, or a local tadpole, and vanish. A gauge-only source quartic with no gauge-spin vertices cannot connect to the spin insertion. There is no continuum fermionic seagull in this canonical classical action. A gauge one-vertex connection with two same-handed external spinors also vanishes by chirality. These cover ordinary weak2 connected external-degree-two possibilities. In a lattice model further local kinetic/seagull/FE terms must instead be retained in the matching forest; this argument is for the ordinary separated coefficient.

The Hessians of the displayed quadratic sources between gauge momenta \(k,l\), with label indices \(\mu,\nu\), are the exact tensors
\[
 T_g(k,l)=-k\cdot l\,\delta_{\mu\nu}+k_\nu l_\mu,\qquad
 T_o(k,l)=+\epsilon_{\mu\nu\rho\sigma}k_\rho l_\sigma .
\]
The plus sign for \(T_o\) follows by expanding \(F=i(k_\alpha A_\beta-k_\beta A_\alpha)\): the two i's give minus, and permuting \(\epsilon_{\rho\mu\sigma\nu}\) into \(\epsilon_{\mu\nu\rho\sigma}\) gives another minus. The Hessian factor two includes both gauge contractions. Both tensors annihilate the corresponding longitudinal gauge vectors, so the calculation is identical in Feynman and Landau gauge.

## 2. Square contribution

For the logarithmic residue \(k\gg P\), take \(l=-k\) in the square. Then \(T_g=k^2P_T(k)\), \(T_o=0\). At \(k=|k|e_4\), the first-order spin shifts have momenta \(k,-k\), hence scalar prefactors \(+i g\), \(-i g\); their product is positive. Each transverse \(\not k\gamma_\mu\) on the chosen Weyl block is trace-free with square \(-k^2\) and determinant \(k^2\). Because the scalar spinor bilinear transforms by this determinant, the spin factor per transverse direction is \(1/k^2\). The two adjoint matrices on the two distinct external slots give \(\sum_{a,d} f^{dab}f^{dac}=C_A\delta^{bc}\), positive. The source Hessian between the gauge propagators gives \(P_T/k^2\). This makes the logarithmic coefficient relative to the mass bilinear
\[
 L_g: +3C_Ag^2\int_{\rm hard}\frac{d^4k}{(2\pi)^4k^4},\qquad
 L_o:0 .
\]
There is no additional symmetry divisor; the two distinct mass slots and the literal source Hessian already give their actual pair weights.

## 3. One-root triangle with emitted spin bridge

Let \(l=P-k\). Contracting the second-order spin shift with the two gauge letters of \(L\) gives, on one massive-bilinear slot,
\[
 -C_Ag^2\,G(P)\int\frac{d^4k}{(2\pi)^4}
  \frac{\gamma_\mu G(l)\gamma_\nu T_{\mu\nu}(k,l)}{k^2 l^2}\lambda_0 .
\]
The sign here differs from the square color sign: both adjoint generators act consecutively on one slot, so \(\sum_a(\operatorname{ad}T_a)^2=-C_A I\). For the parity-even source expand the numerator with \(G(l)=i(\not k-\not P)/l^2\). Ignoring the common \(i\), the degree-three part is \(N_0=-3k^2\not k\) and the part linear in \(P\) is
\[
 N_1=3k^2\not P+\not k\not P\not k+2(k\cdot P)\not k
    =2k^2\not P+4(k\cdot P)\not k .
\]
The expansion of \(l^{-4}\) adds \(-12(k\cdot P)\not k\), so the angular average of the full linear part is \(2k^2\not P-8 k^2\not P/4=0\). Thus the parity-even triangle has no logarithm, not just a vanishing zero-source-momentum matrix.

For the parity-odd source \(T_o=\epsilon_{\mu\nu\rho\sigma}k_\rho P_\sigma\), and the angular log residue *before* the emitted spin bridge is
\[
 \frac{i}{4}\sum_{\mu\nu\rho}\gamma_\mu\gamma_\rho\gamma_\nu
 \epsilon_{\mu\nu\rho\sigma}P_\sigma=-\frac{3i}{2}\Gamma\not P .
\]
For example \(\sigma=4\), the sum is \(-6\gamma_1\gamma_2\gamma_3\), fixing the orientation. Multiplying the bridge \(G(P)=-i\not P/P^2\) gives \(+3\Gamma/2\). The color factor therefore gives \(-3 C_A g^2 \Gamma/2\) per slot, or \(-3\sigma C_Ag^2\) times the mass bilinear from the two actual slots. These are the nonlocal logarithmic residues, not local Taylor counterterms. A local linear Taylor counterterm at the one-root spin vertex, after the bridge, is polynomial in this scalar soft form factor and can affect the contact only.

The chirality-\(\sigma\) gamma block selects Hodge duality \(-\sigma\) since \(\gamma_{12}\Gamma=-\gamma_{34}\). Its scalar density is \(L_\sigma=(L_g-\sigma L_o)/2\). The complete ordinary logarithmic residue on the same mass chirality is therefore
\[
 \tfrac12[3-\sigma(-3\sigma)]\,C_Ag^2=3 C_Ag^2 .
\]
The other Hodge density instead has zero total residue on this mass chirality. This is a useful explicit check on the relative bridge sign. The earlier square-half-only coefficient is not the physical total ordinary coefficient.

## 4. From the log residue to the ordinary nonlocal position coefficient

At fixed nonzero \(P\), both the square and the triangle integrals are locally integrable at \(k=0,P\): the gauge source has one derivative per gauge leg, and the square has at most one extra spin inverse on each leg, so local denominator power at a soft leg is at most two after its numerator. The triangle has at most one soft spin inverse on a gauge leg, with the same gain. The emitted bridge depends only on \(P\ne0\). Thus after the local UV Taylor subtraction the scalar amplitude is a rotational scalar of homogeneity zero plus its logarithm, with no IR scale; constant terms are local. The log integral is \(\int_{|P|}^{\Lambda} d^4k/((2\pi)^4k^4)=\log(\Lambda/|P|)/(8\pi^2)\). The Fourier logarithmic residue of \(|z-y|^{-4}\) is \(2\pi^2\log(\Lambda/|P|)\) in the same convention. Consequently the ordinary coefficient on the literal scalar mass is
\[
 \boxed{L_\sigma(z)B(y)\ \leadsto\ \frac{3C_Ag^2}{16\pi^4|z-y|^4}B(y)}
\]
through weak2 and away from the diagonal, with the opposite duality coefficient zero at this grade. The statement concerns the coefficient extracted by the soft constant external test (ordinary leading hierarchical Wilson term), not the whole nonexceptional three-point form factor.

For the physical mass \(B_1=X_1X_2\) of plus spinor components in the native convention \(C^{-1}_{12}=+1\) and \(a=1\), Charges (3),(4) give \(q^0_\alpha X_\beta=\frac12(\gamma(F_{\rm raw})C^{-1})_{\alpha\beta}\), with the common phase. The gauge part of \(2q_1^0q_2^0 B_1\) is \(-\frac12\det\gamma(F_{\rm raw})|_+\): the ordered Grassmann differentiation gives the cross product minus the determinant diagonal. For a real two-form \(\det\gamma(F)|_\sigma=\sum_{\mu\nu}F_{\rm selected,\mu\nu}^2\) (e.g. \(F_{12}=f\) gives \(f^2\); the Hodge-selected norm is \(f^2\)). With \(F_{\rm raw}=2F_{\rm can}\), this is \(-8L_\sigma\). At nonunit supercharge normalization multiply by \(a\). Writing the actual physical mass's common free coefficient \(m_q\) in the raw spin convention and common charge phase \(\vartheta_q\), the corresponding *ordinary* response coefficient of \(F=q^2\varphi\) is \(-8a m_qe^{2i\vartheta_q}\) times the boxed gauge coefficient. Thus the separated invariant \(-\frac12\epsilon_{\beta\alpha}\omega(\bar\varphi\varphi F)\) would have ordinary leading hierarchical coefficient
\[
 \frac{3C_A}{4\pi^4}\,\epsilon_{\beta\alpha} a\,m_q e^{2i\vartheta_q}\,g^2|z-y|^{-4}
\]
relative to the same physical mass two-point function. No absolute-value replacement of the ordered charge phase has been made.

## 5. Binding native issue (not discharged here)

The physical \(F\) has a complete scalar FE and kinetic representation, not just the ordinary free gauge part. For separated fields its scalar quotient has the two actual gauge-square directions; any comparison must use the actual transported null kernel, not replace it by a free Weyl equation. The ordinary calculation above removes local contact ambiguity only for the scalar soft test, and includes the actual nonlocal triangle/bridge. It does not establish the high-graded matching of the *complete* original native scalar source, including all original proper recipient lifts, gauge frame/overlap terms, and the same complete induced null comparison, to this ordinary amplitude. A suitable physical hierarchical test has inner length \(a_q\) and outer mass-detector length \(a_q x_q^B\); actually transferring this test requires a finite-age quantitative local coefficient comparison and the correctly bounded residual detector profile. No old stress C_T, original weak2 magnitude, neutral flat effect or grade asserted.


## 6. Ordinary coordinate separation remainder and quantitative moving-profile route

The soft coefficient in §4 is the actual leading ordinary hierarchical coefficient with an outer mass detector. Here is a direct graph estimate, independent of assuming pointwise OPE convergence. Put the two inner points at distance \(r\), the exterior point \(x\) at distance \(R\gg r\) from both, with fixed positive angular/profile margins. The only ordinary interacting spin networks in the complete connected three-source coefficient have two gauge-spin vertices \(u,v\). In the square each spin travels from inner mass \(y\) through one vertex to exterior mass \(x\). In the chain one direct spin joins \(y,x\), while the other goes \(y,u,v,x\), including both orders. The fully direct two spin lines with a closed \(u,v\) loop factorize from the gauge source. The earlier repeated-color gauge/source cubic cases vanish. With \(K_F(w)\lesssim|w|^{-3}\) and \(S(w)\lesssim|w|^{-3}\), each square integral is
\[
 \int |z-u|^{-3}|y-u|^{-3}|x-u|^{-3}\,du .
\]
Its leading bound is \(Cr^{-2}R^{-3}\). With \(H=\sqrt{rR}\), the domain \(|u-y|<H\) permits replacement \(S(u-x)\to S(y-x)\) at relative cost \(CH/R\). Outside, the intermediate shell before \(R/2\) costs \(CH^{-2}R^{-3}\); near \(x\) use the local integrability of \(|u-x|^{-3}\), and beyond \(2R\) all powers are summable, both costing \(CR^{-5}\). Thus the square product has relative error \(O((r/R)^{1/2})\) in units \(r^{-4}R^{-6}\).

For the chain, with the direct \(S(y-x)\) factored, the integrand is bounded away from the one-root UV subtraction by
\[
 |z-u|^{-3}|z-v|^{-3}|y-u|^{-3}|u-v|^{-3}|v-x|^{-3}.
\]
The near \(u,v=z\) singularity has degree one in eight relative dimensions. Subtract the smooth external spin factors through first total order there, with a fixed rescaled support of radius \(c r\). The remaining quadratic Taylor remainder is absolutely integrable. The scaling anomaly of the local triangle Taylor polynomial is a linear spin derivative; its parity-even residue vanishes by §3, and the parity-odd residue is the literal axial divergence \(\Gamma\not P\). On both external free spin lines the scalar local derivative recipient reduces to the free Weyl equation or the divergence of the chiral current. Its separated contraction against the masses is zero. This remains true after replacing the far external spin line by a constant (it still solves the free Weyl equation). Hence the rescaled local subtraction can be used at radius \(r\) without a residual \(\log r\) times an omitted local term. In its near region the error of the constant replacement is bounded after subtraction by the same \(CH/R\) times \(r^{-4}R^{-3}\). This uses also the external first and second derivatives, bounded by \(CR^{-4}\), \(CR^{-5}\) there.

For the far chain remainder with the external spin made constant, integrate
\[
 |z-u|^{-3}|z-v|^{-3}|y-u|^{-3}|u-v|^{-3}
\]
outside the double radius \(H\), using dyadic shells. If \(v\gg u\) its \(v\)-integral beyond \(H\) is at most \(CH^{-2}\), and the remaining inner factor costs \(Cr^{-2}\). If \(u\gg v\), integrate the \(u^{-9}\) shell and then the integrable \(v^{-3}\) bound, obtaining \(CH^{-4}\). When \(|u|\) and \(|v|\) are comparable at scale \(s\), the local difference integral of \(|u-v|^{-3}\) through \(Cs\) costs \(Cs\); one four-volume \(Cs^4\) and the other factors \(Cs^{-9}\) give \(Cs^{-4}\), also summable. Therefore this far estimate costs at most \(Cr^{-2}H^{-2}\). With the genuine far exterior propagator, the only additional issue is \(v\) near \(x\): at \(|v|\sim R\) the \(u\)-integrated four-factor kernel is bounded by \(Cr^{-2}R^{-6}\), by the same inner/comparable split. Its integral against \(|v-x|^{-3}\) on radius \(CR\) costs \(Cr^{-2}R^{-5}\). More distant shells improve this bound. Multiplying the fixed direct line gives the same power-suppressed relative error in the total chain. This proves the ordinary coefficient of §4 for the separated hierarchical profile, not merely a formal zero-spin-momentum vertex.

For the original native model, one useful test geometry is to use units of the outer scale \(a_{q'}\), take the inner spacing \(r=a_{q'}x_{q'}^{-B}\) with a fixed small \(B>0\), smooth inner profiles at scale \(r\), and fixed exterior shapes at \(a_{q'}\). Only finitely many Cartesian derivative orders occur in the low three-label model; evaluating the rescaled profiles costs \(x_{q'}^{C B}\) for a finite \(C\), including the ordinary engineering normalization of the inner profiles. The canonical graph remainder above costs a positive power \(x_{q'}^{-B/2}\) *relative to the first weak2 term*. Thus one need not choose \(B\) large enough to beat \(g^2\): the actual grade0 and grade1 terms vanish in the separated pure gauge-square/mass/mass model. If the existing quantitative same-history full weak2 model supplies the error \(x_{q'}^{o(1)}g^3\) times a fixed profile seminorm, taking \(CB<1/4\) leaves that error \(o(g^2)\) after the profile/engineering costs. The fine-start and hard matching ratios are separately chosen as larger fixed polynomial powers to pay the finite shrinking margins. This avoids requiring a new uniform arbitrary power-separation estimate.

The remaining exact source task is to use the long actual regenerated read of a pure fine gauge-square birth as a basis of the two physical scalar directions, with all five raw scalar FE/profile coordinates and same-history errors restored. Its leading free scalar Gram is invertible; the physical \(\Phi_{q'}(F)\) gauge coordinates are fixed by the original \(q^2\varphi\) normalization (not by a separate moment fit), and any exact separated null difference vanishes at these separated supports. The two pure gauge-square three-point amplitudes have zero grade0 and grade1 and weak2 OPE bounds as above. Thus an \(o(1)\) comparison of the leading physical gauge coordinates suffices *provided* the actual native pure-gauge reference three-point coefficients and their remainders are established in this finite shrinking-profile norm. This is a concrete way to finish the native first coefficient without a large whole-depth FE norm or a new arbitrary contact prescription; it remains a binding supplier, not implicit in the ordinary calculation.


## 7. Distinct collision geometries and signed independent ordinary audit

The nonzero coefficient in §4 applies when the two descendant roots \(\Lambda_\beta(y),\Lambda_\alpha(z)\) approach each other and the opposite mass \(\bar\varphi(x)\) stays far. The separated Ward writes the invariant as \(-\epsilon_{\beta\alpha}\omega(\bar\varphi(x)\varphi(y)F(z))/2\), so the curvature source and the scalar mass in the inner collision have the *same selected duality/chirality*. In the original mass/descendant inner contact geometry \(\bar\varphi(x),\Lambda_\beta(y)\) approach while \(\Lambda_\alpha(z)\) remains far, the other Ward writes it as \(+\epsilon_{\alpha\beta}\omega(\bar\varphi(x)F(y)\varphi(z))/2\); the inner pair now has *opposite* handedness. The complete ordinary leading hierarchical coefficient in this second geometry is exactly zero through grade2 by the square/bridge cancellation in §3. Neither result determines a standalone coincident contact or the full finite-shape invariant.

Independent ordinary sign/algebra ACCEPT, /root/944_ward_math, Dec28: exact \(T_o=+\epsilon_{\mu\nu\rho\sigma}k_\rho l_\sigma\), \(T_g=-k\cdot l\delta+k_\nu l_\mu\). For \(G(l)=i(K-P)/l^2\), \(N_0=-3k^2K\), \(N_1=2k^2P+4(k\cdot P)K\); \(l^{-4}\) gives the extra \(-12(k\cdot P)K\), exact angular cancellation. \(\gamma_\mu\gamma_\rho\gamma_\nu\epsilon_{\mu\nu\rho\sigma}=-6\Gamma\gamma_\sigma\), emitted bridge \((-iP/P^2)(-3i\Gamma P/2)=+3\Gamma/2\), same-slot color square \(-C_A\), both slots \(-3\sigma C_A\). Square opposite i factors positive; Weyl determinant \(k^2\), distinct-slot color \(+C_A\). \(L_\sigma=(L_g-\sigma L_o)/2\) gives \(+3C_A\), opposite zero. Soft integrability and Fourier residue factors verified. Raw \(q^2 B\) gauge determinant, \(C^{-1}_{12}=+1\), Hodge \(\gamma_{12}\Gamma=-\gamma_{34}\), \(F_{\rm raw}=2F_{\rm can}\) and common phase give the stated \(-8a m_q e^{2i\vartheta}\) gauge conversion and \(+3C_A/(4\pi^4)\) coefficient in the invariant. This independent acceptance explicitly concerns the ordinary external constant scalar test, not the native source/FE transfer. The additional coordinate hierarchy estimate §6 and native same-history two-geometry theorem are separate objects for review.
