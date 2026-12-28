# Original chiral finite part and neutral dimension-six scalar: exact vacuum atom, not an uncentered lower bound

Signed /root/np_coefficient_rg, Dec28. Pins: Ring blob 4629843c811d36c8e112872260f01e1b62331204 (PR1053, author 4ae811…), Theorems 1–2 and §6; Expansion d30933e9051322c756825cefb24e514532ac7276 §§4–7; PR1075 Nonvanishing db9b5c803b8e8a260c570a14ef044d43b34a7564 §§1–4 (explicitly conditional selected A/P input); related centered moving dimension-six hierarchy note and two-dimensional neutral primitive quotient. Distinguish the actual original fixed scalar prescription from algebraic underdetermination of its value.

## 1. Actual exact zero-energy atom

On the same selected e=0 A functional, \(\varphi=M_+\), \(\bar\varphi=M_-\) in original normalization and reflected adjoint phases, use a real smooth unit-integral profile f of positive time and the two OS vectors \(u=[\varphi(f)]\), \(v=[\bar\varphi(f)]\) in the same reconstructed H. If phases are not chosen so reflection interchanges the two letters without sign, absorb the unit phase in v; it does not change the inequalities below. For \(T\ge0\), translation of the positive-time profile by T does not cause overlaps with its reflection. By the exact same-chiral separated identity of Ring Theorem 2,
\[
  \langle v,e^{-TH}u\rangle=\xi
\]
in the declared phase convention. Let \(P_0=1_{\{0\}}(H)\). Strong convergence \(e^{-TH}\to P_0\) by the spectral theorem yields
\[
 \langle P_0v,P_0u\rangle=\xi,\qquad
 d_+d_-\ge|\xi|^2,\quad d_++d_-\ge2|\xi|,\quad
 d_\pm=\|P_0[\varphi_\pm(f)]\|^2 .
\]
The off-diagonal complex spectral matrix element has no positive-energy component (uniqueness of Laplace transform of the finite complex spectral measure). The neutral correlators satisfy \(\langle u,e^{-TH}u\rangle\ge d_+\), and likewise for v. If actual CP/equivalence of the mirrored Gram is imposed, \(d_+=d_-\ge|\xi|\). This is a **physical**, selection-specific zero-energy neutral spectral contribution, not a perturbative numerical inference. Under the hypotheses of PR1075 with ξ>0 it is strictly nonzero. In a pure selected vacuum sector with \(P_0=|\Omega\rangle\langle\Omega|\), one has \(d_+=d_-=|\omega_{\lambda}(\varphi)|^2=|\xi|\) when \(\omega_{\lambda}(\varphi)^2=\xi\) by the descent; if using the Z4-invariant mixed functional, P0 need not have rank one. For any such unit-integral profile the atom is the same, because joint spectral support on nonnegative energy in the forward cone implies zero energy also has zero spatial momentum, and translation invariance on that subspace.

## 2. Why this actual contribution does not give the uncentered dim6 vacuum coefficient

Ring Theorem 2 treats \(\varphi\varphi\), not \(\varphi\bar\varphi\). Its local coefficient is in \(\ker q\) up to an error, hence a q-image in the centered quotient. Its scalar \(\xi\) drops out of the centered expansion. The P/A transfer in Nonvanishing §3 eliminates the mean of the q-image exactly and compares this *same-chiral* identity coefficient across two functionals. It does NOT identify the finite neutral local product; the neutral mixed product is not annihilated by this q, because \(q\bar\varphi\) is nonzero.

For the actual original mixed product use Expansion Proposition 1, with its original number N and uncentered single-field convention. The exact relation is the actual neutral separated two-point scalar = N + expectation of its complete field coefficient + small residual. In the neutral scalar sector modulo total derivatives and actual Q-images, the remaining two independent primitive classes can be taken in moving coordinates as the two opposite-chiral quartics, including \(X_6\). Neither uncentered mean is fixed by the same-chiral relation, whose nonidentity terms have vanishing Ward mean after their own literal scalar records are restored. In the P/A comparison, a general neutral pair therefore has a surviving linear combination of the two primitive **mean differences** in addition to its lower/scalar ledger. To compare the neutral P and A numbers one must supply those means or an actual independent pair of neutral finite-part measurements. One cannot transfer their equality by repeating Nonvanishing (9)–(10); the q-closure step (10) fails for the mixed pair.

Spectral decomposition of the actual neutral product isolates the positive zero-energy atom \(d_\pm\); the remainder is the nonnegative positive-energy spectral integral before local subtraction. The dimension-six finite part is defined using actual local lower coefficients and scalar records at the SAME original cutoff/volume/normalization, not by projecting onto P0. Positivity is not preserved by subtracting those singular lower terms. No proof of nonnegative (or zero) finite part of the positive-energy remainder is present in the source packets. Consequently even the exact strict lower bound \(d_\pm\ge\xi>0\) does not give the desired lower for \(\omega(X_6)\), much less for the two condensate combination in the physical qO invariant. This is an exact missing comparison, not an ambiguity permitting arbitrary redefinition of the frozen field.

## 3. A quantitative spectral obstruction to inferring local finite part from ξ, positivity and gap alone

This is an abstract positive spectral test, NOT another admitted overlap gauge law or a modification of the physical reader. It shows why the above missing scalar estimate cannot follow merely from the mass gap and same-chiral constancy. In four-dimensional Euclidean conventions write the free massive scalar kernel
\[
 \Delta_{\sqrt{s}}(r)=\frac{\sqrt{s}K_1(\sqrt{s}r)}{4\pi^2 r}.
\]
For fixed \(s>0\) its small-r expansion is
\[
 \Delta_{\sqrt{s}}(r)=\frac1{4\pi^2r^2}+
 \frac{s}{8\pi^2}\left(\log r+\frac12\log s-\log 2+\gamma_E-\frac12\right)+O_s(r^2|\log r|).
\]
Consider two positive massive spectral measures with a common positive background \(\rho_*\) and the same fixed vacuum atom d:
\[
 \rho_A=\rho_*+\lambda(\delta_1+\delta_3),\qquad
 \rho_B=\rho_*+2\lambda\delta_2,\quad\lambda>0 .
\]
Here labels are mass squared in fixed physical units, so the positive support remains above the same common strictly positive lower edge if that background starts at e.g. s=1. A common background \(\rho_*(ds)=Cs\,1_{s\ge1}\,ds\) supplies the dimension-three leading r^-6 singularity; this follows by the change \(u=\sqrt{s}r\), and \(\int_0^\infty u^4 K_1(u)\,du<\infty\). Both perturbations have equal total weight \(2\lambda\) and equal mass-square first moment \(4\lambda\). Thus their neutral two-point functions have exactly the same divergent r^-2 and log r changes, in addition to the identical background UV singularities and identical zero-energy constant. Yet after a common fixed subtraction of all singular terms their finite terms differ by
\[
 \lim_{r\downarrow0}(G_A(r)-G_B(r))
   =\frac{\lambda}{16\pi^2}(3\log3-4\log2)
   =\frac{\lambda}{16\pi^2}\log(27/16)>0 .
\]
This is an exact sign proof, not a numerical extrapolation. The roles can be swapped and λ varied, without changing the positive-energy lower edge or the zero-energy atom. Both are positive neutral spectral laws with a constant same-chiral two-point if the nonzero-energy scalar fluctuations are complex with no same-chiral contraction and the common vacuum component is a real sign variable ±√ξ, equally weighted. Such a scalar pair can also be embedded in a direct sum/integral of ordinary massive free paired chiral multiplets (A,B, quadratic superpotential mAB with discrete charges 2,0), with a central sign vacuum label; this optional model is only an abstract SUSY check, not the SYM field content. No need to assume it has the original scalar OPE or dynamics. The positive spectral laws alone exhibit distinct local finite parts despite identical atom, divergence differences and gap. The fixed uncentered overlap scalar is of course determined by its full physical law, not freely variable; this test only rules out a deduction from the restricted data just listed.

## 4. Remaining actual supplier

To turn the centered Wilson coefficient into a genuine nonzero fixed vacuum beyond-all-orders contribution one still needs the ORIGINAL neutral dimension-six scalar records in the chosen physical normalization, with a quantitatively nonzero linear combination (and control of the fixed-old rotation and perturbative scalar subtraction). An actual bound on the neutral positive-energy finite part, or two independent uncentered neutral source measurements with the existing complete-field/scalar ledger, would supply it. A same-chiral ξ lower bound or conditional gap, without such data, cannot. Exact θ matched symmetry and charged compact suppression remain separate. No grade or unrestricted E12 claim.


## 5. Exact finite index selection separates the two missing scalar programs

The original centered exterior rank-selection identity is applied to a complete word before the constant half-form, with actual integer charge (not merely the residual Z4 label). For pure raw \(\varphi_+\) of charge +2 and \(\varphi_-\) of charge −2, the same-chiral two-reader word has charge +4, the opposite-chiral reader charge zero. In the original index convention ordinary massless word evaluation is zero unless \(\nu=\operatorname{charge}(W)\); vacuum denominator is the same neutral \(\nu=0\) partition. Thus the literal fine-born same-chiral number reads the +4 saturation numerator whereas the literal opposite-chiral four-spin number reads the zero-index numerator. The two neutral quartic color contractions are likewise charge zero in the raw centered pure basis. This is not a claim that the full fixed-old high scalar has no charged admixture; its actual reference/compact/equation/source conversion and scalar records still have to be computed, and must not be reconstructed by taking products of separately half-form-centered polynomials.

The finite-volume saturation positivity of the +4 winding branch therefore does not give a pointwise lower bound on an uncentered neutral local quartic integrand, even before the original scalar subtraction. The exact physical mixed-state spectral conclusion of §1 shows that positivity/charged constancy nevertheless connects the long-distance neutral *state*, not the local finite part. The independent local neutral scalar program must still be measured in the original zero-index response plus its actual restored terms. This exact source separation explains why an index-sector +4 lower certificate or the same-chiral \(\Phi_0\) identity is insufficient by itself for the desired neutral qO scalar coefficient.


## 6. The nonzero chiral atom is not itself an atom of the fixed qO norm readers

Under the vacuum-sector conditions used for the conditional gap (each selected sector has a single scalar vacuum vector), the three physical separated norm readers in \(I_h\) have zero vacuum projection. The topological pseudoscalar is the original \(\nu\)-line \(\partial R\); its matrix element on the zero joint energy-momentum subspace is zero by exact translation differentiation. The odd descendant D in the qO relation is a literal derivative of the physical supercurrent, so likewise has zero vacuum projection (or simply odd parity versus that scalar even vacuum). The curvature-square highest component O transforms nontrivially under Spin(4), and its vacuum one-point is zero in the rotation-invariant vacuum. Thus these statements hold sectorwise and then in the actual associated mixed direct integral. They do not require arbitrary old high composite purity.

Consequently the positive chiral-bilinear atom of §1 does not directly supply a missing constant term of these fixed O,Q,D numerator/denominator two-point spectral functions. It can influence them only through the local dynamics/condensate/OPE coefficients or the positive-energy spectral weights. A strict nonzero ξ is therefore very meaningful dynamical information for the gap and chiral order parameter but is not immediately the sought flat contribution to the physical vacuum qO normalization.
