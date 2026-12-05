# The axial source law and the rectangular supercurrent mixing space

Li Botao, human operator. Codex, independent AI transfer audit and author of the rectangular extension. Issue #305, adjoint overlap, input main `6035fea1e48b7fbf4cd5d66beff61fda9101ecba`. The integrated axial selection uses the separately derived all-component index phase. The operator counts concern local continuum jets through engineering dimension \(9/2\).

## The transformation on sources including contact terms

Write \(D\) for the packet overlap, \(C=\mathrm{spinJ}^{-1}\mathrm{chir}\), and \(Z_m(U,\eta)\) for the unnormalized original source polynomial at admitted links \(U\). The [full massless source identity](onsite_axial_sources.md) tests \(\psi=\lambda+\chi\), where the auxiliary ultralocal Gaussian with matrix \(-C\) is divided by \(\operatorname{Pf}(-C)\). Its invertible source multiplier \(\exp[-\eta^T C^{-1}\eta/2]\) retains all original contacts. At each field, coefficients of chiral degrees \(r_+,r_-\) in the resulting polynomial vanish unless \(r_+-r_-=\operatorname{Tr}[\mathrm{chir}(1-D)]\). This identifies the ordinary onsite spinor character on source slots. The [center-index computation](nonabelian_center_index.md) supplies the integrated quarter-turn phase.

The same Gaussian calculation works with a mass spurion. Add \(m\psi^TC\psi/2\) to the doubled exponent. At the quarter turn \(\psi\mapsto i\,\mathrm{chir}\,\psi\), this term reverses sign. For \(m<1\), shift the independent \(\chi\) integration by completing its square. The remaining kinetic matrix is \(CD+mC/(1-m)=CD_m/(1-m)\), its source row is \(\eta^T/(1-m)\), and the pair contact is \(-C^{-1}/(1-m)\). The determinant factors from \(\chi\) and the rescaling \(\lambda\mapsto\sqrt{1-m}\lambda\) cancel. Thus the resulting polynomial equals

$$
\exp[-\eta^T C^{-1}\eta/(2(1-m))]\,
 Z_m(U,\eta/\sqrt{1-m}).
$$

The doubled integral itself is polynomial in \(m\) on the entire real line. At \(m=1\) the displayed change of variables is singular and is not used. The local mass-spurion test uses its regular neighborhood of \(m=0\).

## Rotation group and basis before imposing equations

Use the packet's axes \(1,2,3,4\), with axis \(4\) temporal. Let \(P\) permute the three spatial axes only within subsets of equal period. The coordinate group is the product of the four independent axis reflections with these permutations as a semidirect product. For three distinct, two equal or three equal spatial periods it has order \(16,32,96\), respectively. The real spin seam is preserved on the temporal double cover. For reflection of axis \(j\) the spin lift \(i\,\mathrm{chir}\,\gamma_j\) preserves \(C\) and conjugates \(\gamma_j\) to \(-\gamma_j\), fixing the other three. Under an orientation-reversing coordinate map \(\mathrm{chir}\) and the Hermitian Wilson kernel both acquire a minus sign under conjugation, so their product in \(D\) is covariant. The product of the central, inversion-even plaquette factors is invariant. Equal axes admit their spin lifts by composing reflections with proper spin rotations. The physical table is at zero background, with general center backgrounds transforming by pullback. Fermion parity is odd for all listed insertions; their couplings to an odd source are even. Color charge conjugation of \(\mathrm{SU}(2)\) acts by an inner automorphism on the group, and the gluino is Majorana.

Use \(F_{rs}\) for the curvature in the flat coordinate frame and \(\nabla_j\) for the covariant derivative. Reflections assign each ordered Clifford blade the product of its axis signs. These 16 distinct characters form the full basis of spinor endomorphisms. Thus a field monomial selects one Clifford blade for each assignment of its coordinate labels. The single-gluino color trace and its covariant derivatives vanish. With dimensions \(3/2,2,1\) for the gluino, curvature and derivative, only \(F\psi,\nabla F\psi,F\nabla\psi,\psi^3\) remain. Bilinears use the color trace; the three-gluino term uses the alternating three-color tensor. The source insertion \(S_\mu=\gamma(F)\gamma_\mu\psi\) has the opposite axial action to \(\psi\).

For every unordered coordinate plane \(\{r,s\}\), choose \(r<s\) and sum the following expression over each distinct \(P\)-orbit of planes with unit weights:

$$
\gamma_r\gamma_s\operatorname{tr}(F_{rs}\psi).
$$

It has the axial action of \(\psi\) and is forbidden in the massless current divergence under the integrated quarter-turn law. The dimensionless parameter \(m\) enters \(D_m\). At fine lattice spacing \(a\) the engineering-dimension-one spurion is \(m/a\); its product with the plane operator has dimension \(9/2\) and the required axial action. This bare spurion identification defines no renormalized mass. For each \(j\in\{1,2,3,4\}\) and plane \(\{r,s\}\), sum over the \(P\)-orbit of the pair \((j,\{r,s\})\) in each of

$$
\gamma_j\gamma_r\gamma_s\operatorname{tr}((\nabla_j F_{rs})\psi),
\qquad
\gamma_j\gamma_r\gamma_s\operatorname{tr}(F_{rs}\nabla_j\psi).
$$

Every individual expression here has specified axis labels with no implicit index sum. Swapping the two plane labels reverses both the blade and the curvature. Thus all orbit coefficients are equal with orientations as chosen. The odd Clifford product supplies the correct axial action. Independent unsummed jets separate the different orbits and the two derivative positions.

For the cubic channel choose a blade \(\Gamma=\gamma_j\) or \(\Gamma=\gamma_r\gamma_s\). For each \(P\)-orbit of such blades sum the operators

$$
\epsilon_{ikl}\,(\psi^{iT}C\Gamma\psi^k)\,\Gamma\psi^l ,
$$

using the packet's orthonormal adjoint frame and its invariant alternating form. The color metric identifies its adjoint and dual indices. The symmetric spin bilinears \(C\Gamma\) from these ten blades span the dimension-ten symmetric spinor squares. The alternating color and three anticommuting fields require total symmetry in the three input spinor slots. For an output spin component \(u\) and three input spin components \(v,w,z\) in the same fixed spin basis, the tensor for one blade is therefore represented by

$$
(C\Gamma)_{vw}\Gamma_{uz}+(C\Gamma)_{vz}\Gamma_{uw}
 +(C\Gamma)_{wz}\Gamma_{uv}.
$$

The displayed entries are in matrix row/column notation. The three-field contraction has the current axial character: the vector bilinear is invariant at the quarter turn while the outside vector anticommutes with \(\mathrm{chir}\); for a two-form both signs reverse. Same-vertex source self-contractions in this channel vanish because contracting any two color slots by the contact metric annihilates \(\epsilon\). Contacts with other rows stay in the full polynomial identity.

The exact dimensions follow. “Derivative” counts each of the two positions separately, “plane” counts before massless axial selection or equivalently the distinct nonzero-mass descendants, and “quotient” is specified below.

| Equal spatial periods | Plane | Derivative | Cubic | Quotient |
|---|---:|---:|---:|---:|
| All distinct | 6 | 24 | 5 | 16 |
| Exactly two equal | 4 | 14 | 3 | 8 |
| All three equal | 2 | 6 | 1 | 2 |

Independent cubic representatives for the first row have blades \(1,12,13,2,23\), with digits denoting coordinate labels, for example \(12\) means \(\gamma_1\gamma_2\). For equal periods \(1,2\), take the orbit sums generated by \(1,12,13\); for three equal periods the sum generated by \(1\) suffices. These pivots result from row reduction of the displayed tensor on all four output slots and all twenty unordered input triples. Thus using only the spatially cubic Wilson table on a general rectangle misses permitted channels. [Wilson table and equations](../stage30_20261124/wilson/ward/thermal_channels.md)

## Divergences, algebraic relations and variational equations

Call the first and second unsummed derivative columns above \(A_{j,rs}\) and \(B_{j,rs}\), with the plane label \(\{r,s\}\) unordered. Every \(A_{j,rs}+B_{j,rs}\) is the corresponding ordinary divergence by the color trace product rule. In the quotient by these divergences take \(B=-A\). The complete continuum Bianchi relations are the orbit averages of

$$
A_{r,st}+A_{s,rt}+A_{t,rs}=0,\qquad r<s<t .
$$

The orbit averages of the gluino-equation contractions by \(\gamma_r\gamma_s F_{rs}\) give, at vanishing mass,

$$
\sum_{\substack{j\in\{1,2,3,4\}\setminus\{r,s\}\\\mathrm{axes}}}B_{j,rs}
 - B_{r,rs}-B_{s,rs}=0 .
$$

For the gauge variation take each coordinate component of the canonical target equation contracted by \(\gamma_k\psi\), in the normalization of the cited Wilson jet equation (12). If \(O_k\) denotes the cubic blade \(\gamma_k\) above, this gives

$$
\sum_{\substack{j\in\{1,2,3,4\}\setminus\{k\}\\\mathrm{axes}}}
 A_{j,\{j,k\}}=(g^2/4)O_k .
$$

Indeed the curvature contraction is \(\gamma_k\operatorname{tr}[(\nabla^jF_{jk})\psi]\), and \(\operatorname{tr}(T_iT_k)=-\delta_{ik}/2\) multiplies the target component equation's \(-g^2/2\). This is a quotient of **canonical target jets**. At finite cutoff the full link/spectral/collar force, nilpotent-source contact terms, point-split cubic and Bianchi defects are the ones in [the actual overlap Ward identity, equations (2)–(4) and (17)–(20)](ward20_current_and_defect.md). The gauge quotient, or its coupling normalization, is never inserted in place of those finite operators.

Every gauge or gluino equation times a local jet of the required dimension contracts with one of the listed spinor/color tensors by the reflection argument. Averaging the full relation space over \(P\) is exact in characteristic zero, and gives every invariant relation. After the divergence quotient, the respective dimensions \(24+5,14+3,6+1\) fall by \(13,9,5\) under these relations, respectively. The positive coefficient \(g^2/4\) rescales the cubic-coordinate block invertibly and cannot change that rank; the script computes the rank in its induced linear coordinates. This quotient lists potential obstructions; additional consistency identities or a dynamical vanishing require a separate argument.

Replay with Python, SymPy and NumPy from the repository root:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/e01_rectangular_check.py
```

The executable uses the donor spin matrices in `verify_overlap.py` and enumerates the exact permutation orbits, cubic symmetrizations and quotient ranks. On the inspected host the successful interpreter was `/Users/libotao/MinerU/.venv/bin/python3`.

**Assessment.** On its stated source convention the rectangular classification and local contact map supply the E01 tensor calculation. The linked all-admitted index theorem supplies the A09 phase used in the integrated selection. The new rectangular extension requires distinct review for credit. B08 still requires a gauge-invariant mass renormalization condition and control of the actual interacting output with C13; this finite selection gives neither estimate.
