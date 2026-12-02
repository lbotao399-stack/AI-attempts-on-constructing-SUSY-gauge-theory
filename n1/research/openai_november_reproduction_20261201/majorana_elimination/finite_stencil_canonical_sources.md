# A nearest-neighbor Euclidean representative for onsite canonical marks

Keep the one-species Wilson–Majorana regulator and the two transfer cuts $X,T$ of the [Gauss-trace calculation](local_gauss_charge_spectrum.md). The [massive-QCD normalized source][qcd] retains the entire insertion polynomial and the [chiral reflected test][chiral] pairs a mark with its reflection. We implement both operations in this regulator. In equations (8) and (11)–(13) of the [native coherent map][map] use its $P=A/(2\kappa)$ and $M=2\kappa B^{-1}$, where $A$ and $B$ in this paragraph are its spatial pairing and occupation matrices. The coherent annihilation half of the original dimensionless $\lambda$ is $\sqrt{2\kappa}\,\psi$, and its creation half is $\sqrt{2\kappa}\,\bar\psi$. These factors cancel the per-row factor of the coherent map. [Physical field normalization][units]

## Inverting the ordered map

For a Grassmann polynomial $G$ write $F[G]$ for its one-slice Berezin coefficient. In $F^{-1}F[G]$ all annihilation halves, placed first, are replaced by the rows of $d=F^{-1}cF$; the following creation halves are replaced by $c^\dagger$. Inverting the triangular factors in equation (13) of the native map gives exactly
$$
 d=M\big(c-P^\dagger(c^\dagger)^T\big).
$$
Consequently the right symbols of $c$ and $(c^\dagger)^T$ are respectively
$$
 M^{-1}\sqrt{2\kappa}\,\psi+P^\dagger\sqrt{2\kappa}\,\bar\psi^T,
 \qquad \sqrt{2\kappa}\,\bar\psi^T .                               \tag{1}
$$
Both $M^{-1}=B/(2\kappa)$ and $P^\dagger$ use at most one spatial Wilson link. Their rows are gauge covariant with bounded coefficients throughout the mass cap.

For an ordered product first expand $c=M^{-1}d+P^\dagger(c^\dagger)^T$ and retain every CAR contraction when moving all $d$ rows to the left. The uncontracted terms give exterior products of (1). A creation part at an earlier row crossing the annihilation part at a later $c_j$ gives $P^\dagger_{ij}$ for earlier $c_i$ and $\delta_{ij}$ for earlier $c_i^\dagger$, because $\{d_k,c_i^\dagger\}=M_{ki}$. A later creation row contributes no such contact. Carry the usual exchange sign for intervening uncontracted rows, or apply the adjacent CAR relation recursively. The result has support within one spatial link of the canonical support. It gives
$$
 F[G]=F O
$$
for the entire prescribed canonical word $O$, including its scalar and lower-degree contacts. At one site the pairing matrix has zero onsite block. Every monomial of the [charge spinor and cubic blade](local_charge_spinor_spectrum.md) uses three distinct colors. Thus all contacts internal to each of those monomials vanish, and the ordered products of (1) are literal three-gluino polynomials with bounded spatial-link coefficients. The procedure applies to the onsite charge projection as well, with its full contact terms.

## Exact clocks for the original Euclidean source and its reflection

For a bounded gauge-independent invariant $O$, its right symbol has spatial mark $B_O=F^{-1/2}F[G]F^{-1/2}=F^{1/2}OF^{-1/2}$. The native reflection reverses the order of coherent rows and maps $G$ to the symbol of $B_O^\dagger$ on the reflected slice. Let $Y=(vF)^{1/2}K^{1/2}$ as in the charge calculation. Then
$$
 YO=B_OY,\qquad B_O T=T B_{O^\dagger}^\dagger.
$$
Hence the original trace of any ordered collection of such literal symbols at distinct times equals the kinetic trace of the corresponding canonical operators at those times. Move $Y$ once all the way around the trace. For Hermitian $O$ and $1\le R\le N-1$, the two opposite placements of the adjoint give
$$
 Z^{-1}\operatorname{Tr}(T^{N-R} B_O^\dagger T^R B_O)=C_N(R+1;O),
 \qquad
 Z^{-1}\operatorname{Tr}(T^{N-R} B_O T^R B_O^\dagger)=C_N(R-1;O).
$$
Here $C_N(R;O)=Z^{-1}\operatorname{Tr}(X^{N-R}OX^R O)$. Two unreflected right symbols give precisely $C_N(R;O)$, as do two adjoint symbols for this Hermitian $O$. Consequently the literal one-slice mark whose spatial operator is $(B_O+B_O^\dagger)/2$ has the positive diagonal
$$
 \tfrac14[C_N(R-1;O)+2C_N(R;O)+C_N(R+1;O)].                       \tag{2}
$$
The mark with operator $(B_O-B_O^\dagger)/(2i)$ has the positive diagonal with the middle coefficient $-2$ and the same outer coefficients. These are respectively the multipliers $\cosh^2(s/2)$ and $\sinh^2(s/2)$ in the absolute log-gap measure at distinct lags. At $R=1$ the appearing $C_N(0;O)$ is the canonical equal-time reading. A literal product at coincident Euclidean time must still go through the joint Berezin map.

In particular (2) realizes the refinement-first coefficients $9/(2\pi^6)$ and $1/\pi^6$ at power nine, and the zero log decay rate per period at $N/3$ for every $m_N\to0$, for genuine spatially local Euclidean three-gluino sources in the original physical measure. The second Hermitian combination has a further two powers of decay in the massless refinement-first limit: if the power-nine coefficient is $b$, its power-eleven coefficient is $45b/2$. Indeed its positive spectral multiplier is $s^2/4+O(s^4)$ at zero; the limiting original density integrated up to $h$ has coefficient $b/9!$ at $h^9$. Integration by parts in this measure gives the factor $9\cdot10/4$, without differentiating an asymptotic remainder. At nonzero limiting mass (2) multiplies the threshold coefficient by $\cosh^2(3|\log(1+m_*)|/2)$. The signed negative mass-tuning wedge still uses its prescribed magnetic and total-current rows.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [fafbbaa4][input]. Distinct OpenAI Codex AI review by transfer_review checked the inverse shear, all ordering contacts, reflected lag and both Hermitian combinations. [Exact finite replay](check_finite_stencil_sources.py)

[map]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage25_20261124/source_transfer_theorem.md
[units]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L49-L72
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L70
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fafbbaa4dcd3391d91d0b318486d9113520edc1f
