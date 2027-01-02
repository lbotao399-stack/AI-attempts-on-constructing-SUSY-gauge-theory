# Actual selected E Gaussian, connected active-coordinate contact, and flat color selection

Scope: exact finite mathematical derivations on the original selected E analytic branch and its active coordinates, not a proof of full normalized Ward restoration, no native replay or scoring credit. Native source pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0. This note explicitly distinguishes the ideal full-bed covariance of ACTUAL_GAUGE_LOW_ARM from the actual selected finite-cut, windowed E Gaussian.

## 1. Exact three different matrices on the original source

Use the original fixed Stores A, Forest F, native discrete Choices k, and retained field V. In YM/SectorNext/GAUSSIAN_SECTOR_CHANGE/Remainder.lean define M=move T x V k (shots S x) A F, v=source T x V k (shots S x) A F q d Y and:
```
G = M^T M = Rows.gram,
l = M^T v = Rows.blame,
g(a) = 1/2 ||M a+v||^2 = Rows.guide.
```
Here a is the real counting-coordinate active vector and Y is the original frozen field, integrated against its frozen probability Haar measure. The active index is Active A x F times actual ColorIndex. There is no frozen coordinate or tree trunk among the active derivative coordinates. LocalGaussianLaws/AffineMatch.lean Assembly.sub_gram is the exact equality between this Gram and the active register principal submatrix of Assembly.repaired (the finite path-cut, signed-averaged channel matrix). The original T.up.Bounds and same Patch.Branches are its premises; the noise slope is kept as individual where a collective differentiability claim is not authorized.

The actual native Gaussian covariance is **not** G^-1. In Chosen.lean and Windows.lean,
```
P = per (panels A F) G,
C = fog A F T x V k = (P+P^T)/2,
m = meanLog A F T x V k q d Y = -P^T l.
```
Each column of P is the lifted column of the inverse of the actual panel's principal G with its own true membership, not the corresponding column of a global inverse. Actual Handoff establishes both C.PosDef and G.PosDef on the admitted flags-equal sector. In particular the exact conditional affine coordinate map in Change.dyed uses
```
s = coupling R.beta = beta^(-1/2),
a = m + s z,      z ~ Gaussian.cloud C.
```
Change.by_coupling explicitly gives s^-2=beta. Gaussian.cloud_cov and cloud_center provide covariance C and zero mean exactly in real counting coordinates. The physical coordinate covariance of this *reference* cloud before reweighting is beta^-1 C, with center m; m is not asserted to be the exact minimizer of g. The ideal full-bed treeInverse/cutHead of the preceding note is a third different covariance and cannot be substituted for C. AffineMatch expressly forbids this; Watch prices omitted path rows separately. No physical mass gap is assumed; the finite positive precision here is for gauge active coordinates only.

Let p(a) be the literal product of reserve q J d, doors q d, D.bill A k U V, S.likelihood U k, exposed R (till x) U, each evaluated at the same physical A F V Y (tape a). Let r(a) = averaged (Rows.residual ... U a). The exact real density multiplier of the reference cloud is
```
H(a) = p(a) exp[-beta r(a)+Adj(a)],
Adj(a) = 1/2 force_C(z) - beta g(a).
```
This follows directly from Change.dyed, Remainder.adjusted and coupling, with no approximation or denominator manipulation. Handoff retains the outer prefactor/chartCost, sector sieve, tag sum and original frozen Haar. Any additional actual marked wave coefficient or interacting scalar factor is a part of the inserted mark h or of p, not erased. If subsequently normalizing by a physical partition, sum/integrate all sectors with their own prefactors before division; a sector with zero physical weight is not divided by.

## 2. Connected active-coordinate identity including the adjustment

On a fixed smooth branch let h(a) be a scalar/matrix/exterior coefficient test (linear componentwise), compactly supported in a smooth active chart if the incoming multiplier is not globally smooth. This includes any genuine smooth local bump as part of h, whose derivative is retained. All variables except a, including Y, V and discrete tags, are held fixed. Write E0 for the reference Gaussian cloud integral, and define the undivided weight integral U(h)=E0[Hh].

Gaussian integration by parts on z (positive definite finite real C, exact normal density) gives, since a- m = s z and d/dz=s d/da at fixed parameters,
```
E0[(a-m)Hh] = beta^-1 C E0[partial_a(Hh)].
```
The sign is positive: derivative of Gaussian density is minus C^-1 z times that density, whose integrated product derivative is zero. As a function of a, the exact adjustment derivative is
```
partial_a Adj = beta C^-1(a-m) - beta (G a+l).
```
Thus the beta^-1 C times first term on RHS exactly cancels the LHS; this cancellation is **mandatory**, not an argument for a vanishing physical fluctuation. Using invertibility of C yields
```
U[(G a+l) h] =
   beta^-1 U[partial_a h]
 + beta^-1 E0[exp(-beta r+Adj) (partial_a p) h]
 - U[h partial_a r].
```
In particular the sign of the residual contact is negative. No division by p, h or a vacuum overlap. The product derivative of p differentiates each individual native factor, including reserve, doors, D.bill, likelihood, exposed, and any scalar factor placed there; a zero factor is not logged. If h includes gauge-dependent native CAR/Fock marked transfer, its complete active derivative includes those coefficients, normal ordering contacts and actual basis/source pullback. This is an exact contact equation on the same weighted law. It is also the ordinary integration-by-parts identity for p exp[-beta(r+g)] in physical real a coordinates after the exact affine density change. The actual Gaussian C disappeared from the rearrangement because its density cancellation is exact, **not** because the physical law has covariance G^-1. The C matrix remains the genuine Gaussian reference measure and in all estimates that use that reference.

On the actual admitted positive G, put a_* = -G^-1 l. Solving the finite identity gives
```
U[(a-a_*)h] = G^-1 { beta^-1 U[partial_a h]
  + beta^-1 E0[exp(-beta r+Adj) (partial_a p)h]
  - U[h partial_a r] }.
```
This does not equate a_* with the actual reference mean m. In particular there is no license to replace the native affine dyad by a new Gaussian centered at a_*. G^-1 appears as an algebraic inverse of an exact Schwinger--Dyson identity only.

For full active domain with a hard branch indicator the product derivative must be distributional. For example if p=1_D p_0 on a Lipschitz smooth-boundary patch D with outward unit normal n, then partial_a p=1_D partial_a p_0 - n p_0 dS_boundary. The resulting term is the corresponding **negative** boundary flux paired with h exp[-beta(r+g)] (converted with its same positive Gaussian conversion constant). If r itself jumps across a branch use the jump of the entire density, not a product of distributions. No premise here proves arbitrary interfaces have this regularity or their surface contributions vanish; the safe rigorous statement is for compact tests in the common smooth branch, with the derivative of such test included. Compactness of the physical Haar space alone does not justify ignoring boundaries in these active coordinate charts.

## 3. The actual global SU(2) action and the flat color constraint

For a constant u in SU(2), use one site-independent conjugation on both original fine U and retained V. YM/RG/Patch.lean usesMin, axialCost, eligible, minimizing and bondCost are invariant/equivariant because price/chord are conjugation invariant, transport conjugates, and normalized frames satisfy h(center)=1. The actual original Gold.cloth is Patch.Branches, whose frame_unique and predictor_unique guarantee that the actually selected minimizing frame or best predictor conjugates whenever that branch is used. On the fallback branch the normalized axial path formula conjugates explicitly. The discrete geometric tags and their eligibility remain unchanged; no change of arbitrary choice across gauge orbit. Consequently every original Block.likelihood is unchanged, each prediction conjugates, and product noise and its Haar measure are invariant. The original Retag/Afford.energy_gauge and Entry.minted_gauge show the same for retag energy/indicator. Forest geometry and active panel address selection involve sites/flags (flags are gauge invariant), not axes in color space. Skye/Bent.brake_g gives same-Forest graft covariance; Peaks/Guide.jig, joint_g and its temper/torch implement the actual two-field native action. The corresponding one-body operators foal, wh, ticketT, pine (Peaks/Harbor; products/inverses on actual guarded set) transform under these native unitary actions; no independent rotation of output coordinates. Literal field and normal-ordered contact covariance including the physical paired slots is as in ACTUAL_GAUGE_MARK, using adjoint color and its transpose pullback. A smooth branch crop or test used to infer a color selection rule must itself be invariant (a compact rotation-invariant crop can be chosen in the flat analytic chart). No assertion that arbitrary gauge-fixed component selection or arbitrary frozen Y separately is invariant: frozen Y must be transformed too and then integrated, unless Y=1 or invariant.

At strict flat retained V=1 and invariant frozen support, Assembly.repaired(0) acts as spatial/slot matrix tensor identity on colors: the flat geometric path holonomies and signed channel transformations do not change a constant adjoint color, while original raw color scalar product contracts two equal colors. Panels include all colors for each spatial slot. Each principal inverse, column lift, and symmetrization therefore also acts as color identity in C, whether or not its spatial part is the full inverse. Thus the selected finite-cut cloud is color-isotropic; the center and exact reweighting transform together. At a flat, color-invariant normalized source, a gauge-singlet F lambda integrated to one retained adjoint fermion has no invariant single-adjoint coefficient. This is an exact covariance statement where the complete transfer/source is covariant, not a global physical source-reconstruction claim.

A sharper perturbative diagnostic: derivative of an equivariant one-fermion row R_{ab} with respect to a fine gauge component c at flat is an invariant rank-three tensor in adjoint color, hence a multiple of epsilon_{acb}. Contracting the linear F^a fluctuation with c=a in the color-diagonal Gaussian covariance gives zero. This does not remove the actual first coarse gauge derivative of the same current.

## 4. First coarse gauge derivative and mixing: the surviving exact contact

Let b_d denote a single declared coarse gauge-coordinate component (d color) along the same original smooth retained chart. Hold all original geometric tags and branch addresses fixed; derivatives of V, source, shift, C, Gram, charts and all physical factors are included. At fixed z, the explicit reference cloud score is
```
S_C = -1/2 tr(C^-1 C') + 1/2 z^T C^-1 C' C^-1 z.
```
In differentiating a=m+s z also include a'=m'+s' z, with s'=0 at fixed stage beta. Since the original normalized chart has prefactor/chartCost depending on C, and the adjustment depends on C, m, and a, differentiating only the Gaussian score is wrong. The exact recolored density change in §1 permits instead differentiating in physical a at fixed coordinate; then the complete derivative is directly that of the original p exp[-beta(r+g)] and the actual outer factors. The three terms are p', -beta p r', and -beta p g', with no extra Gaussian score (it has canceled against the exact conversion). Outer factors, sector sieve, and frozen law are held only if constant in the parameter; otherwise differentiate them too. On a locally admissible branch with suitable dominated derivatives this gives the exact usual connected normalized derivative of an inserted mark: expectation of its derivative plus covariance with the complete physical score, when a logarithmic score is actually valid. More generally use the undivided measure derivative and quotient rule, never log a zero factor.

For the linear curvature receiver D in a fixed active chart, with a linear gauge fluctuation factor, the fluctuation correction to the inserted row h is exactly the contraction of D G^-1 with the right-hand side of §2 (including all color/slot indices). In the actual first coarse derivative D, G^-1, l, p, r, h may change; at fixed coordinate:
```
(D G^-1)' = D' G^-1 - D G^-1 G' G^-1,
a_*' = G^-1 G' G^-1 l - G^-1 l'.
```
Contract with h derivatives and the same physical measure derivative, not only its explicitly selected covariance derivative. The mean arm additionally yields derivative of its base field and a_*. This is an exact source receiver for the linear fluctuation channel; the nonlinear remainder of the actual field strength and the original hard boundaries remain separate.

The mixed rank-four color tensor from differentiating the transfer once in fine fluctuation color c and once in coarse color d has invariant basis
```
A delta_ab delta_cd + B delta_ac delta_bd + C_0 delta_ad delta_bc.
```
At every fixed noncolor collection of slots, the contraction c=a gives exactly (A+3B+C_0) delta_bd. This coefficient is **not** forced to vanish. The actual literal turnLink uses arc(t)=exp(i t sigma_c) on the left. The generator on adjoint columns is
```
(G_c)_{ab} = tr[sigma_a (i sigma_c sigma_b - sigma_b i sigma_c)]/2
           = -2 epsilon_{acb}.
```
The double-turn product order matters:
```
sum_a (G_a G_d)_{ab} = 0,
sum_a (G_d G_a)_{ab} = +8 delta_bd.
```
This is a positive coefficient in the actual literal turn convention, not the sign of an arbitrary transformed field. It illustrates why the mixed derivative term in the contact cannot be dismissed by the rank-three zero or by interchanging ordered link products. In particular the sign/size of the complete physical first coarse derivative needs all D', Gram', source/row and residual contacts, not just one ordered color product. Exact independent SymPy checker verifies rank1--rank4 invariant dimensions 0,1,1,3 directly from all three Pauli Lie algebra generators and both ordered contractions. At flat the whole color-singlet one-adjoint coefficient is zero on an equivariant closed set, so the scalar normalization quotient's derivative times this zero vanishes; its genuine numerator derivative need not vanish.

Open: strict native receiver, actual bound or evaluation of the complete physical rank-four coefficient on the selected current/mass normalization, interface control, and uniform comparison of actual finite-cut E law to the ideal full-bed derivative arm. The exact adjustment has ruled out an unjustified centered Gaussian factorization, not solved the quantum mixing.
