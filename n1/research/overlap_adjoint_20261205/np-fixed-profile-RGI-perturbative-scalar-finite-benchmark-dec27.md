# Fixed-profile RGI perturbative finite normalization: scalar benchmark and one missing spin-two coefficient

27 December UTC. Research only. The actual lattice H_top next coefficient is not evaluated. This is an ordinary continuum perturbative benchmark conditional on matching both physical low lines to the same canonical RGI perturbative schemes. It does not infer anything from the scalar anomaly multiplet about the independent maximal-helicity spin-two finite amplitude.

## 1. Exact spectral coefficient from primary calculation

M. F. Zoller, OPE of the pseudoscalar gluonium correlator in massless QCD to three-loop order, https://arxiv.org/pdf/1304.2232, Eqs. (3.5), (3.14), (3.21), (3.27), PDF page 13 inspected in actual rendering. Its a_s=α_s/π=4a, a=g²/(16π²). The Q² derivative of the conventional scalar Wilson coefficient (3.5), divided by its leading coefficient, has NLO constant
```
(97 C_A/12 − 7 n_f T_F/3) a_s
```
and logarithm (11 C_A/6−2n_f T_F/3) a_s log(μ²/Q²). This is the pseudoscalar gauge curvature-square, not the conserved EMT tensor. Its mixing with divergence of axial current must remain. The paper constructs RGI Otilde via Eq.(3.21) including the axial mixing and computes its RGI Wilson coefficient (3.27). The latter subtracts
```
18 n_f T_F C_F/(11 C_A−4 n_f T_F) a_s
```
from the above *relative* NLO constant; the sign follows from the negative leading term in the actual displayed derivative. This is a multiplication by 18 n_f T_F C_F in the numerator, not its reciprocal (rendered formula checked).

For one adjoint Majorana use n_f T_F=C_A/2 and C_F=C_A. NLO matter graphs in the ordinary correlator have exactly one fermion loop with this adjoint Majorana half-Dirac color factor. The axial mixing factors are the corresponding adjoint trace and adjoint Casimir. The resulting relative constants are 83 C_A/12 a_s before RGI axial conversion and 71 C_A/12 a_s after. In a units these are 83 C_A/3 and 71 C_A/3. The difference −4 C_A a for the norm is precisely twice the operator factor −2 C_A a obtained from Larin's axial anomalous dimension and the independent native projected literal ν coefficient (the latter has its own original-packet/auxiliary scope, not a proof of continuum MS matching).

At this order the timelike spectral coefficient following from the Q² derivative has the same relative constant and log term. Indeed write C_0=c_0 L+c_1 a L+c_2 a L² plus a contact polynomial, L=log(Q²/μ²). The discontinuity divided by that of L gives c_0+c_1 a+2 c_2 a log(s/μ²), precisely the continuation of the derivative at this order; there is no new π² constant from ln². RGI running restores the log with relative coefficient +6 C_A a log(μ²/s), because d a/d ln μ =−6 C_A a² to leading order and leading spectral coefficient is proportional to a². Thus a fixed canonical perturbative RGI scalar (qtop up to its fixed leading normalization) has noncontact spectral coefficient
```
ρ_Q(s;μ)=C_Q a² s² [1+a C_A (71/3+6 log(μ²/s))+O(a²)]
```
as a formal fixed-order distribution, away from contacts. This statement uses the axial AB renormalization in Zoller, not unqualified multiplicative renormalization of GtildeG. The actual physical literal density may be identified with this RGI perturbative line only by the common local source/normalization matching; it is not automatic from topology.

## 2. Exact conversion to Euclidean separated position/profile

For dimension-four scalar, fixed positive r and away from coincident support, the spectral representation uses the Euclidean propagator D(r;s)=√s K_1(√s r)/(4π²r). Substituting z=√s r reduces the leading radial coefficient to the positive weight z^6 K_1(z) dz. Mellin integral gives
```
∫₀∞ z^m K_1(z) dz =2^{m−1} Γ(m/2) Γ((m+2)/2),  Re m>0;
at m=6: 384;
E(log z)=ln2+(ψ(3)+ψ(4))/2=ln2+5/3−γ_E.
```
At μ=1/r, spectral log(μ²/s)=−2 log z, so the point kernel coefficient relative to a² is
```
c_Q,point = C_A [71/3−12(ln2+5/3−γ_E)]
          = C_A [11/3−12 ln2+12γ_E].
```
This is approximately 2.27548877 C_A (a units), positive in this convention. It includes the RGI axial mixing. The coefficient of log(μ² r²) is +6 C_A, as follows directly by substituting z at a fixed μ. The polynomial contact terms have no effect on a separated reflected norm.

For a fixed scalar profile h supported strictly at positive time and a real reflected Gram, let
```
L_Q(h)= (∫ dx dy h(x)h(y) |θx−y|^{-8} log|θx−y|)
         /(∫ dx dy h(x)h(y) |θx−y|^{-8}),
```
with the fixed reflection-odd phase included in the Q norm so the tree reference is positive. Complex profiles use the sesquilinear analogue. Distances are positive and bounded on support. The tree denominator is nonzero. Uniform finite-order separated scalar kernel gives c_Q(h)=c_Q,point+12 C_A L_Q(h) at μ=1/r. This is a perturbative profile prediction, not unproved differentiated asymptotics for the lattice.

## 3. Independent spin-two line and invariant sum

The spin-two O transforms as (2,0) and the reflected conjugate as (0,2). At a nonzero vector x, the stabilizer is the diagonal SU(2); both restrict to its single spin-2 irreducible, hence the invariant pairing is one-dimensional by Schur. Equivalently it is the Sym^4 matrix of the unit chiral spinor map associated with x/|x|, up to convention and a scalar radial factor. There is no second noncontact tensor structure which could be calibrated by the anomaly scalar. This argument uses the same physical Spin(4) Ward family, not a conformal-theory assumption. Let K_O(x) denote this tree matrix factor times |x|^{-8}, with its OS reflection map. Define L_O(h_O) by the same free Gram weighted log-distance ratio with K_O and the fixed tensor profile. It can be signed if a tensor profile has a signed kernel, but its denominator is its nonzero positive free Gram.

The conventional MS gluon-transversity anomalous dimension at zero derivatives was independently checked from hep-ph/0008005 Eq.(41), hep-ph/0005028 Eqs.(10),(13) and the adjoint Majorana substitution in `np-coefficient-rg-dec27.md`: γ_O=6 C_A a+16 C_A² a²+..., in convention dO/dlnμ=−γ_O O; β_a=−6 C_A a²−12 C_A² a³+.... Define the RGI O by E_O(a) O_MS with normalization E_O a→1. Its factor is
```
d ln E_O/da=γ_O/β_a=−1/a−2 C_A/3+O(a),
E_O=a^{-1}[1−(2 C_A/3)a+O(a²)].
```
Hence the dimensionless O_RGI separated norm is proportional to a^{-2}[1+a(c_O^MS(h_O)−4 C_A/3)+...]. Call c_O,point^MS the **unknown full finite one-loop correlator constant** at μ=1/r. Its profile dependence at this order is fixed by the Callan-Symanzik log coefficient −6 C_A log(μ² r²), because μ∂_μ C_O+2γ_O C_O=0 through this order, and by the unique rotation tensor. Therefore c_O^MS(h_O)=c_O,point^MS−12 C_A L_O(h_O). The full product in the canonical RGI matching benchmark is
```
H_top/H_∞ = 1 + a {c_O,point^MS
 + C_A [7/3−12 ln2+12γ_E +12(L_Q−L_O)]} + O(a²).       (P)
```
For equal log-distance means the known scalar plus anomalous-dimension subtotal is approximately +0.94216 C_A; the unknown spin-two point constant can cancel it. Thus finite one-loop spin-two correlator, not the two-loop anomalous dimension alone, is the missing conventional perturbative datum. The product coefficient is invariant under a finite O_MS rescaling: if O_MS→(1+c a) O_MS, c_O^MS→c_O^MS+2c and E_O→(1−c a)E_O. Coupling analytic redefinition at order a² cannot shift a coefficient of the leading constant product, once both lines use same a. This is an actual fixed-profile benchmark, not a comparison invented by redefining one coupling to match κ. Whether it is the true overlap physical coefficient requires matching to the common physical source family and control of the finite weak shape series.

No literature source located here provides c_O,point^MS. Bochicchio–Papinutto–Scardino arXiv:2405.02469v2 is explicitly lowest perturbative order plus RG improvement and leading/nonleading large-N topology, not the missing finite O(a) correlator. The EMT tensor two-point NLO literature computes conserved (1,1) rather than the (2,0) line. Do not substitute either. A dedicated finite spin-two two-point calculation in standard BRST perturbation theory, including all direct curvature and action/source contacts and a finite matching to the exact physical common column, is required.

Signed Dot finite-jet lane. 
