# Digital-radial staple curvature covariance: explicit local energy/log error, not near-sharp general smoothing
U10 lane. Addendum ae130 exact scale-independent native index mean. Derives actual finite quaternion covariance error and quantitative bounds; retains limitation on full charged cores.

Assume same genuine digital radial path and normalized actual staple mean U^R with b<1/4. Fix one oriented plaquette p with prescribed actual edge orientation. For each z, Q^z_e is exactly the gauge transform of the translated raw link field by P_x^z, hence its plaquette holonomy equals actual conjugate of U_{p+z}. The four relative unit quaternions a_e^z=Q^z_e U_e^-1, after transport by original plaquette prefixes to common root (literal inverse on reversed edges), are unit and satisfy
    Q^z_p = (product_{edges} a_e^z in fixed order) U_p.
On reversed edge the normalized mean equals inverse of forward normalized mean, since quaternion inverse on unit sphere is linear conjugation and normalization commutes; use same z outcomes. Let A_e=E_z a_e^z and b_e=A_e/|A_e| with actual transported prefix. Then
    U^R_p = (product b_e) U_p.
The scalar/type coefficients are real; true color conjugation commutes with expectation and k projection.

Set d_e^z=a_e^z−1, norm≤2. Expanding the finite four-factor ordered products, constant and every linear term of product(E a_e) and E(product a_e) coincide exactly. Every remaining product of≥2 d's bounded by fixed C sum |d_e|² by 2ab≤a²+b² and |d|≤2, including actual noncommutativity (no commuting products). Same for product of expectations using Jensen. Normalization error ||b_e−A_e||=1−|A_e|≤1−|A_e|²=E|a_e−A_e|²≤E|a_e−1|² because unit quaternions. Telescope normalization four times. Since k=(U−U†)/2 is real linear Lipschitz in quaternion coordinates, actual curvature comparison obeys
    |k(U^R_p)−E_z Ad U[P_x^z] k(U_{p+z})|
       ≤ C Σ_{e incident p} E_z ||Q_e^z U_e^-1−1||² .          (1)
This is exact covariance-variance error, not square of averaged discrepancy.

For the actual ribbon, S_z=sum true visited chord r with bounded per radial interval multiplicity as ae130, ||Q U^-1−1||≤min(2,S_z). Weighted Cauchy with weights (1+l)^−1 for radial interval l gives
    S_z² ≤ C log(2+R) Σ_{actual visited p} (1+dist(p,x)) r_p².
Use exact encounter prob ≤C(1+d)^−3 from ae130 to average:
    E_z||Q U^-1−1||² ≤ C log(2+R) Σ_{p in true ribbon hull} (1+d)^−2 r_p².        (2)
No random independence across plaquettes. All physical orientations/genuine row reads retained. Define truncated positive scalar kernel K_R(d)=1_{d≤CR}(1+d)^−2; its actual four-dimensional ℓ2 norm ≤C sqrt(log(2+R)), using shell counts O(d³). For any deterministic actual output roster B with complete genuine ribbon input hull H(B), (1),(2) and Young convolution on lifted cells yield
    ||F(U^R)−W^digital_{U,R}F||_{2,B}
       ≤ C [log(2+R)]^{3/2} Σ_{p∈H(B)} r_p² .                 (3)
Here W^digital is true transported uniform translated curvature average, actual paths as above. Extend only scalar positive r² by zero for the purpose of this local convolution estimate when its full read hull H included; never replace raw field outside. For selected periods with genuine radius lift no winding multiplicity issue; otherwise retain actual cover incidence.

A sharper pointwise bound uses actual local cap δ, local energy E. Split K_R convolution at real D≥1: near contribution≤C δ² D², far≤C E D^-2. Choose D≈E^1/4 δ^-1/2 (or D≥1, truncate at real hull). Then
    |F(U^R)_p−W^digital F_p| ≤ C log(2+R) (δ²+δ√E).
Also true raw uniform box mean satisfies |W^digital F_p|≤C R^-2 √E by Cauchy and unitarity, with E local complete true translated face roster. Thus actual smoothed field has pointwise cap (using actual already small branch from ae130)
    r(U^R)_p ≤ C[R^-2 √E + log(2+R)(δ²+δ√E)].               (4)
For polynomial R and inverse-power δ this is small; no claim improved O(R^-2) if δ≫R^-2.

Consequences: (3) gives o(√E) relative local curvature error on genuine tiny-action patches with E log^3(2+R)→0, and true (4) cap for bounded energy. On a full charged core E=O(1) fixed, (3) may be large and does not give near-sharp metric/raw smoothing energy, even when δ→0; nonabelian covariance not paid by link closeness. No inference arbitrary large scale smoothing decreases action or coherent rank volume. Actual normalized mean/index preservation ae130 remains correct independently. No charge probability or score.
