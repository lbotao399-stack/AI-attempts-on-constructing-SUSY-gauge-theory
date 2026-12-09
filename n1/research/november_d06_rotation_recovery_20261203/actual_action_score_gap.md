# R93. Fully conditioned six-plaquette Langevin score covariance for actual Wilson–Majorana compression

D06 Issue #300 / PR #303, Wilson–Majorana, human operator Renko6626, native Dot Astra score lane. Research note relative to PR head `761f6f87a74ded415d480d4c0870606ce7372f6e`; no Codex. Input: [actual_action_pressure_floor.md](actual_action_pressure_floor.md) blob `9d077dea4289be49fcca78e4c6698649c8f50e8a` §§1–2, especially (9)–(14); [actual_action_pressure_channel.md](actual_action_pressure_channel.md) blob `a78db3930d00255b0919f27177d4a6ac2633613a` (site dictionary); [actual_rooted_green_comparison.md](actual_rooted_green_comparison.md) blob `55194eedbca562472f73a3b4018121023c26d23e` (site variance, not needed to prove the six-dimensional gap). For all-field/comparison details, use the good-event and compressed two-jet conventions of the floor proof, including its native PR53 pin `548321c0d44bf166c895ad11d69bf25978425a54`. No new hypothesis on physical transfer, mass tuning or positivity of the unlifted signed measure. All constants below are uniform for the R92 strictly interior parameter rectangle, before choosing a mass/stiffness or parameter averaging.

## Statement

On the same finite torus (N large, V=N^4), let mu be the R78 actual positive finite-range all-AP compression, E the elementary fundamental Wilson action, c_p=Tr(U_p)/2, I_p=1-c_p, and L=Delta+grad(-beta E+F_r).grad with R92's left generator T_a=-i sigma_a/2. For each site x and positive plane i=(mu,nu) with mu<nu let S_i(x)=L I_(x,i); these are six mean-zero observables of the actual law, not six transfer excitations. Their 6-by-6 Hermitian covariance symbol G uses the unnormalized Fourier transform of the covariance, equivalently the Gram of V^-1/2-normalized Fourier modes (choose the adjoint convention consistently). Then for every periodic lattice momentum k and every allowed parameter, for N sufficiently large,
```
                         c Id_6 <= G(k) <= C Id_6.                    (1)
```
Its real-space range is O(r), r=O(beta^2 log beta): Haar integration by parts expresses Cov(L I_p,L I_q)=-mu<grad I_p,grad L I_q>. The drift near q reads only O(r)-nearby link variables. This is locality of a score covariance; generic locally measurable observables need not have finite-range covariance. Centering is exact, mu L=0.

## Proof: a positive Hessian square survives the actual drift

Fix k and v in C^6; set w_(x,i)=exp(ik.x)v_i and A=sum_p w_p I_p. Apply integrated weighted Bochner separately to Re A, Im A and add:
```
 V v*G(k)v = mu|L A|^2 =
 sum_(B in {Re A,Im A}) mu[||Hess B||_HS^2 +
                 (Ric+beta Hess E-Hess F_r)(grad B,grad B)].           (2)
```
Equivalently use the conjugate test if covariance convention is reversed. All subsequent quadratic estimates are homogeneous in ||v||^2. Work first with one real component B; xi=grad B is real, frozen at the field for directional Hessians. R92 (9)–(11) and the R84 fixed integer plaquette moments imply
```
 |xi_e|^2 <= C ||v||^2 sum_(p incident to e) I_p ,
 mu |xi_e|^(2j) <= C_j ||v||^(2j) beta^(-j)       (j=1,2,4),        (3)
```
uniformly in k. Finite incidence gives ||Hess B||_HS^2 <= C V ||v||^2; Ric is nonnegative and O(1) in operator norm for the product bi-invariant metric. The absolute Wilson Hessian bound C times sum_e |xi_e|^2 gives the required O(V||v||^2) upper cost after multiplying by beta.

**Fermion drift costs o(V), not merely O(V).** On the common native good event Gamma, the R92 frozen jet formula is 1/2 Re Tr(H D''-H D' H D')+sp, where H is the actual good inverse, equal there to the gapped lift. R92 (12)–(13) bound the first trace by C sum_e |xi_e|^2 and the absolute second trace by C sum_e |xi_e|^2 h_e, with h_e the sum of the endpoint diagonals tr(P_x H†H P_x). From native B3 and the c/beta lift gap on Gamma, dyadic summation gives V^-1 Tr(H†H)<=C(log(2+beta)+beta^2/V) and V^-1 Tr((H†H)^2)<=C(beta^2+beta^4/V). Indeed above c/beta each dyadic singular shell ending at O(1) costs O(1+s^-2/V) for the former and O(s^-2+s^-4/V) for the latter. Fixed rank and incidence therefore give the same first and second moment bounds on the normalized edge counting measure crossed with mu, reading h only on Gamma and zero elsewhere. Thus
```
 ||1_Gamma h_e||_(4/3) <= ||1_Gamma h_e||_1^(1/2) ||1_Gamma h_e||_2^(1/2)
                       <= C beta^(1/2) sqrt(log(2+beta)).
```
Here beta is comparable to log N; finite-volume corrections are absorbed. By (3) || |xi_e|^2 ||_4 <= C||v||^2/beta in the same product measure. Hoelder gives an absolute bound C V ||v||^2 beta^-1/2 sqrt(log(2+beta)) on the quadratic trace. The first trace costs C V ||v||^2/beta. The good mixed-jet errors and complement cost sp times ||v||^2: per normalized v use bounded tangents, O(V^2) contractions and the same all-field polynomial bound on the compressed two-link jets and superpolynomial exceptional probability as R92 (12); never take an unlifted inverse on the complement. Consequently the entire absolute expected fermion Hessian cost is o(V)||v||^2.

**Wilson drift is bounded below by -o(V).** For one plaquette along the frozen product geodesic, transport the four signed left Lie tangents to the base by successive unitary conjugations (including inverse-link conversions). The plaquette evolves as (prod_j exp(t eta_j))U_p with |eta_j|=|xi_(e_j)|. Its second derivative at zero has coefficient (sum_j eta_j)^2+sum_(j<l)[eta_j,eta_l]. With the chosen SU(2) scale the square is -|sum eta_j|^2 Id/4. The commutators are traceless; ||U_p-c_p Id||=sqrt(1-c_p^2)<=sqrt(2 I_p), and their total norm is bounded by C sum_j |eta_j|^2. Hence
```
 Hess I_p(xi,xi) = (c_p/4)|sum_j eta_j|^2 + err_p,
 |err_p| <= C sqrt(I_p) sum_(e in p)|xi_e|^2.
```
For c_p<0 the first term is also bounded below by minus the displayed error scale (I_p>1); otherwise it is nonnegative. Expectation, Cauchy-Schwarz, mu I_p=O(1/beta) and (3) at j=2 show beta mu Hess E(xi,xi)>=-C V ||v||^2 beta^-1/2. This is applied only in these observable-gradient directions in expectation, not as fieldwise convexity of the interacting gauge action.

**Positive mixed-link square for every plane, even when k or plane weights cancel the link diagonal.** For p=(x,mu,nu) use e=(x,+mu), f=(x,+nu). They share exactly that plaquette for N>2. In identical color direction a, e and f belong to distinct product factors, so the covariant mixed Hessian equals the ordinary commuting mixed derivative. Orient the based plaquette to leave x along e and enter x along f inverse: it transforms as exp(tT_a) U_p exp(-sT_a). Differentiating its deficit gives Hess I_p(e_a,f_a)=-c_p/4 since T_a^2=-Id/4. This holds at every field, regardless of the plaquette axis in color. No other plaquette contributes to this entry. Different p give distinct ordered link pairs and each of the three colors is an orthonormal Hessian entry. Keeping just these entries, and adding Re and Im, gives pointwise
```
 sum_B ||Hess B||_HS^2 >= (3/16) sum_p |w_p|^2 c_p^2.
```
Since c_p^2=(1-I_p)^2>=1-2I_p, its mean is at least 1-C/beta. The right side thus has mean at least (3/16)(1-C/beta)V||v||^2. The previously bounded two drifts are o(V)||v||^2 from below; Ric>=0. This proves (1), with no momentum, pressure, covariance or stiffness selection. Normalization checks: no sum over a in the single-color mixed entry; each plane has V plaquettes; two real squares sum back to |w|^2.

## Scalar score and scope

The site-centered e_s from R92 averages the cubes and the four parallel faces per plane. There are deterministic finite-stencil multipliers b_i(k) such that L e_s(k)=sum_i b_i(k) S_i(k); b_i(0)=1 for each plane because sum_x e_s(x)=E as a sum of plaquettes, and b_i are uniformly Lipschitz on the lattice torus. Thus (1) implies a uniform upper on the scalar score symbol at every k and a positive lower at every |k|<=k_* for some fixed k_*>0 at all strict parameters. Do not infer a scalar score lower at possible high-frequency zeros of this averaging stencil. Equation (1) says more for the six *unaveraged* scores: their covariance matrix is uniformly invertible across the Brillouin zone. It neither identifies the semigroup of L with the physical transfer nor proves any gap of either generator; it describes conditioning of a six-component Gram matrix.

For the actual full centered mass mark Q, integration by parts makes Cov(Q,L I_p) finite-range O(r). The exact Hilbert projection onto the translates of all six scores therefore has a controlled nearly local kernel by applying a polynomial inverse to the matrix Gram; see the independent joint projection derivation. All physical correlations orthogonal to this linear score dictionary, including intermediate transfer weight and remaining angular covariance, remain unrestricted by (1). This is an actual auxiliary-score contact reduction, not a D06 closure, a new G, or a counterexample.
