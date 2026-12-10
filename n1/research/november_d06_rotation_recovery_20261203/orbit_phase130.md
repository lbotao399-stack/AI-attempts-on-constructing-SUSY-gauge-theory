# R130: exact actual electric-orbit phase registers, and the missing directional momentum information

D06 Issue #300 / evidence PR #303, Renko6626, native Dot root mathematics (no Codex). Input `b835013528a4142b43483464586e2182f50dd30b`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`; original strict-inner-subpole Wilson–Majorana, all-AP, even N, beta=4 log N, V=N³, genuine normalized neutral midpoint X. Selected physical mass, then ordinary average of the separate statements if required. No new regulator, score, G, or full D06. This is a precise physical phase-information reformulation and a necessary quantitative target in the uncharged translation sector, NOT the missing moment estimate.

Use `transverse127.md` 7fcbf84750065b04351366451efb5d6a6115f372 §§1–3 (parity, actual translations, screw D_m), `screw_density128.md` cfd2e8ce1e784267a3c4863f756fe414720a9cb5 (real magnitude distribution), `dense_annulus129.md` 7c0ccf958c34e7de3eb66174c03c8835722dbfbc (actual translation-magnitude separation), `dense_annulus_review129.md` 00e6d380fc0f55c280e60324b38f2583bfd820ed (even parity qualification), and R130 independent `dense_orbit130.md` 2387c8c7e780e60bf45b1422bd8e43468b46aecf §§1–4 (adjoint concentration and orbit pinching). Keep all true Fock and angular multiplicities. The two pictures concern (a) huge coherence across distinct magnitude orbits, (b) much smaller but physically decisive reduced translation phase within each orbit. Never confuse the latter with total spin or with angular-index coherence.

## 1. A genuine conditional phase register, not a surrogate state

Let rho=X^N/Z, Pi+ physical even Fock projection and P the translation-invariant magnitude roster event from R129: every nonzero shift has different magnitude labels at more than V/2 links of each direction. Its missed Born probability is at most exp(-cV). Pi+ misses sp=O(exp(-c beta²)). They commute with the actual translation U_g and with each other. On even states U_i^N=1; on odd states this would be false. Define the normalized postselected state

    rho_* = P Pi+ rho Pi+ P / w,   w=Tr rho P Pi+ =1-O(exp(-cV))-sp.

For any real bounded translation observable B=b(U), [B,P Pi+]=0, so the difference of its normalized expectation between rho_* and rho is at most 2||B|| (1-w); no trace-distance claim for noncommuting source observables. In particular all fixed D_m and the full momentum probability vector (in total variation after removing odd) are preserved up to sp. Rho_* commutes with U_g, although P need not commute with X.

Write E_s for the true magnitude projector on each entire roster, and for a translation orbit O the sum E_O. On P all orbits are regular under G=(Z/N)^3. Choose one representative s0(O). Identify the actual even neutral Hilbert space restricted to E_O P with

    H_O = ell²(G) tensor H_s0,     |g> tensor v -> U_g v.

Different s give orthogonal subspaces; U_g is an actual unitary including signed AP spatial transport, and on even states the group law is honest. Thus the isometry is onto, and U_d acts as the regular shift tensor identity. No multiplicity-one assumption is made; H_s0 includes Gauss, all angular electric degrees, and Fock. Each H_s0 is finite dimensional since the full finite roster is fixed. Orbit sets countable. First pinch rho_* by E_O, writing w_O=Tr rho_* E_O and omega_O=E_O rho_* E_O/w_O for positive probabilities only. This pinching preserves every b(U). In the above coordinates omega_O commutes with the regular shifts, hence Fourier diagonal:

    omega_O = sum_k p_O(k) |k><k| tensor sigma_(O,k),

with normalized positive density matrices sigma on the full internal spaces for positive p. This is exact even if rho has arbitrarily large interorbit coherence before pinching. Trace internal indices and other two regular coordinates to obtain the direction-tau finite density matrix R_O^tau; in the directional Fourier basis its probabilities are p_O^tau(l)=sum_(k:k_tau=l) p_O(k). The aggregate R^tau=sum_O w_O R_O^tau is an honest N by N density matrix, translation invariant on the regular coordinate. A different orbit representative conjugates by a regular shift and some internal unitary, so its traced R_O^tau is unchanged. The aggregate probability mu_tau(l)=sum_O w_O p_O^tau(l) is the actual even selected momentum marginal, NOT a measured electric-magnitude law. In particular

    D_m(rho) = sum_(l=0..N-1) mu_tau(l)(1-cos(2pi l/N))^m + sp.    (1)

Here any physical odd-tail cost is at most 2^m (1-w) times an absolute constant, since a fixed m is bounded. R127 nonnegative screw approximations and any future real moment estimates pass through this register with just that error; no independent momentum laws at different clocks are joined.

## 2. Which coherence is relevant? Exact nested pinching and the angular tag

Denote full magnitude pinching by D_s and orbit pinching by D_O. In the representation of §1, magnitude pinching removes off-diagonal position g blocks. Each position diagonal of omega_O is V^{-1} sum_k p_O(k) sigma_(O,k)=V^{-1} barsigma_O. Therefore

    D_s(omega_O) = (I_G/V) tensor barsigma_O.

Finite-dimensional entropy calculation gives (zero probabilities ignored)

    D(omega_O || D_s omega_O)
      = log V - H(p_O) + chi_O,
    chi_O = S(barsigma_O)-sum_k p_O(k) S(sigma_(O,k)).             (2)

The classical-quantum mutual information chi belongs to [0,H(p_O)]: concavity supplies the lower bound; the upper follows, e.g., sigma_bar >= p(k) sigma_k and operator monotonicity of log, giving p(k) D(sigma_k||barsigma)<=p(k) log(1/p(k)). Hence the ENTIRE extra coherence between translated copies of the same roster orbit is between 0 and log V, with its reduced shift-register coherence log V-H(p_O) potentially much smaller than (2) if internal angular states encode k. The actual conditional directional register has D(R_O^tau||I/N)=log N-H(p_O^tau). Convexity of relative entropy, equivalently entropy concavity on the observed marginals, gives

    D(R^tau||I/N)=log N-H(mu_tau)
       <= sum_O w_O [log N-H(p_O^tau)] <= log N.                    (3)

Thus direction-tau phase coherence can cost only O(log N), even though the R130 actual adjoint curvature theorem forces (1-o(1)) V log beta interorbit coherence. This holds also for rho_*: the stricter dense-orbit accepted roster projection P0 (upper-count AND separation) satisfies P0<=P, and the true effect T=P0 Q P0 commutes with Pi+ (Q is gauge multiplication). Thus the selected effect expectation is >=(Tr rho T-(1-w))/w, and the same orbit-diagonal comparison bound q applies. The selected loss is still sp, not a loss of physical normalization. For any state with finite entropies, the exact entropy chain of nested pinching is

    D(rho_*||D_s rho_*) = D(rho_*||D_O rho_*) + sum_O w_O D(omega_O||D_s omega_O).

This follows by subtracting the respective von Neumann entropies: D(r||pinch r)=S(pinch r)-S(r) because log(pinch r) is block diagonal. At fixed finite N the thermal midpoint state has finite entropy by positive spectral comparison X <= C_N K and Tr K^t finite for t>0 (factorial Bessel tail, finite Fock). The dephased entropy is finite as well: R128 total B=sum n_e has finite mean from its dyadic tail, so the classical roster entropy is bounded by comparison to product geometric references, and each roster-space log dimension <=6V log 2+2 sum_e log(n_e+1). Projection and normalization retain finite B mean; pinched entropy is bounded by the same roster classical+dimension budget. Entropy of rho_* is bounded by its full magnitude pinch entropy; alternatively finite truncation and the uniform finite orbit correction prove the stated difference without any subtraction of infinities. Formula (2) and the ensuing uniform <=log V hold for any regular selected state even without this extra entropy justification.

## 3. Physical rate imposes directional phase entropy, and a weighted exact criterion

Let mu=mu_tau above. Use shortest integer representative l in [-N/2,N/2) and |l| its absolute circular distance to zero. For |l|<=N/2 the elementary sine estimates give

     8 |l|²/N² <= 1-cos(2pi l/N) <= 2pi² |l|²/N².                 (4)

Writing M=E_mu |l|^(2m) and D*=D_m(rho_*) (even), we have 8^m M/N^(2m)<=D* <=(2pi²)^m M/N^(2m). A variational entropy bound: for s=max(1, M^(1/(2m))) choose reference pi_s(l)=Z_s^{-1} exp(-|l|/s) on these representatives. Its partition sum <=1+2/(exp(1/s)-1)<=1+2s<=3s; Holder gives E|l|<=s. Nonnegative classical relative entropy yields

     H(mu) <= 1+log 3 + (1/(2m))log(max(1,M)).                    (5)

Combining actual rate (1),(4),(5), a sufficient screw target D_2=O(poly(beta)N^-4) in R127 necessarily forces H(mu_tau)=O(log(2+beta)), or

     D(R^tau || I/N) >= log N-O(log(2+beta)).                     (6)

Conversely (5) can be read as a lower bound on the true moment if the actual directional momentum entropy is large; precisely M>=exp(2m(H(mu)-1-log 3)) whenever H(mu)>1+log 3. This is a genuine necessary constraint on the full original phase register, not on the already proven electric-roster entropy. No estimate of H(mu_tau) is claimed. High coherence by itself does NOT imply the target; a moment-location constraint is essential. For that purpose, let q_s on the same N-point group have weights proportional to exp(-|l|^(2m)/s^(2m)), s>=1 (finite positive reference, hence D always defined). Direct expansion in the Fourier basis gives the exact identity

     D(R^tau || FourierDiag(q_s)) = -H(mu) + log Z_s + M/s^(2m).    (7)

With s any fixed positive power of (2+beta), a bound on this **actual reduced phase relative entropy** by poly(beta) is equivalent, allowing different polynomial exponents, to D_m(rho)=O(poly(beta)N^-2m), because log Z_s<=log N, H<=log N=beta/4 and the selected-tail errors are sp. Use (7) only as a criterion; it is not obtained from generic quantum pinching bounds or from the actual R130 interorbit entropy. Example even N with probability 1/2 at momentum 0 and 1/2 at N/2: every screw character equals (1+(-1)^d)/2>=0, H=log 2, reduced phase coherence log N-log2, but D*=2^(m-1), violating every shrinking moment target. This exact Fourier/register example, implementable on any free even orbit with a fixed internal density, is NOT an actual Gibbs counterexample. It shows why proving mere near-maximal intraorbit entropy coherence would still be insufficient. The target is weighted alignment to the low-total-momentum phase, not simply its coherent magnitude or a large classical orbit entropy. No new G or physical closure.

## Validation scope

The finite Lean confirms the entropy-moment arithmetic, exact thermal residual comparison for bounded commuting tests, and block phase/half-N moment algebra. The exact script uses prior source SHA pins, actual periodic spatial roster orbit geometry, and noncommuting finite angular density blocks to verify the Fourier, pinching, trace and rephasing identities (including maximum-entropy angular tags). All analytic Hilbert/Gauss and entropy assertions are the argument above using the actual source, not a Lean end-to-end continuum theorem.

**Author replay:** strict Lean 4.36 / mathlib at -t0 -DwarningAsError=true passed six declarations, standard axioms only or fewer. Exact Python -I -B passed five immutable pins, 2,112 exact noncommuting angular/regular Fourier checks, 288 real spatial shift/AP geometry checks and 1,188 nonnegative screw antipode guards. Reviewed independently before integration.
