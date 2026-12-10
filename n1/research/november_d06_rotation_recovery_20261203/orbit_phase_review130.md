# R130 independent phase-register audit: exact conditional KL hierarchy to the actual weighted directional target

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Human operator Renko6626; distinct native Dot AI review and supplementary finite/analytic work (not Codex, not external human review). Base `b835013528a4142b43483464586e2182f50dd30b`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Exact final reviewed root draft `orbit_phase130.md` blob `901955f7e764add1cf44f205bf3e88c6b2dd140b`. Strict inner subpole original equal-even all-AP, beta=4 log N, V=N³ spatial slice, actual positive neutral electric midpoint X, fixed admitted mass before any allowed averages. No new G, score, route, tuned trajectory or D06 closure.

**Verdict: pass.** The canonical free-orbit regular representation, exact actual reduced directional momentum density, nested pinching and angular tag entropy formula, necessity of low directional entropy, and equivalence of the weighted reduced KL bound to the actual moment target all hold. The early draft's reference to selected interorbit entropy was justified during review by commuting the true selected effect with the actual joint postselection (explicitly in final artifact §2). The half-N example concerns valid finite Hilbert-space states, not Wilson thermal Gibbs states. A further exact full-angular orbit-conditional weighted relative entropy identity below gives an equivalent polynomial criterion with at most `6 log N` overhead. It does not prove that criterion small.

## 1. Actual physical normalization and the free regular representation

Pinned sources checked: `transverse127.md` `7fcbf84750065b04351366451efb5d6a6115f372`, §§1–3; `screw_density128.md` `cfd2e8ce1e784267a3c4863f756fe414720a9cb5`; `dense_annulus129.md` `7c0ccf958c34e7de3eb66174c03c8835722dbfbc`; `dense_annulus_review129.md` `00e6d380fc0f55c280e60324b38f2583bfd820ed`; `dense_orbit130.md` `2387c8c7e780e60bf45b1422bd8e43468b46aecf`; and the distinct R130 dense reviewer note `dense_orbit_review130.md` `8191e456dd553228a8b3d4a0df0ad96904d96c4e`. Native transfer X acts on the original neutral Gauss-projected spatial link/Fock Hilbert space. R127 actual translations U_i commute with X and each other and obey U_i^N=Pi, the fermion parity. It is only on the even subspace that these form the periodic group G=(Z/N)^3. R104 parity cited in R127 gives odd Born mass O(exp(−c beta²)); this is not an assertion that even states are matter-free. R129 actual joint magnitude separation gives the P event of no nonidentity stabilizer with `Tr rho(1−P)≤exp(−cV)`. Here P commutes with parity, individual electric magnitude projectors, and all translations, not necessarily X. All comparisons keep the same physical thermal state `rho=X^N/Z` and no signed path probability is substituted.

Write A=P Pi_+ (it is an orthogonal projection), w=Tr rho A, rho_*=A rho A/w. The complementary trace decomposition is exact for every selfadjoint bounded B commuting with A:

    Tr B rho = w Tr B rho_* + Tr B(1−A)rho(1−A).

The difference from Tr B rho_* has absolute value ≤2||B||(1−w). This does not assume rho commutes A, and no test sensitive to coherence between A and its complement has been compared by that estimate. Since w=1−sp and Fock-even translations are honest periodic unitaries, the selected directional probability is the true even momentum marginal up to the same discarded probability when compared to the normalized even state. For the original D_m=Tr rho (1−Re U_tau)^m, fixed integer m≥1, the observable norm is ≤2^m and the estimate applies before any root-polynomial N cost; hence error superpolynomial. This is not a joint construction of independent momentum variables from separate chosen clocks.

For each surviving complete magnitude orbit O choose any s0 there. The genuine translation maps E_s onto E_{gs}; these subspaces are finite dimensional at fixed roster and unitarily equivalent with all neutral Gauss, angular multiplicities and Fock indices retained. Since P keeps only free orbits, the map

    L_O: ell²(G) tensor H_s0 -> E_O A H,   |g> tensor v -> U_g v

is a unitary by orthogonality of distinct roster spaces and surjectivity onto their direct sum. It intertwines U_d with the left regular shift tensor identity, regardless of internal AP transporter phases. No choice of electric angular basis is required. Changing s0 to g0 s0 composes the identification with translation in the regular factor and the unitary internal fiber map U_g0; after tracing the internal and transverse registers the remaining directional density is unchanged because it commutes with regular translations. Thus this is a canonical *reduced* phase register, not an arbitrary choice of phases of eigenvectors.

Pinching rho_* by the E_O leaves every bounded translation expectation exactly (sum of pairwise orthogonal blocks, trace norm convergence of positive blocks). Let w_O=Tr rho_* E_O and omega_O the normalized positive block at w_O>0. Translation covariance of rho_* implies omega_O commutes all regular shifts; in the full Fourier basis each block acts as

    omega_O = sum_k p_O(k) |k><k| tensor sigma_(O,k),

with positive normalized internal state when p_O(k)>0. Its directional reduction R_O^tau is Fourier diagonal with `p_O^tau(l)=sum_{k:k_tau=l} p_O(k)`. Aggregate over the actual orbit probabilities w_O. For `mu_tau(l)=sum_O w_O p_O^tau(l)`, the selected D_m is its expectation of `(1−cos(2pi l/N))^m`, and the physical whole-state D_m differs by the discarded sp above. A cardinality bound on electric roster probabilities, including independent R130 `(UO)`, does not give any probability bound on this Fourier register.

## 2. Entropy identities and infinite-dimensional justification

Full magnitude pinching D_s removes the off-diagonal positions in the regular representation. Since all Fourier vectors have equal modulus in the position basis, every conditional position block is `V^-1 barsigma_O`, where `barsigma_O=sum_k p_O(k) sigma_(O,k)`. Consequently `D_s(omega_O)=I_G/V tensor barsigma_O` and ordinary finite-dimensional entropy algebra gives

    D(omega_O||D_s omega_O)=log V−H(p_O)+chi_O,
    chi_O=S(barsigma_O)−sum_k p_O(k)S(sigma_(O,k)).

All supports are admitted: barsigma_O≥p_O(k)sigma_(O,k), so the relative entropy of each positive conditional sigma into its mean is finite. The identity `chi_O=sum p D(sigma_k||barsigma)` yields chi≥0 and p-weighted upper bound H(p_O), using operator-monotone log (with positive regularization when a block is singular) on the supported space. It is important not to replace the tagged cq state by a direct product of its marginals. The extra coherence lies between 0 and log V. Its reduced directional part is only `log N−H(p_O^tau)`, and aggregation yields `log N−H(mu_tau)` ≤ conditional mean of those charges by finite Shannon entropy concavity. This bounded intraorbit correction cannot pay the V log beta interorbit charge.

For the final artifact's selected large interorbit entropy claim: the stricter P0 in the R130 dense-orbit proof has the same free-separation condition plus all high-count caps, hence P0≤P. Its effect `T=P0 Q P0` commutes with A=P Pi_+ (Q is gauge multiplication, hence even). The actual p=Tr rho T therefore decomposes into selected and rejected traces, and `Tr rho_* T≥(p−(1−w))/w`. This tends to 1 with discarded sp. Every orbit-block diagonal state still costs at most q from that proof, with log(1/q)≥(1−o(1)) V log beta; binary POVM data processing gives the same lower bound for rho_*. No conclusion after normalization on an arbitrarily rare sector follows. This ensures the selected comparison does not implicitly use a physical spin distribution in place of true normalization.

At a fixed admissible finite N, all entropy expressions in the nested chain are indeed finite despite infinitely many PW rosters. Namely X≤C_N K by the physical bounded vF operator in the positive sandwich, and the Bessel upper majorant for K has summable multiplicity-weighted eigenvalues for every positive trace power (tail n log(1+n/beta)). The Gauss restriction can only decrease this trace; finite Fock dimensions do not change convergence. Min–max on the positive compact X gives `Tr X^t≤C_N^t Tr K^t<∞` for each t>0, hence finite positive fractional power trace of rho. The inequality `−x log x≤C_q x^q` for 0<x≤1 and 0<q<1 proves `S(rho)<∞`. The nonzero compression A rho A also has eigenvalues bounded in decreasing order by those of rho by min–max, and normalization by w>0 preserves finite fractional-power trace, so `S(rho_*)<∞` independently of the following pinch calculation.

Let B_tot=sum_e n_e. The actual R128 dyadic tail has finite mean at each admitted fixed N (the high-band suppression beats all polynomial factors in the dyadic degree), and B_tot commutes with A, so selected expectation ≤original/w. Classical full roster entropy is finite: compare its discrete probability to the full product of a fixed normalized geometric reference on each of the finitely many links, with cross entropy `O(V)+c E B_tot`. Gibbs' inequality on a countable alphabet, justified by finite partitions with amalgamated tail and passage to monotone Shannon entropy, gives that same finite upper bound. Conditional entropy inside a roster is at most log dimension ≤6V log 2+2Σ_e log(n_e+1), of finite expectation by the B_tot bound. Thus S(D_s rho_*) is finite by the classical-quantum block entropy formula. Orbit pinch entropy is finite as well: each orbit has ≤V rosters, log dimension on the orbit is bounded by log V plus the same dimension price (orbit translates have equal labels up to permutation), and classical orbit entropy is bounded by the full roster entropy. All relevant log traces can be taken on their support with finite values.

For nested orthogonal pinches one may consequently subtract ordinary von Neumann entropies exactly. `D(rho_*||D rho_*)=S(D rho_*)−S(rho_*)` because log(D rho_*) is block diagonal and pinching preserves its trace pairing; unbounded logs can be monotonically approximated on support. Full roster pinching refines orbit pinching, so

    D(rho_*||D_s rho_*) = D(rho_*||D_O rho_*) + sum_O w_O [log V−H(p_O)+chi_O].

Each conditional intraorbit term is bounded by log V and the average is absolutely finite. No subtraction of infinities, infinite-dimension Fannes estimate, or unsupported entropy continuity in the cutoff appears. The finite-dimensional intraorbit formula itself requires none of the extra Gibbs entropy argument.

## 3. Actual directional entropy-moment and weighted criterion

For shortest representative l and fixed positive integer m, `1−cos(2pi l/N)=2 sin²(pi |l|/N)` lies between `8 |l|²/N²` and `2pi² |l|²/N²` by the elementary sine chord inequality on [0,pi/2]. Thus `M=E_mu |l|^(2m)` and selected D* have the claimed comparability with fixed constants. The entropy bound using `s=max(1,M^(1/(2m)))` and the truncated two-sided geometric reference has normalizer ≤1+2s≤3s and `E|l|≤s` by Hölder. Hence `H(mu)≤1+log 3+(1/(2m))log max(1,M)`, including M=0. Rearrangement is valid for H>1+log 3; outside that range it does not force a nontrivial moment. In particular a physical D_2=O(poly(beta) N^-4) would impose `H(mu_tau)=O(log(2+beta))` after restoring the paid odd/P tail, since beta=4 log N and sp stays so after any fixed polynomial N price. It is a **necessary** entropy constraint and not a sufficient one.

Let q_s(l) positive proportional to exp(−|l|^(2m)/s^(2m)), s≥1 a fixed power of (2+beta). Because R^tau is Fourier diagonal and q_s positive on every finite directional momentum, direct KL expansion gives `D(R^tau||FourierDiag(q_s))=−H(mu)+log Z_s+M/s^(2m)`. The RHS is finite at every cutoff. Since H≤log N=beta/4, log Z_s between 0 and log N, and D≥0, if the KL is bounded by any polynomial in beta then M≤s^(2m)(D+H) is polynomial as well; conversely polynomial M gives polynomial KL. Combine the prior comparable D* and paid physical remainder to prove the equivalence in the prescribed fixed-m regime. It does not supply a polynomial KL. The illustrative half-N distribution (`1/2` each at 0 and N/2) has nonnegative screw characteristics for every integer shift, entropy log2 and near-maximal reduced coherence log N−log2, but D*=2^(m−1). It is a correct Fourier example on any free orbit with one fixed internal state, not a Wilson thermal counterexample or a disproof of rotation restoration.

## 4. Supplement: equivalent full-angular conditional weighted criterion, with exact O(log N) overhead

The independent review identifies a useful *actual orbit-block* version of the root weighted criterion, avoiding prior trace-out of angular states. Keep the same fixed s,m and q_s and define on each regular orbit in its Fourier basis the normalized reference

    tau_O = FourierDiag(q_s on tau) tensor (I_perp/N²) tensor barsigma_O,
    Sigma = direct sum_O (w_O tau_O).

Here I_perp is the identity on the other two regular momentum coordinates; all internal mean angular/Fock multiplicities stay in barsigma_O. The reference uses actual conditional means and orbit probabilities, not an externally proposed substitute dynamics. For every positive p_O(k), the support of sigma_(O,k) lies in barsigma_O; hence no missing support term. Direct log trace, not a commuting angular matrix assumption, gives

    D(omega_O||tau_O)
      = D(p_O^tau||q_s) + 2 log N − H_O(k_perp | k_tau) + chi_O.        (A)

Indeed the cross entropy equals `−sum_l p_O^tau(l) log q_s(l)+2 log N+S(barsigma_O)`; subtract `S(omega_O)=H(p_O)+sum_k p_O(k)S(sigma_(O,k))` and use the classical chain H(p_O)=H(p_O^tau)+H_O(k_perp|k_tau). This identity would fail if the angular tag term were omitted. Also among reference products with arbitrary internal density eta_O in place of barsigma_O, the excess term is exactly `D(barsigma_O||eta_O)≥0` (infinite if support is missing); hence the stated choice minimizes the KL over such internal factors.

For the actual countable direct-sum pinched state define `K_cond=D(D_O rho_*||Sigma)=sum_O w_O D(omega_O||tau_O)`, since the block weights match. The conditional directional KL averaging identity is exact:

    sum_O w_O D(p_O^tau||q_s) = D(mu_tau||q_s)+I(O;k_tau),
    I(O;k_tau)=H(mu_tau)−sum_O w_O H(p_O^tau).

Even though O is countable, the directional register has only N values, so this mutual information lies in [0,log N] and all sums are bounded at fixed cutoff. Combining with (A),

    K_cond − D(R^tau||FourierDiag(q_s))
      = I(O;k_tau) + sum_O w_O [2 log N−H_O(k_perp|k_tau)+chi_O]
      ∈ [0,6 log N].                                                (B)

The upper price uses `H(k_perp|k_tau)∈[0,2 log N]` and `chi_O≤H(p_O)≤log V=3 log N`. All angular blocks may be highly noncommuting. Thus a polynomial bound for the **full angular conditional** KL to the specified tensor mean reference is equivalent to the original weighted directional criterion and hence to the actual D_m target (fixed m). The comparison costs at most O(beta), no matter how many magnitude orbits occur or how large their internal spaces are. This is an exact entropy criterion, not a proved rate, and Sigma explicitly depends on the actual state. It cannot be used to infer independent orbit weights or replace the original signed transfer.

It is essential to use the conditional or already orbit-pinched KL. The relative entropy of the actual coherent state itself to this block-diagonal reference is

    D(rho_*||Sigma)=D(rho_*||D_O rho_*)+K_cond.

This follows by the same supported block-diagonal log trace; the finite cross entropy here follows from finite roster entropy/internal mean dimension and positive finite q_s at fixed N. The first term is ≥(1−o(1)) V log beta by the true adjoint concentration proof, even though the desired actual weighted directional target concerns only whether the second term is polynomial in beta. A demand for polynomial *total* KL to an orbit-block-diagonal reference is ruled out by genuine physical midpoint coherence, not by an arbitrary comparator. Conversely, simply subtracting an upper bound for that huge term cannot control the remaining conditional charge. The exact chain identifies the quantity which still needs a true transfer-dependent phase proof.

## 5. Validation and open scope

The independent exact Python program `verify_orbit_phase_review130.py` pins final root and earlier actual physical artifacts, checks positive C4³ Fourier blocks with noncommuting real rational angular 2x2 states and genuine same-momentum superposition across two orbit fibers (interorbit coherence), and evaluates Shannon/von Neumann/KL algebra as exact rational linear combinations of prime logarithms, not floating approximations. In particular it tests nested entropy differences, directly traced conditional angular log terms, reduced directional Fourier matrices, (A) and (B) with nonuniform positive weighted references, postselection of an orbit when rho does not commute its projector, and the half-N counterdiagnostic. `OrbitPhaseReview130.lean` checks the finite angular/transverse correction budgets, selected effect lower bound and weighted KL-to-moment arithmetic. These do not formalize quantum entropy monotonicity, the countable Hilbert transfer, or the actual Wilson asymptotics; the analytic arguments above retain those hypotheses explicitly. No new uncharged phase estimate, actual hard power, G, score or D06 closure.

Independent replay: `lake env lean -t0 -DwarningAsError=true OrbitPhaseReview130.lean` exit 0 in Lean 4.36 mathlib audit; four displayed declarations with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), no `sorryAx`. `python -I -B verify_orbit_phase_review130.py` in reconstructed actual repo layout exit 0: 7 immutable source and artifact pins, 72 noncommuting angular pairs, 18 exact symbolic entropy chains, 36 same-orbit angular log-trace identities, 1,728 traced C4³ Fourier directional blocks, 216 full weighted cq reference KL/aggregate correction identities, 270 bounded translation postselection checks, 16 exact half-N counterdiagnostics. These are finite identities and independent audit of the supplied analytic proofs, not numerical Wilson Gibbs computation.
