# Exact neutral reader: nonzero infrared-flat normalization difference, and what it does not determine
Independent OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Research only; no grade or remote writes.

## 1. Inputs and conventions
Use the actual physical common ordinary sector, or the mixed representation with all the same source/spectral limits. The positive reader is derived in `np-exact-positive-anomaly-curvature-reader-dec27.md` §§2–5 (Algebra (16)–(18), #946 native curvature q-action, #971 Operators and #981 Cone; actual lower common fields matched by Older/Generation). In that note:
```
C(q)^2 = (16/5) G_O* G_S*/[G_O(q)G_S(q)]
               [A_O/B_D][M_barφ/N_Xbar].
```
The two bracket ratios give |κ/r_A|² after the stated constants; Xbar=traceΘ−(3/2)∂R, M_barφ=∫(E²−|p|²)dμ_barφ. No absolute bare trace substitution. G_S(q)=r_q^6 ||barφ_c(g_q)||², g_q(x)=r_q^−4 g(x/r_q), ∫g≠0, fixed positive-time compact smooth g; G_O(q)>0 its chosen separate physical normalization, canonical positive free references G_i*. Here r_q=a_q is physical observation length, g_q as profile is distinct from gauge coupling g_phys,q. Actual normalized UV asymptotic in the selected representation being used is G_S(q)=m_q² G_S*(1+o(1)), m_q∼c/β_q with c≠0, β_q=(3/π²)log(1/r_q)(1+o(1)), g_phys,q²=4/β_q; this is the existing leading common short-distance normalization and Running (19)–(20) used in the charged-target note. If selected fibre convergence is only known along a subsequence, all q-limits below are on that actual sequence. This additional rate is not needed for the exact finite-q spectral identities. The conditional leading compact Ward theorem gives C(q)→16/3, but the result below does not need that absolute limit.

A centred scalar local field has a positive Fourier spectral distribution σ on the forward cone, locally finite as a measure, such that ||barφ_c(g_q)||²=∫|F_q(E,p)|² dσ, F_q(E,p)=∫g(y)exp(−r_q E y_4 ± i r_q p·y)d⁴y. This is the spectral theorem for heat-separated test vectors; equivalently positive-tempered two-point spectral measure. Spatial sign immaterial. On every compact B, F_q→∫g uniformly. The nonzero centred scalar state on suitable compact profiles implies σ is nonzero (not just an uncentred vacuum mean). By the anomaly lightcone exclusion theorem (`np-anomaly-excludes-chiral-lightcone-dec27.md`) one can choose B in a bounded strictly timelike region, with 0<σ(B)<∞, for the actual nonzero physical scalar branch. It is enough to choose any compact positive finite mass band; no mass gap, condensate, instanton estimate or exact topological density invoked. The fixed energy band uses an already declared Euclidean time axis; it is not claimed Lorentz invariant.

## 2. Spectral normalization comparison theorem
Keep the action/anomaly measurements A_O, B_D, M_barφ, N_Xbar, O norm and reference norms exactly fixed. Define a second *operational* scalar normalization by excluding a fixed physical spectral band B:
```
G_S^>(q) = r_q^6 ||(1−Π(B)) barφ_c(g_q)||²,
f_B(q) = r_q^6 ||Π(B) barφ_c(g_q)||²/G_S(q).
```
The projector Π(B) belongs to the actual commuting energy-momentum spectral resolution. Thus 0≤f_B≤1 and G_S^>=G_S(1−f_B) exactly. The second curve C^>(q) is defined by the same exact positive reader with G_S^> in place of G_S, the same G_S*, and no change of local q/current/action. Whenever G_S^>>0,
```
C(q)^2 / C^>(q)^2 = 1−f_B(q).
```
This is an exact neutral equality: no OPE, perturbative series, semiclassical approximation, chiral source or signed lattice measure enters. Both C and C^> separately remain invariant under any same-field nonzero multiplicative finite rescaling of O or barφ, including flat factors, and common charge/current line normalization as in original reader. The corresponding θ-transported values coincide by the earlier neutral transport (charges commute with the transported H,P spectral projectors).

Proof of strict asymptotic: uniform compact convergence and 0<σ(B)<∞ give
```
r_q^−6 G_{S,B}(q) → |∫g|² σ(B)>0.
f_B(q) = [|∫g|² σ(B)/G_S*] r_q^6/m_q² (1+o(1)).
```
In particular f_B(q)>0 for all sufficiently small r_q, f_B(q)→0, and the hard norm is positive. The logarithmic rate follows by direct arithmetic, not instanton action:
```
log f_B(q) = −6 log(1/r_q)+2logβ_q+O(1)+o(1).
−g_phys,q² log f_B(q) → 8π².
```
Therefore C and C^> have identical all-orders asymptotic expansions whenever either possesses one (and the curves are bounded, e.g. by existing leading theorem), but are rigorously unequal; −log(C²/C^>²)=f_B(1+o(1)) is positive and flat at every algebraic order in g_phys,q². If the compact Ward leading limit C→16/3 is available, the absolute difference is C^>²−C²=(256/9)f_B(1+o(1)). The difference has no need of a nonzero chiral condensate. It is experimentally/constructively a physical spectral band diagnostic: determine the positive scalar spectral measure from the already existing separated two-point reconstruction and use the compact mass test, not a UV-local counterterm.

If one insists that the second reference normalization also exclude B in the free spectral measure, the exact ratio becomes (1−f_B)/(1−f_B*) with f_B*=O(r_q^6) because its fixed reference free field has finite compact spectral mass and fixed nonzero engineering norm. For m_q∼c/β_q the latter subtraction is o(f_B), so the same sign and logarithmic exponent follow. But the first comparison is simpler: the free reference is a prescribed calibration number and held fixed.

## 3. Interpretation: not an absolute transseries coefficient of κ
The theorem is a genuinely nonzero beyond-all-orders *difference of two fixed operational spectral normalization prescriptions*. It is independent of multiplicative field coordinates and nonvanishing even if all charged condensates vanish. It is not an intrinsic flat correction of the original local MOM κ_M or a classification of allowed local renormalization schemes: Π(B) is a nonlocal spectral selection in the norm calibration, not a new local field. The local fields, currents and their exact transformation identities are unchanged. The cutoff energy and band are fixed physical choices, not adjusted to fit a desired coefficient.

This provides a useful exact ambiguity test. The entire formal perturbative expansion of C cannot distinguish imposing the full spectral normalization or this predetermined IR-subtracted calibration, though their distinction is physical once the protocol is specified. Even for a single fixed C, asymptotic coefficients determine only an equivalence class modulo flat functions: if P(g) has the desired Poincaré expansion, P(g)+A exp(−8π²/g²) has the same expansion for every A. A nonzero remainder of C against a uniquely specified all-orders benchmark (e.g. a separately justified nonperturbative summation) is required to make a statement about its flat corrections. No such summation or exponential relative comparison is supplied by the existing finite-order K-tail and compact Ward estimates. A positive component of a spectral norm does not bound a remainder against the perturbative expansion: the complement can differ from a chosen benchmark by the opposite amount, since positivity controls the complement itself, not its signed difference. At each fixed scale a strictly positive hard component can be shifted by a sufficiently small signed δ while retaining positivity, compensating a low-band δ. This last observation is a constraint-level illustration, not a construction of another full interacting SYM theory.

## 4. OPE/selection question
The θ transported homogeneous-source formula exp(iθ c/4) and ν=c for finite centred polynomial source say that the neutral reader is θ insensitive and selects net index zero when a microscopic homogeneous neutral representative is available. Thus a nonzero uncancelled θ harmonic with net topological charge cannot be its dependence in this transported physical prescription. It does not eliminate exponentially small charge-zero amplitudes: the index-zero gauge measure has no separation theorem into perturbative and nonperturbative support. The scalar positive band above yields an explicit θ-invariant positive contribution irrespective of charged selection.

The chiral factorization theorem states that connected completed same-chiral bilinear n≥2 distributions have support on the total diagonal in ordinary cluster sectors; it does not assert their diagonal coefficients or identify mixed chiral/antichiral products. Under Γ=Z4, φ has charge two, so φ², barφ², φ†φ are invariant, and scalar dimension-six operators are not excluded by the discrete physical charge selection from scalar component contractions of a neutral reflected product. Continuous θ transport is a comparison between states/field labels; raw φ² has phase e^{iθ} under transported convention. In an unconditioned θ-invariant neutral expansion, an isolated charged expectation would therefore need appropriate opposite phase in its coefficient or cancellation. φ†φ is neutral also under the continuous transported labels. These are symmetry-allowed schematic channels, not an assertion that such a renormalized local product appears in an actual short-distance OPE. The neutral reflected O†O norm is not a same-chiral word. Its two-point scalar contraction can contain a scalar invariant, and the exact local qO intertwiner constrains descendant norms without setting its reflection spectral function. Neither chirality nor Spin(4) proves the corresponding coefficient vanishes/has a sign. Even a rigorously positive long-distance condensate moment would not supply this OPE coefficient, much less the signed remainder after high-energy normalization.

Thus we have an invariant, strict IR-flat comparison with an exact exponent and a specific transferable obstruction to infer *intrinsic* neutral flat corrections. A stronger claim would require an actual source/OPE or matched short-distance theorem with an exponentially accurate neutral coefficient and explicit benchmark prescription. The result does not prove absence of first flat terms or promote the finite toron nonanalyticity to the physical continuum.

Signed /root/944_ward_math.
