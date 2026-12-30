# Fixed-box absolute coefficient to selected volume: K-tail bypass

Conditional research theorem. This isolates transfer of the absolute leading κ coefficient from the still-audited **local fixed-box η supplier**, without a new weighted filled-torus construction for arbitrary auxiliary derivative labels.

Immutable sources:
- Trace-action (#880) 284a9a4bed0cebab61dec2d7a4937ac08386d964, §§1–3, Eq(2),(18),(19), and fixed-box import table.
- Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1, Lemma1(2), Theorem1(3), §6 (14)–(17),(20).
- Algebra 5d6e73239bb2937d3225e85794f27910c7446791, Lemma2, Theorem2(18), Theorem4(33).
- Current phase 74ff4c73469dbef9ecc1b11e5e54a8da1c763000, §§4–5 especially (7)–(9).
- Physical charges 3748d6370edb846beba2f360eb611057151418b2, §2 Remarks 2,3,5, and normalized flux a.
- Selection (#981) c47c278f5e4a4b6394f08b686e5bd419a4420732, §§1–2; Energy d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a §1 and (15),(23); Older 9619a59c52f07cfea9d24405b46bfa1a675e0575, Theorem2(10) and Corollary2.
- #946 exact curvature-square Ward action and prior compact physical coefficient relation, same selected e=0 current representation.

Local coefficient derivation: np-conditional-absolute-trace-coefficient-theorem-dec27.md (conditional (L) grouping of actual one-hit derivative), earlier three localized adiabatic notes. No repo or grade edits.

## 1. Fixed box hypotheses and exactly what is needed

Trace-action §1 explicitly says its constants may depend on period i and δ. Its Lemma1(4) uses fixed-box boundedness at level zero in place of SD's filled-torus chessboard, so its error is not uniform in d. However its import table states **within each fixed box**: conserved currents; local Action Theorems1–4; Charges Theorem1(a) and positive a; Algebra Lemmas1–3 and Theorems1–4 (free limits via fixed-box (4)); Witness Theorem1 uniform in period, Theorem2 adapted via fixed-box free limit. Thus the charged fields φ,barφ, currents J,barJ, scalar descendants F,barF,R and trace Θ with their exact local separated multiplet identities are available in each fixed box (subject to all original conditional hypotheses). In particular Algebra Lemma2 identifies φ=M_+, barφ=M_- exactly, normalized as witness, not an arbitrary scale dependent linear combination. Algebra(18) gives trace Θ=−(bar r_A F+r_A barF)/(2a) and (33) gives

   q_+ J_{−dotβ−}=(2 r_A a/3) ∂_{−dotβ}barφ.

Write these constants r_{A,d},a_d, no assumption of d-independence.

Assume the localized fixed-box proof supplies the per-d limit on the same fixed physical source definitions:

   lim_{q→∞} b_{d,q}/g_{d,q}² = B_*:=−3/(16π²),
   b_{d,q}=r_{A,d} m_{−,d,q} e^(−2 i θ_{d,q}).

Here m_{−,d,q} is the engineering-normalized actual barφ free leading scalar coefficient in declared raw slot conventions, and θ_{d,q} phase of the free supercharge from actual conserved J. This is precisely the parity-even trace reader result and exact native spinor computation of the preceding conditional theorem, since bare P_N free coefficient 1/32 and #880 trace coefficient +3/π² imply Θ bosonic coefficient +3g²/(32π²), while Algebra trace gives −b/2. The local proof may have any fixed-d constants C_d (and K chosen depending on d); **no uniform local η derivative correlation bound in d needed** for this transfer. The issue remaining there is the exact one-step common labeled support/packing of the local derivative (L), not a many-cell η continuation.

## 2. Exact running amplitude and its uniform tail

For each retained fixed d choose the same old cutoff limit at the fixed source reference a₀ and actual β₀=x+δ, h. Running(14) gives exact physical bilinear field in q-normalized columns:

   O(v;f)=a₀⁴ L^(-4q) O^[q](M_{q−1}⁻¹...M₀⁻¹ v; f).

On the charged block L³ M_j is a_j+b_j σ₁ after the conventional signs. The mass-sum eigenvalue is λ_j. Running Lemma1(2) and (15) explicitly give

   G_q=(∏_{j<q} λ_j)^-1 L^{3q} M₀...M_{q−1} → G_∞,
   ||G_q−G_∞||≤C_B x_q^-B,   ||G_∞−I||≤C_B x^-B,

uniform before period and cutoff limits (transport small mixing). The actual pure-chirality field M_− is O(G_∞ v_−) by (16). No arbitrary choice of v at each scale. Define

   K_{d,q}=(β₀/β_{d,q}) ∏_{j<q} λ_{d,j},
   m^{(0)}_{d,q}= a₀³ β₀ / [h² β_{d,q} K_{d,q}].

The latter is the engineering-scaled (a_q^-1 on an integrated dimension-three field) coefficient of the raw free bilinear, since a₀⁴ L^-q/a_q=a₀³ and SD (5) multiplies O^[q] by h² for two gluino letters. Formula (20) is exactly this statement with vector correction G_q^-1 G∞ = I+O_B(x_q^-B). Define m_{−,d,q} either as m⁽⁰⁾ (then include the latter small vector correction in the free comparison) or as its coefficient along v_− (then m=m⁽⁰⁾[1+O_B(x_q^-B)] uniformly). Opposite chirality admixture contributes only that same relative error and cannot change limiting amplitude.

Running Theorem1(3) states for all cuts s≤t≤N, **uniform in the depth N and selected periods**,

   |Σ_{s≤j<t} logλ_j − log(β_t/β_s)|≤ε_s,
   ε_s=C(1/n_s + log x_s/S_s).

Here n_s≥n₀ L^s. Its proof explicitly uses only levels s→N, and at §6 'Limits of the factors' states K_q is Cauchy uniformly in N and period, with |log(K_q/K∞)|≤ε_q. Thus for each fixed d after N→∞ the positive K_{d,∞} exists, and

   β_{d,q} m_{−,d,q}
      = (a₀³ β₀ /[h² K_{d,∞}]) · exp(O(ε_q)) · (1+O_B(x_q^-B)).

The bound on the ratio to its asymptotic coefficient is uniform in d, even without any uniform expectation estimate for the new eta-labelled density derivative. This is a ratio of actual source matrices on the already chosen trajectory.

## 3. Phase squared, fixed-d Ward coefficient, and convergence of parameters

Current phase §5 Eq(7) proves transfer matrices on the two S,T current coordinates are **real on actual finite data**, because the antiunitary spin structure acts the same on the two columns, tags, ordered contractions and real fitted wave; cancel invertible spin map in inverse normalization. The proof is before either cutoff or period limit. The conserved complex line is invariant under conjugation (real symmetry on separated word tests). Physical charges §2 Remark2 proves the line in each sufficiently large fixed box is one-dimensional and its phase can be chosen so u_{d,N}→u_d→u∞. It uses one nonzero separated test of the old volume current (current phase §4) and convergence of that test to infer the line for large d; (alternatively #880 fixed-box SD free divergence test gives uniqueness there). Excluding finitely many small d is harmless. Therefore each chosen unit input u_d=e^{i θ_d}v_d with v_d real unit. Every q normalization is positive scalar times a real matrix on these two current coordinates. Thus its coefficient σ_{d,q} of S, when nonzero, has phase θ_d modulo π. The squared phase e^(-2i θ_{d,q})=e^(-2i θ_d) is independent of q; define it directly from u_d even if σ vanishes at a small q. In particular e^(-2iθ_d)=overline(u_d·u_d) (non-Hermitian coordinate bilinear, unit u_d), continuous when u_d converges and invariant under sign of the real representative. Current phase(8) gives the same statement by its asymptotic σ∞; only squared phase needed here. Use the reflected current as in Physical charges; its phase is conjugate.

Under common positive rescaling J,q by c and bar by c, a→c²a and r_A is unchanged, as is evident in qJ=(2 r_A a/3)∂barφ. Under fixed complex phase convention q,J→e^{iα}(q,J), r_A→e^{2iα}r_A, and b=r_A m e^(-2iθ) stays invariant. Thus no arbitrary current amplitude/phase mismatch with #880. Physical charges §2 Remarks3,5 explicitly gives a_{d,N} from a nonzero normalized translation flux test, a_{d,N}→a∞>0 cutoff-first then period, and normalized a_{d,N}^-1/2 J_{d,N} convergence. This is the same current normalization carried by #981, not a separately fitted line.

For each fixed test choose a derivative of barφ and a reflected conjugate word W, with nonzero old-volume denominator D=⟨∂_{−dotβ}barφ,W⟩ (exists by its free bilinear comparison and nonzero derivative amplitude; fix one small scale q_test and then keep the physical profiles fixed, separated from the Ward shell). Let the shell definition of q_+ be the usual conserved-current flux with fixed smooth compact shell around J support, separate from W. Define N_d=⟨q_+ J_{−dotβ−},W⟩ as its **separated current word** evaluation, no coincident insertion. Algebra(33) in each fixed box gives r_{A,d} a_d=(3/2)N_d/D_d. All fixed profiles and their derivatives are old local fields/words, so N_d,D_d converge on #981 old selected periods after fixed-period cutoffs; D_d→D≠0. Hence r_{A,d} a_d→r_A∞ a∞ and r_{A,d}→r_A∞. No uniform lower bound over arbitrary boxes needed, only eventual nonzero denominator along selected sequence. The phase squared converges by the actual u_d convergence just cited. For each **fixed q**, K_{d,q} is finite product of actual β,λ source matrices selected in old SD/trajectory coordinates; hence it and m_{d,q} converge as d→∞ after cutoff. G∞ also converges because its uniform tail bound (15) permits truncation to fixed q; same for K∞ if needed.

## 4. Bypass uniform eta-source estimates algebraically

Put g_{d,q}²=4/β_{d,q}. By §2–3,

   b_{d,q}/g_{d,q}²
      = [r_{A,d} e^(-2iθ_d) a₀³ β₀ /(4 h² K_{d,∞})]
           ·exp(O(ε_q)) ·(1+O_B(x_q^-B)).

The bracket is constant in q for that box, with r_A,d and K∞,d allowed to depend on d. Per-box calibrated weak trace theorem of §1 makes the bracket equal **the universal number B_***, for every eligible fixed box (eventually along retained periods). Consequently

   |b_{d,q}/g_{d,q}² − B_*|
       ≤ |B_*| C (ε_q + C_B x_q^-B)

uniformly in d, *even if the local trace calibration C_d diverges*. This is the central point: uniformity arises from actual known charged running and fixed phase of the exact physical scalar relation, not from uniform auxiliary score expectation. It does not require proving a many-η filled-torus chessboard estimate.

For each fixed q pass d→∞ along #981 old selected periods, after N→∞ at each period as already prescribed. Section3 gives convergence of each algebraic factor; the above uniform inequality remains. Then q→∞ yields b∞,q/g∞,q²→−3/(16π²). This order avoids interchanging nonuniform q,d limits of the actual trace correlation. Physical trace itself in old volume is the source Θ^1 already chosen; no need define bare plaquette insertion in new schedule. Older(10), Cor2 and Selection §2 transfer all old separated local fields and normalized charges/phase to their r-images, stress rΘ^1. Thus for exact compact Ward relation in these same fields, prior κ_ref/(r_A o_q)=−(16/3)m_q e^-2iθ(1+o(1)) yields κ_ref/(o_q g_q²)→+1/π² raw convention. Verify the compact relation applies in the same old representation or its isometric image, not a separately normalized spin2 source. A change to the canonical quarter-square or a different finite MOM scheme is separate.

## 5. Eligible common δ and exact limit order

Selection §1 removes conull and countably many bad sets on the *fixed old* cutoff sequence and then chooses retained periods with H_t bounded. Energy §1 identifies R_x=r₀/8 and uses δ∈I=[0,R_x/8], Energy(15) C₁<R_x/100, so its I'=[C₁,R_x/8] lies strictly inside #880 |δ|<r₀/8; positive-length interval. At each countable fixed d, #880 selects a nonidentically-zero complex vacuum limit D and excludes its discrete real zeros. Include these fixed-period vacuum limits, all q source coordinates and required fixed-profile tests in the same countable old cutoff diagonal choice before selecting δ. Selection(2)'s nonzero compensated vacuum lower bound for retained d ensures those boxes are eligible once its fixed-sector choices are made. If any #880 extra exceptional couplings remain, remove their countable union (measure zero) from the prior conull set. This is an existence theorem on the common almost-every fibre, not a statement that an arbitrary previously selected δ can be changed. For already fixed δ, require its eligibility and matching actual source limits; do not retune or reselect silently.

Order: common initial cutoff selection → eligible δ and H_t/period subsequence as in #981 → N→∞ at each retained fixed d, all old coordinates/test limits → per-d q→∞ local calibration only to identify the bracket in §4 → uniform K-tail estimate at finite q → d→∞ for fixed q on the original old sequence → q→∞ → Older/Selection common representation map. The per-d q→∞ step is used only to fix a constant, not to exchange two limits of correlators. Common schedule refinement does not change old limits.

## 6. Scope

This bypass removes the previous many-η uniform-volume concern **if** the fixed-box local trace coefficient theorem is independently proved on the stated common history. It leaves its actual one-hit label/packing supplier (L) as the precise local audit target, and the old compact spin2 relation and phase conventions must be the same physical ones. It does not give a full perturbative expansion, higher or genuine nonperturbative term, or all-scale one-loop protection.
