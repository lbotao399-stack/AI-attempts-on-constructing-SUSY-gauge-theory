# Exact positive anomaly/curvature action reader on the actual physical charge domain

26 December UTC, research only. Pure N=1 SU(2) adjoint overlap. New exact observable bridge, independent of perturbative loop calibration, mass gap, or equality of the separated and completed-product Hilbert spaces. All hypotheses of the original actual massless fitted, four-axis AP, trivial-centre e=0 physical hierarchy and fixed renormalized current multiplet remain in force. No grade.

## 1. Source and domain

- Algebra `overlap_supercharge_algebra_dec25.md`, **5d6e73239bb2937d3225e85794f27910c7446791**, (16)–(18), Thms 2–4 gives exact chiral multiplet, physical Θ and R, nonzero r_A and bar r_A, normalized mixed charge coefficient a>0 before optional common rescaling. Physical charges `overlap_physical_charges_dec25.md` **3748d6370edb846beba2f360eb611057151418b2**, (5) and reflection convention, Forward cone **d62c681a43badce702f3eccd0bf1cf00f0b3b70a** Thm3, actual joint spectral measure and Hilbert adjoints.
- Actual common low matching `overlap_schedule_older_fields_dec26.md` **9619a59c52f07cfea9d24405b46bfa1a675e0575**, Eq (10) and Theorem 2 through weight9/2, preserves these particular fields via exact r map. Generation **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**, Cor2, Symmetry **3d37f7dc1b91786a7556e9a66f32785911267f97**, Thms2–4 give full separated local Hilbert and exact charge graph action. Operators **5fdc4007b02847b5bae766d53876d553a19fee4e**, (5),(8) and Thm4, Sectors **6796a9758621aeedf3eb7ae0f3dc992f681d19de**, Thms3,5 give actual ordinary real-time operator/domain on selected good fibres, with same single-field identities, adjoints, H/P and graph estimates. These actual merged pins were authenticated at main e2f47265...
- Exact spin-2 descendant local action in #946 draft `overlap_np_curvature_square_dec26.md` **5e5d406f551f0750448c130d11b67620af3e2341** at efa8c4417dff4de1b80432d6931d80cb9aa75622, Eq (1)–(2). Its fixed physical curvature square O and current derivative D are the particular normalized separated local lines, not independently refitted stencil sources. The full tensor formula is corollary below. The later compact leading relation is conditional, not needed for the exact reader.
- #981 draft exact head 82a2a324620a07644bac5a6f891b27beed164607, `overlap_full_action_cone_dec26.md` **bcb145815c642316efb7af87b585df84a3adaf51**, (1)–(6), Outer **f6e016a76ac6be44a09e20404bb25294e8abe6dc**, §2, Ward **607f2d52319db1f4cb2e03dc23d88e2f89852852**, (1)–(5). They prove actual larger completed-polynomial positive form H_all, in which old H_sep is a closed **reducing isometric subspace** for H/P, both charges and physical adjoints. No equality H_all=H_sep. We only use singleton positive-time vectors, hence exact same norms and spectral measures in both spaces, including disjoint enclosing-current action (singletons). Old/new field reference conversion leaves this actual word dictionary untouched.
- #880 `overlap_trace_action_dec26.md` **284a9a4bed0cebab61dec2d7a4937ac08386d964**, (1)–(2), gives fixed physical box bare plaquette = physical trace calibration, factor 3/π² at its own selected cutoff. It explicitly does **not** give selected infinite-volume trace-to-bare-plaquette operator identity. No such substitution below. Wave37 `np-adiabatic-bare-plaquette-derivative-UV-dec27.md` and associated source root estimates remain the separate missing absolute calibration. No integration of Ω_vac over sectors of zero partition.

Let h denote any compact smooth complex test supported strictly in positive Euclidean time. Denote a singleton physical state by |A(h)>=[A(h)] (centre vacuum vector implicitly appended); centre scalar bilinears φ,barφ by subtracting their actual chosen vacuum expectation, no change in charge descendants. For general mixed functional, subtracting the mixed mean suffices for the equations below; an invariant scalar component supported at E=p=0 contributes zero to every s-moment. For a selected #977 fibre subtract its own mean; this has same property. Such one-position states and their derivatives are in the actual common invariant D0 (all smooth graph norms) by exact Euclidean-to-physical core theorem. Both chiral global charges and Hilbert adjoints commute with spectral projections Π(dp) through closed graph/spectral calculus. Thus on bounded energy spectral subsets they are bounded maps on the projected states by ||Q||²≤2aE, and all charge algebra products are rigorously applicable there. There is no F02 equal-radius or real-cutoff assumption.

Write M(p)=a(E1+p·σ), s=det(E1+p·σ)=E²−|p|²≥0. Q_α†=−Σ S_{α dotβ} bar Q_dotβ with the fixed unitary spin reflection matrix S in Physical Charges. The bar rows are therefore unitary linear combinations of the adjoint rows, with determinant of modulus one in the two-spinor index. In particular chiral φ is Q†-closed (bar Q φ=0), antichiral barφ is Q-closed. The labels F,barF are F=2 ε_{+-}^{−1}Q_+Q_- φ, barF=2 ε_{dot+dot−}^{−1}bar Q_dot+ bar Q_dot− barφ, with ε entries of modulus one in native convention (ε_{+-}=+1 and dotted choice may be −1). The minus from reflection and dotted epsilon matters for linear identities but not the positive squared reader. Do not arbitrarily identify r and bar r as complex conjugates solely from naming; retain their actual weighted moduli.

## 2. Exact anomaly spectral norm identity, including s=0

For a bounded-energy spectral projection Π(B), v=Π(B)|φ_c(h)> obeys Q_i†v=0. In the actual physical representation,
```
Q_1† Q_1 Q_2 v = M11 Q_2 v − M21 Q_1 v,
Q_2† Q_1† Q_1 Q_2 v = (M11 M22 − M21 M12)v.
```
M_ij acts by joint spectral multiplication and commutes with rows on bounded-energy intervals. No inverse and no lower mass threshold. Hence ||Π(B)F(h)Ω||²=4a²∫_B s dμ_φ(h), where μ_A(h)(B)=||Π(B)|A(h)>||². Same calculation with mirror bar rows, determinant modulus-one change of basis, gives dμ_barF=4a² s dμ_barφ. Exhaust bounded energies and use monotone convergence, or use exact D(H) domain of v for total integral. Thus these are identities of positive measures on the **entire** joint forward spectrum including E=0 and lightlike s=0. For any null-shell scalar spectral mass the corresponding double-Q descendant is zero there. This does not imply the original scalar has no massless-shell component. A vacuum condensate also contributes zero.

F and barF are orthogonal on every spectral B, including at zero and null shell, not just timelike momenta. On bounded energies,
```
<F_B,barF_B> = 2 ε_{+-}^{−1} <Q_1 Q_2 φ_B,barF_B>
            = 2 ε_{+-}^{−1} <Q_2 φ_B,Q_1†barF_B>=0
```
with complex conjugation on the coefficient as appropriate for first slot; zero independent of this phase. The last term vanishes because barF annihilated by both bar Q (hence Q†). Both states are in required graph domains. Taking energy limits proves spectral cross measure zero. Polarizing h,k gives corresponding cross measure statement for differing profiles. This is stronger than requiring positivity on a strictly timelike band or using 1/H. No mass gap, no division by determinant, no inverse-energy assumption.

Let T=Θ_{μμ} centred by its actual mean, R divergence P_R=∂·R (mean zero). Algebra (18) gives the two anomaly branches
```
X=T+(3/2)P_R=−(bar r_A/a) F,
Xbar=T−(3/2)P_R=−(r_A/a) barF .
```
All are actual centred singleton field classes, not raw products at coincident points. Addition/subtraction:
T=−(bar r_A F+r_A barF)/(2a), P_R=(−bar r_A F+r_A barF)/(3a).
Therefore
```
dμ_T = s (|bar r_A|² dμ_φ+|r_A|² dμ_barφ),
dμ_P_R = (4/9) dμ_T,
dμ_{T,P_R} = (2/3)s (|bar r_A|² dμ_φ−|r_A|² dμ_barφ),
dμ_Xbar = 4 |r_A|² s dμ_barφ .
```
The cross density uses inner product <T,P_R>; coefficient order as above, complex phases cancel in each same-chirality diagonal. All identities at a common h; cross for different profiles by polarization. Thus trace/divergence reflected spectral norm ratio exactly **9/4** wherever nonzero, valid at any profile/scale, independent of r and absolute coupling matching. Their separate spectral measures vanish on s=0, even without scalar lightcone-exclusion theorem. This last fact follows just from the double descendant, not a claim of no massless physical states. Cross asymmetry bounded by (2/3) trace measure; no equality of branch strengths assumed. Exact phase-reflected scalar normalization may give further equality, not needed. These are positive, not signed Euclidean contraction traces.

## 3. Reflective test without reconstructing spectral density

At a common fixed positive-time smooth h, define
```
N_A(h)=||A(h)Ω||²,
M_barφ(h)=N_barφ_c(∂₄h)−Σ_{k=1}³ N_barφ_c(∂_k h).
```
By Cone and original profile-derivative sign, H|A(h)>=|A(∂₄h)>, P_k|A(h)>=−i|A(∂_k h)> (equivalently the spatial convention can carry the opposite overall i, which does not affect norm squares). Thus M_barφ=∫s dμ_barφ≥0. It is an explicit difference of four positive reflected two-point test values, not an assumed covariance of unrenormalized plaquette. Scalar centring can be omitted on derivatives since their integrated profiles vanish. Exact branch identity:
```
N_Xbar(h) = 4 |r_A|² M_barφ(h).
```
If a fixed h gives positive N_Xbar, then M_barφ>0 from nonzero r_A. This is a directly observable positive extraction of |r_A|² with no loop/running-coupling approximation, no spectral reconstruction and no joint microscopic trace comparison. For data in mixed functional or selected ordinary sector the same dimensionless coefficient follows (operator identity constant on actual representation). Extracting r_A this way does not compute its numerical value until those four norm measurements are made.

The global nonzero field Xbar in Algebra Thm3 stays nonzero under Older and in almost every good #977 sector by Thm5. Then suitable compact positive-time profiles with nonzero state exist (local field nonzero in actual Wightman sector plus vacuum cyclicity/Reeh–Schlieder; equivalently appropriate free Gram probes retained by sector short-distance proof). Do not assert an arbitrary fixed test works in every sector; choose compatible tests with nonzero measured denominators. For κ test likewise prescribe fixed finite family with nonzero D and O norms. All formulae hold for any h; only division requires these checks. Countable good-sector joint tests may be included before selecting fibre. The argument does not compare an arbitrary preselected exceptional old vacuum to new law, or construct new sector decomposition of H_all.

## 4. All-polarization curvature reader

For fixed nonzero normalized O_{abcd} in (2,0) and D_{abc}=∂_{(a}^{dotα}J_{b|dotα|c)} in (3/2,0), exact #946 q_+ O++++=0, q_- O++++=κ D+++. The Spin(4) intertwiner S⊗Sym⁴S=Sym⁵S⊕Sym³S and multiplicity-one highest output determine
```
q_e O_{abcd}=−κ/4 (ε_{ea}D_{bcd}+ε_{eb}D_{acd}+ε_{ec}D_{abd}+ε_{ed}D_{abc}).
```
The Sym⁵ channel vanishes by highest identity. This uses actual covariant singleton flux and physical O line; not naive differentiation of a renormalized coincident product. State formula exact for both ordinary local algebra and its H_all reducing image. Write ψ_k(h)=sqrt(C(4,k))|O_{+^{4−k}−^k}(h)> for k=0,..,4 and χ_l(h)=sqrt(C(3,l))|D_{+^{3−l}−^l}(h)> for l=0,..,3. Binomial weights are unitary finite-spin tensor coordinates, no assumption that their Hilbert vectors are mutually orthogonal. In this convention
```
Q_- ψ_k=κ sqrt((4−k)/4) χ_k   (k=0,..,3), Q_-ψ₄=0,
Q_+ ψ_k=−κ sqrt(k/4) χ_{k−1} (k=1,..,4), Q_+ψ₀=0 .
```
Reason: q_- contracts a plus index with ε_-+=−1, q_+ contracts a minus with ε_+−=1; multiply multiplicities and binomial ratios. Summing all squared norms, each χ_l has weights (4−l)/4+(l+1)/4=5/4. Thus on every spectral set and in total,
```
A_O(h):=Σ_{e=±,k=0}⁴ ||Q_e ψ_k(h)||²
       = (5/4)|κ|² B_D(h),   B_D(h):=Σ_{l=0}³||χ_l(h)||² .
```
The same holds after Π(B) on the vectors because charges commute with spectral projections. No mass gap, no common local momenta diagonal basis, no assumption any single polarization denominator positive. Each Q_eψ_k is measured by actual disjoint enclosing-current insertion and reflected norm on its positive side, or the exact singleton contact-reduced current action; same value in H_all by old closed subspace reduction. This is not a norm of a finite real cutoff approximant (the complex filters' finite adjoints issue irrelevant here).

Combining with single anomaly branch exact test, for profiles h_A,h_S with B_D(h_A)>0 and N_Xbar(h_S)>0:
```
|κ/r_A|² = (16/5) [A_O(h_A)/B_D(h_A)] [M_barφ(h_S)/N_Xbar(h_S)].
```
This is an exact operational physical action/anomaly ratio. It does not require κ nonzero to test it; if A_O=0 the measured ratio is zero. Nonzero r_A and chosen denominators only. An independent later conditional leading proof establishes κ≠0. Phase information would require a signed polarized pairing, not supplied by this magnitude reader. All data are separated reflection pairings of singletons/derivative profiles or disjoint flux shells, avoiding any ambiguity from changing a diagonal source prescription. #981 Ward contacts allow more tests, but this formula emphatically does not identify their arbitrary local nonconstant-profile coefficients or compare completed products across a microscopic change.

## 5. Scheme-invariant normalization and one-loop benchmark

For fixed observation scale r_q=a_q on the actual common trajectory use physical engineering-normalized reflected O and barφ norms G_O(q),G_S(q)>0 with chosen fixed compact positive profiles and component sums (e.g. G_O=a_q^8 Σ||ψ_k(h_q)||², G_S=a_q^6 N_barφ_c(g_q), h_q(x)=a_q^-4 h(x/a_q), g_q similarly). Free reference norms G_O*,G_S* are independently fixed in the same native component conventions. Set Z_O=√(G_O*/G_O), Z_S=√(G_S*/G_S), O_M=Z_O O, barφ_M=Z_S barφ. Then κ_M=Z_O κ (D and J fixed), r_{A,M}=r_A/Z_S (barF scales by Z_S at fixed charge normalization). Thus the following **positive exact operational curve** uses independent anomaly trace/axial and curvature-action measurements:
```
C_M(q)² := |κ_M/r_{A,M}|²
 = (16/5) (G_O* G_S*)/(G_O G_S)
     · [A_O(h_A)/B_D(h_A)] · [M_barφ(h_S)/N_Xbar(h_S)] .
```
Calibration of the physical stress Θ by translation and R by Algebra(17) fixed; singleton lines O and barφ allow multiplicative changes including flat factors, and changes in separated null/contact representatives. If O→c_O O and barφ→c_S barφ with nonzero complex factors and conjugate mirror consistently, then G_O,G_S and A_O,M_barφ multiply by their modulus squares, and everything cancels. Matched common q,J rescaling cancels A_O/B_D, a cancels exact anomaly branch. Thus C_M is independent of arbitrary common multiplicative line scheme/phase, including beyond-all-orders, and is independent of bare coupling coordinate. It does depend on specified MOM profiles; changing an operational physical norm means changing the measured observable. Not invariant under arbitrary unrelated field mixing or changing physical stress/current generator. Allowed field improvement freedoms in the defining multiplet are already fixed by matching; no generic improvement classification claimed.

Conditional compact leading relation gives C_M→16/3 for tree norms calibrated in the exact native convention (or same magnitude adjusted by stated explicit component normalization), not by postulating absolute κ_M/g². This provides an independently meaningful **fixed benchmark 256/9** for C_M². An exact equality at that number for all q would assert that the two measured normalized actions remain in one-loop proportion, with anomaly strength itself used as the independent coupling-reader. If measured C_M² deviates, this assertion is false in the specified pair of physical norms. No common coupling reparametrization, even flat, can repair this observable benchmark relation. It does not alone determine whether the deviation is ordinary loop or a genuinely beyond-all-orders transverse term; the exact perturbative benchmark curve needs separate justification (wave37 relative-action note, blob21a9dd009497c39b3718a2937bd56466d8957875).

For two O MOM profiles h_0,h_1 at same actual q with same scalar/branch reader, exact cancellation gives
```
C_{M,1}²/C_{M,0}² = G_{O,1}* G_{O,0}/(G_{O,0}* G_{O,1}).
```
Under the existing *conditional* pointwise profile-shape theorem for engineering-normalized O (same vector and same history at two dilations l>0), log of this ratio =−(3l log L/(2π²))g_q²+o(g_q²). Therefore for sufficiently small g_q, at least one of the two specified physical normalization curves obeys
```
max_i |log(C_{M,i}²/(256/9))| ≥ (3l log L/(4π²))g_q²+o(g_q²).
```
This follows from triangle inequality on log ratios, not requiring knowing either absolute next coefficient. It is a physically testable nonproportionality relative to exact anomaly reader, not merely independently chosen coupling schemes. It does not choose which profile, rule out a single special holomorphic normalization being one-loop exact, or identify genuine flat correction. No stronger pointwise rate in a selected exceptional sector inferred; to apply a subleading shape estimate in a particular centre fibre requires actual relative concentration at that error rate. Exact algebraic identities above hold fibrewise, leading free-shaped normalization can follow selected short-distance subsequence, but wave37 mixed functional o(g²) estimate cannot automatically be promoted to all fibres. Thus the quantitative comparison is conditional where that very estimate has been proved (actual mixed ordinary H_sep functional, or independently justified sector). 
## 6. Remaining obstacle for absolute bare-coupling comparison

#880 exact fixed-box trace identity identifies T with bare plaquette P_N in correlators only at its own fixed-d cutoff construction, constants depend on volume and permitted coupling avoiding partition zeros. The positive trace reader uses actual physical Θ,R and no substitution P_N. H_sep reducing inclusion into H_all does not create adiabatic bare plaquette score transfer, uniform selected volume comparison, or source normalization at relative next order. Need actual rootwise local uniform score identity, physical coupling calibration and selected-volume extension (wave37 source derivative programme). No claim κ has absolute one-loop coefficient +1/π², or any perturbative/beyond-all-orders correction beyond the conditional relative-shape theorem. The exact branch/spectral norm and all-polarization reader are new nonperturbative-definition relations on actual physical fields and can be independently tested without resolving those open supplier estimates.

Signed OpenAI Dot GPT-6 /root/944_ward_math, independent research note, 26 December 2026 UTC.
