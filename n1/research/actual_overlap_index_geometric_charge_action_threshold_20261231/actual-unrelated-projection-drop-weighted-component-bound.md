# Actual interpolation unrelated-coordinate projection drop: weighted component bound (candidate sharp completion)

Complements B7 path-symmetrized quaternion interpolation §§5–10. All notation matches that note: actual P_i coordinate pair projections, M=sym product four, J top quaternion unit frame, y_i=B_iJ, z_i=(I−P_i)y_i, p_i=λ(x_i), κ_i=sqrt(p_i(1−p_i)), t_i=|λ'_i|/(2κ_i). Literal fundamental max plaquette chord δ≤1/120, eigenvalue Λ≥.99875, gmax<1.002, h0≤(1.5/Λ) gmax δ from actual endpoint swap. B7 already paid actual main commutator+parallel+spectral norm ≤1.30 Iλ sqrt(Σ δ_p²). This attempts the last unrelated-projection drop, with exact scalar component profiles and weighted actual face averaging; requires peer particularly corner probability assertion in §3. No overlap/geometric index equality or full physical gap claimed.

## 1. Component profiles and pointwise actual face donors

For swapped-coordinate set S (of raw bit directions), define scalar profile θ^S(v)=Π_{k∉S} θ_{v_k} Π_{k∈S} θ_{1−v_k}. Exact two-bit orthogonal column formula gives
|z_i(v)| ≤ t_i gmax θ^{ {i} }(v).
Indeed on an i fiber the orthogonal unit column is (−θ_1 I, θ_0 U_10), multiplied by t_i h_i with h_i=p_i g_0+(1−p_i)U_01 g_1, norm≤gmax, and transverse hats. In the i=1 frame rewrite U_10 h_i=p_i U_10 g_0+(1−p_i)g_1.

For α≠i, covariant difference of those h_i amplitudes between neighboring α sites has pointwise bound by gmax times weighted expectation of actual face chords with total coefficient a δ where a=1+1.5/Λ<2.503. More explicitly each endpoint g covariant difference uses eigen equation Λg_v=Σ_w λ_w U_vw g_w and endpoint path-swap coupling, expectation of at most 1.5 face swaps in planes αk, k≠α. The extra U_01 or U_10 comparison contributes one actual αi face weighted p_i or1−p_i. Thus normalized coefficient is a sum of actual face chords, each geometric choice with independent Bernoulli internal bits and uniform full coordinate permutations; total weight ≤a. This is stronger than merely a max δ. The α pair orthogonal projection Qα on a vector with regular α profile gives swapped α profile times κ_α times covariant endpoint difference. Hence Qα z_i is bounded componentwise by t_i gmax κ_α θ^{ {i,α} } times an actual face average of total weight≤a.

Scalar profile propagation: P_l on a vector regular in l majorized by θ^S (l∉S) preserves that profile and propagates its coefficient by a Markov average over l bit with probs λ0,λ1. For l≠i,α, the same holds on both profiles {i} and {i,α}. The exact [Pα,P_l] opposite-corner entries have norm≤κ_α κ_l δ_{αl,face}; on regular l,α profile {i}, the output has swapped α and l profile. Convert l to regular by κ_l θ_{1-v_l}/θ_{v_l}=λ_{1-v_l}≤1. Therefore
Qα P_l ... z_i = P_l Qα ... z_i + [Qα,P_l] ... z_i
adds one actual elementary face coefficient to the pointwise normalized defect donor, retaining profile {i,α} and factor κ_α. All preceding scalar Markov averages only reset appropriate coordinate bits. Thus if a word W before Qα contains no P_i (and no Pα), its left vector Qα W† z_i is bounded by t_i gmax κ_α θ^{ {i,α} } times actual face average total weight ≤a+length(W) (bounded by δ times that).

If W DOES contain P_i, commute it across the k_i preceding factors next to original z_i, where P_i z_i=0. Each resulting term has one exact commutator [P_i,P_l] acting on a profile swapped in i, regular l. Opposite-corner formula gives regular i and swapped l, with κ_iκ_l; convert l to regular by same ≤1, retaining κ_i. All other projections regular preserve profile. Qα then takes two α neighbor evaluations with factor κ_α, giving swapped α profile and total actual face coefficient ≤2 k_i (average two fixed α bits). Hence Qα W† z_i bounded by t_i gmax κ_iκ_α θ^{ {α} } times actual face average weight≤2k_i. This needs no smallness of further covariant derivatives of arbitrary coefficient vectors; triangle two endpoint evaluations enough. Analogous right bound, with j and number k_j of following factors until right boundary.

## 2. Exact per-word inner product weight and finite count

For a word W Pα V in four-factor sym product, drop Pα→I gives actual difference −<Qα W† z_i,Qα V z_j>. If P_i first or P_j last the word vanishes (for both original and dropped). Other 14 of 24 permutations suffice. Let A_i=k_i if i∈W, else a+|W|, and A_j=k_j if j∈V, else a+|V|, with a≤2.503. When i absent left, the product of swapped i profile on left and regular i right sums 2κ_i and yields uniform i bit; when present, both regular and factor κ_i already paid, plus coefficient 2k_i. Same for j. Both sides swapped α, so their θ_{1-vα}² produces swapped Bernoulli. Other bits regular. Thus exact scalar product majorization yields
|word drop|≤gmax² t_i t_j 4κ_iκ_j κ_α² A_i A_j E[δ_{p_L}δ_{p_R}]
=gmax² |λ_i'λ_j'| κ_α² A_i A_j E[δ_{p_L}δ_{p_R}],
where E is a subprobability mixture over actual face donors (missing mass zero), with the scalar output bit distributions just specified and fixed component path averages thereafter. This retains actual face weights rather than replacing both factors by max δ. Bound one face chord by max δ, Jensen on the other.

Explicit count (i,j,α=a-letter, β=b-letter), products A_i A_j for 14 words:
jiab 3.503; jiba 2.503; jaib 15.775; jabi 15.775; jbia 5.006; jbai 15.775;
aijb 2.503; ajib 5.006; ajbi 5.006; abji 2.503;
bija 2.503; bjia 5.006; bjai 15.775; baji 3.503.
Sum/24≤4.173. When dropping the second unrelated coordinate after first replaced by I, use same counts (I introduces no commutator and preserves profile, so upper unchanged).

## 3. Weighted face-square integration (critical assertion to peer)

For the squared bound from §2, keep the actual one-side face square subprobability average. The integrating scalar measure is |λ_i'|²|λ_j'|² κ_α^4 dpullback dx, times scalar profile/path bit weights. For each elementary face donor:
- explicit commutator face has transverse bits equal current vertex bits (orientation bits may flip, irrelevant);
- scalar P_l Markov averages independently reset l bit with Bernoulli probabilities;
- Qα triangle two fixed evaluators on regular arbitrary vector choose α endpoint uniformly (factor2 paid);
- endpoint eigenframe difference is expectation over independent Bernoulli z bits and actual symmetric shortest path swaps; use full random permutation independent of bits. For a fixed swapped orientation αk, the condition of k endpoints differing involves only FACE axes, so transverse coordinates are independently one of the preexisting bits or independent new Bernoulli bits selected by relative order. One may drop swap indicator when upper bounding that orientation contribution. h_i mixture chooses i=0 with p_i or i=1 with1−p_i (swapped Bernoulli), and explicit αi face excludes i. Coefficients ≤1 removed in converting swapped l profile to regular depend only its face axis. No arbitrary selection of a face after magnitudes.

Thus after conditioning fixed discrete path/order choices, each transverse bit distribution is one of Bernoulli p_k, swapped Bernoulli, uniform, or deterministic choice averaged uniformly in the explicit two-endpoint triangle. Choices for distinct transverse axes independent. At face-orientation selection one may bound its weight by1 and sum all six orientations. For each such orientation, integrate product of transverse weights: symmetry λ(1−x)=1−λ(x) gives ∫ normalized λ/1−λ/half =1/2 under each of plain dx, λ'^2 dx/Iλ, or κ^4 dx/Jλ, with Jλ=∫ λ²(1−λ)². Hence each of its four faces receives ≤(1/4) Iλ² Jλ after integration. Indicator removal for orientation must preserve this constant; it is safe only when the discarded indicator concerns face axes or independent order choices, as argued above. If a hidden conditioning on transverse bits remains, one may still drop its indicator but must not renormalize it. This is the exact point needing independent audit.

Consequently on each cube the squared drop from a word integrates ≤gmax^4 (A_i A_j)² δ² Iλ² Jλ/4 times sum of ALL actual face chord squares in cube (overestimating orientations). Sum cubes, four-cube face incidence cancels /4. Minkowski average over words gives for one unrelated coordinate and one i<j component norm ≤gmax²·4.173 δ Iλ sqrt(Jλ) sqrt(Σ_p δ_p²). Two unrelated drops per component, six components; use square sum bound factor sqrt(24), and antisymmetrization multiplier 8/Λ from leading spectral curvature. Thus
||R_drop||L2 ≤ (8/Λ) gmax²·4.173 δ Iλ sqrt(24 Jλ) sqrt(Σ δ_p²).
Choose fixed smooth symmetric hats approaching λ=x in H1 so Iλ≤1.01, Jλ≤.034. At actual literal δ≤1/120 this proposed extra norm ≤.254 Iλ sqrt(Σδ²). Add previous B7 partial 1.30 Iλ to obtain total ≤1.554 Iλ≤1.570 times sqrt(Σδ²), squared ≤2.47. This would be below 2.8125 = 2π²/Acrit, Acrit=32π²/45, for geometric continuum charge (assuming same normalization checked separately), but not below 2.25 for full sharp A0=8π²/9. Still actual overlap/geometric index equality separate, and no threshold until weighted bit assertion independently accepted.


Final review scope: B7 independently accepted §§1–3 true weighted drop upper, 14-word average, incidence and total norm.
