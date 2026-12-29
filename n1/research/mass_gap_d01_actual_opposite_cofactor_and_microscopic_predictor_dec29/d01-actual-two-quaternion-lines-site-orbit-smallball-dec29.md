# Two quaternion lines: actual site-pair gauge-orbit determinant small ball with no diffuseness

Extends packet81 from one native line to arbitrary rank TWO quaternion frame, concentrated or spread, under true earlier-predictable f and good pair-mass condition. Uses exact p=4 discrete column barycenter, local two-site injectivity in actual weak hull, and a fixed-degree polynomial orbit small-ball. No full rank or gate.

## 1. Physical p column independence of any two sites

Original scalar p_{R,x} is probability of sum of four independent uniform centered L-block digits equaling x−LR on a common lift. Column sum L^-4 exactly. Conditional on total sum ≡x mod L, EACH digit remains uniform: sum of other three is uniform on residue group, independent of first. Hence mean of sum under this condition is zero coordinatewise. It follows on a common lifted local stencil
    Σ_R R p_{R,x} / Σ_R p_{R,x} = x/L.
Distinct x,z with overlapping root support have distinct normalized barycenters, hence their equal-mass scalar columns are linearly independent. If supports disjoint, independence immediate. At fixed L and sufficiently large torus, overlapping pairs have finite lifted patterns up to translation, so minimum singular value of two columns (normalized L² as observer) is positive c_L. Include same-site case as one column. For actual weak complete hull of two sites with overlapping support, all relevant actual path transports lie on a bounded patch; axial sort/common gauge makes each equal to root/input unitary flat endpoint frame plus O_{L,J}(τ_j), with common AP lift factors. Actual clip inactive on complete fine,coarse,discrepancy guards. Thus actual B restricted to both full site adjoint/spin blocks has uniform lower c'_L after delay by perturbation. Disjoint supports need only each own local weak patch. More generally define true gauge-invariant predicate G_{xz} that this restricted physical matrix has σ_min≥c'_L; we do not infer occurrence. Same site use G_x. The inverse on selected site blocks uses only output roots R_x∪R_z; if far/disjoint choose independent inverses on own root sets. No arbitrary whole-lattice inverse.

## 2. Quaternion pair-area algebra and site orbit

Represent actual paired chirality low frame F as 3V complex-paired rows, i.e. 3V quaternion rows with r=2 quaternion columns, orthonormal F†F=I_2. Adjoint transports real color matrices, spin-blind, commute with right quaternion structure. For quaternion row vectors a,b∈H² define area²
   V(a,b)=||a||²||b||²−|a b†|²≥0, A=sqrt V.
Square is separately quadratic and its square root separately a seminorm: A(a,b)=||b|| dist(a,H b) with appropriate left row quaternion module; no quaternion determinant ordering ambiguity. For independent signs s,t∈{±1},
  E_{s,t} V(c+s a,d+t b)=V(c,d)+V(a,d)+V(c,b)+V(a,b)≥V(a,b).
This follows by ordinary real quadratic polarization each variable; no cross terms survive.

Choose arbitrary distinct input scalar quaternion rows i=(x,color i), k=(z,color k) with V(a,b)=V(F_i,F_k)>0. If x=z they are different colors. Under independent tiny site gauge t_x,t_z (one gauge if same site), actual clipped B changes by endpoint covariance as packet81 (same next root transformation and conditional tag/read law). Remove output unitary. For fixed starting V,Vnext on G_{xz}, apply bounded left inverse of B restricted to these site blocks; resulting selected row pair is
   c + (Ad(t_x)^-1 F_x)_i,   d+(Ad(t_z)^-1 F_z)_k,
with c,d depending on other fixed site contributions and inverse. For same site, one SO3 diagonal sign rotation can vary signs of ANY two distinct color rows independently (third sign product ensures determinant +1). For distinct sites, vary their signs independently. Thus full SU2 group orbit achieves pair area² ≥V(a,b), by preceding exact sign average. No choice of f depending on current V, no random rotations actually applied to f, no assumed independent physical signs. This is deterministic nonzero polynomial certificate on gauge orbits.

Taking Cayley coordinates t(v)=(1+imag v)/sqrt(1+|v|²) for v∈R³, adjoint entries rational with denom 1+|v|² and numerator degree≤2. Pair area² is real polynomial quartic in row components, yielding numerator Q(v_x,v_z) of fixed degree D after common denominator; single site even simpler. Group signs π can be evaluated as limits v→∞; hence sup norm of coefficient list of Q ≥c_D V(a,b): each map component denominator products bound every normalized monomial globally (degree per variable vector ≤ corresponding denominator degree), so all full-group values bounded by C_D max coeff. Rescale v=d u, |u|∞≤1, d=c/(S_y√y)≤1, giving coefficient max≥c_D d^D V(a,b). Standard fixed-degree polynomial sublevel estimate on cube (the prior independent patch interpolation lemma, proof by 1-D degree-D interpolation on D+1 separated points in a sublevel set, then Fubini/induction over at most 6 variables) gives
   fraction {|Q(d u)|≤C ε² V(a,b)}≤C_D min(1,(ε² d^-D)^α)
for some α>0 depending only D; actual denominator bounded on cube. For completeness 1D sublevel length l permits D+1 points separated c_D l, Lagrange Vandermonde coefficient max≤C_D s l^-D. In m dimensions choose a significant coefficient polynomial of first m−1 coordinates with coefficient max≥A. Outside set where that polynomial magnitude≤A t^γ (controlled inductively), the last-coordinate polynomial has coefficient at least A t^γ and sublevel fraction≤C t^{(1−γ)/D}; choose γ=1/2, sum gives positive dimension-dependent exponent. This uses no lower derivatives or diffuse geometry.

## 3. Local output area read and actual small-ball probability

For far/disjoint root supports define local cross-area
  O_{xz}=Σ_{r∈R_x,c; s∈R_z,c'} V((BF)_r,(BF)_s).
For overlapping supports define O_{xz} as same sum over all ordered pairs in union R_x∪R_z; same site likewise. These are invariant under output block row rotations: for two row sets Gram G,G', sum V=tr_R G tr_R G'−Re tr(GG'), with quaternion real trace. Inverses above have bounded norm and fixed number of supported rows. Separate seminorm triangle gives V of two bounded local linear combos≤C_L O_{xz} (apply triangle twice then finite Cauchy). For far supports the inverse uses own set, so cross rather than union sufficient. Thus event O_{xz}≤ε² V(F_i,F_k) forces selected inverse row-pair area²≤C_L ε² V(a,b) on every orbit, regardless starting inverse changing by gauge; factor out actual output unitary and use starting inverse, same locality. Apply polynomial sublevel.

Actual raw law comparison exactly packet81: simultaneous gauge transformations at up to two fine sites affect ≤16 raw current links, on all incident innovation H_{xz}≤S/√y same d cube changes Haar tilt density by e^O(1). Transform next coarse fields at corresponding roots and actual repair frames, their normalized conditional law preserved, held earlier predictor q unchanged. G_{xz} invariant. Average change of variables over tiny cube parameter, bound by sublevel fraction. Thus conditional on earlier F,
 P(G_{xz}∩H_{xz}∩{O_{xz}≤ε² V(F_i,F_k)} | earlier)
     ≤ C_L min(1,(ε² (S_y√y)^D)^α).                         (1)
Input pair with zero area omitted. All constants fixed L,J,D and uniform volume. No signed source weight or conditional physical probability factor substituted.

## 4. Aggregate exact pair mass, no dimension/net loss

For any quaternion 2-column matrix O, Σ_{r,s} V(O_r,O_s)=(tr_R O†O)^2−tr_R((O†O)^2)=2 det_H(O†O). For orthonormal F this total is 2. For actual normalized B contraction, D_B=sqrt(det_H(F† B†B F))≤1; sum pair area=2D_B². Because each input site assigned roots in fixed finite stencil, finite overlap of cross sums for far pairs yields
    Σ_{i,k} O_{x(i),x(k)} ≤ C_L Σ_{r,s} V((BF)_r,(BF)_s).
For overlapping union pairs, x,z within fixed L-dependent distance, each output row appears in finitely many such unions; a pair of output rows occurs at most fixed C_L times. Same-site and color multiplicities fixed. This avoids volume cost even if f concentrated.

Define good input pair mass m2=(1/2)Σ_{i,k} V(F_i,F_k)1_{G_{xz}∩H_{xz}}. If m2≥3/4 and D_B≤ε, above sum implies total input pair area from O_{xz}>K_L ε² V(F_i,F_k)≤1/2, choosing K_L sufficiently large. At least half normalized input pair mass is then simultaneously good and local-small. Multiply (1) by deterministic earlier V(F_i,F_k)/2, sum and Markov. Obtain
   P(D_B≤ε, m2≥3/4 | earlier) ≤ C_L min(1,(ε² (S_y√y)^D)^α).
Consequently for any 0<k<2α,
   E[D_B^-k 1_{m2≥3/4}|earlier] ≤C_{k,L}(S_y√y)^(Dk/2).
Same layer integral as packet81. Actual rank2 min singular ≥D_B since singular values≤1. This is genuine arbitrary concentrated rank2 lower-tail criterion without net cardinal or selected diffuse frame. Earlier raw innovation bad pair mass expectation≤Ce^-cS² by pair union; actual G good pair mass occurrence still open (can try prior actual low-mode geometry and rare flags; no assumption it holds generically).

For O(log N) truly chronological stages, reorthonormalize actual frame each stage where determinant nonzero, quaternion volume product exact and tower gives exp(O(log²N)) negative moment on all good pair-mass events. Then threshold exp(−ηu) gives exp(−kηu+O(log²N)) failure. PRIOR CLIP caveat packet81: actual input frame must be measurable before fresh current raw draw, e.g. truly earlier unclipped comparator and equality on actual prior inactive clips, not general interacting f or arbitrary future M. For rank≥3 same two-site algebra not sufficient; original p moment reproduction could support more sites, but group orbit determinant sign isolation for repeated local rank higher requires new proof. Actual source-weighted good mass and full physical projected residual remain, no score.
