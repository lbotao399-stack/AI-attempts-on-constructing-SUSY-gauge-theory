# True random-bond transport: terminal path-frame and one scalar susceptibility

Original native paths Q(U), terminal P=Q*Q, actual A=D+τP, top T=|Pf(C_f A)|, τ≈1/b, β=4 log N, source literal. This improves the previous positive linear transport reduction without comparing to any frozen field. The physical score gate is open.

## Fixed-field path frame

For a true native link e and a unit Lie algebra mark h, write Q_e=∂_(e,h)Q. Its domain is the literal fine space. For each block row Q, all transports are unitary and its normalization is |B|^-1/2. The derivative of an individual physical path transport vanishes unless e is on that path, and its operator norm is ≤C (bounded multiplicity of the marked link). For each block let S_{e,B} consist of sites whose actual composed path passes through e. Cauchy on the actual sum gives
 ||Q_e v||² ≤ C sum_B (|S_{e,B}|/|B|) Σ_{x∈S_{e,B}} ||v_x||².
This includes spin/color and any fixed finite terminal polarizations; their norm multiplicity is constant. Each original site lies on a unique block row and its literal composed path has at most Cb links (geometric sum of scale lengths). Sum over all native links, taking any h_e of length ≤1, to get the deterministic Loewner frame
 Σ_e Q_e^* Q_e ≤ C b I.
This does not require flatness, independence, or thin stencils and does not grow like volume under the sum. If paths are repeated across a finite family of terminal rows, multiply C by the fixed multiplicity.

## Original terminal derivative

G=A^-1 and R=Re G. Exactly R≥τGPG* and R≥τG*PG. The literal dot P=q*Q+Q*q, q=Q_e. Both traces have one resolved P leg:
 |Tr(G Q* q)|²=|Tr_tail(q G Q*)|² ≤ r ||q G Q*||_HS² ≤ (r/τ) Tr(q* q R),
and the adjoint arrangement gives the same for Tr(G q* Q). Hence
 (1/(4V)) Σ_e τ² |Tr(G ∂_e P)|² ≤ C (τ b/V) Tr R.
Here r fixed at physical resolution. Multiplying by the same exact positive T makes the whole average **linear in the same-field bare-mass contact susceptibility**, not a sum of noncommuting support projections. Indeed
 2∂_(s=0+) |Pf(C_f(A+s I))| = T Tr R.
The derivative is well-defined via the polynomial through singular A and nonnegative in the positive orientation; where T=0 use continuity from A+sI, and if needed the formula is an upper semicontinuous bound on the supported derivative energy by the polynomial contact derivative. This tracks actual Q motion without replacing Q by flat terminal rows.

## Separate τPX on a uniform actual hard donor history

The same overlap polar-derivative identity as the earlier note contains −τ Re Tr(G P X_e). For genuine one-link X_e=E_e X_{0e} E_e with E_e scalar exp[-c dist(x,e)] and ||X_{0e}||_1≤C, its squared absolute trace times τ² is ≤C τ ||E_e R E_e|| ≤C τ Tr(E_e²R). Since Σ_e E_e²≤C I, the averaged terminal-adjoint term is ≤C(τ/V)Tr R. Thus both terminal contributions to squared sqrt-T derivative, including transported Q motion, have a decisive factor τ b/V (≈1/V) relative to the positive original mass contact slope, with no assumed volume-independent inverse.

The averaged stationary initial-law statement is therefore
 A_terminal ≤ C (τ b/V) (d/ds)Z_top(s)|_{0+},
 Z_top(s)=∫ W(U)|Pf(C_f[D(U)+τP(U)+sI])| dHaar(U).
This is an auxiliary diagnostic interpolation; β, actual physical m=0, Q and literal paired readers are unchanged. It makes no smallness claim for Z_top′(0)/[VZ_top(0)]. The main skew polar derivative, exact original source augmentation Z_s, and the actual signed propagated partner are separate. In the actual traveled proposal U_t (rather than frozen infinitesimal initial U), the frame sum must not be applied across different U_t with the same e label. To carry the averaged estimate on the whole traveled law, push each Haar coordinate by its own translation and retain the exact W(U)/W(U_t) tilt. On the intrinsic event |Delta S_W|≤s_0 and plateau collar this tilt is bounded by exp(s_0); on the complementary event the **source** acceptance loss is charged directly by the true |n| pressure estimate, not by the susceptibility under an altered law. Since the proposal is Haar preserving per e, rename U_t to the common integration variable only after retaining that bound. For |h|≤ε/√β, Markov and exact Wilson increment bound give the true absolute-source complement ≤C(ε+ε²) Z_n/s_0, plus the original collar exit O(Z_n/β), as long as |Delta S_W| is bounded along the whole path by its original local plaquette bound. The retained susceptibility inequality now applies to the integrated same-history path with this acknowledged cost. If the actual collar does not ensure hard donor gap, charge the low-donor traveled complement separately; no claim pressure alone bounds that whole complement.

## Exact mass-slope leakage split: baseline already controlled

On regular D put G_D=D^-1=I+iK_f, K=QK_fQ*, C_miss=QK_f(I-P)K_fQ*≥0, and M=(1+τ)²I+τ²K². The actual determinant lemma, differentiated once in the auxiliary scalar mass s at zero, now gives exactly
 Tr Re G_A = dim(fine) + τ Tr[M^-1((1−τ)K²−(1+τ)I)] + τ(1+τ) Tr(M^-1 C_miss).
Indeed d/ds of Q(D+sI)^-1Q* is −QG_D²Q*=K²+C_miss−I−2iK. The inverse terminal determinant factor is [(1+τ)I−iτK]M^-1; the imaginary trace against C_miss is zero because Tr of two Hermitian matrices is real. All scalar coefficients above follow by multiplying the two commuting remaining polynomials in K. Differentiating the fine determinant gives dim(fine) exactly by Re G_D=I. No divided inversion of the microscopic pure-phase contribution survives.

For τ≤1 the middle term lies between −rτ/(1+τ) and r/τ. Hence after volume averaging of the true terminal frame, its baseline is O(1), plus O(r/(τV))=o(1). The only unbounded supplier is the explicit geometric capture leakage
 L_miss(U)=τ(1+τ) ||(I-P)K_f Q* M^-1/2||_HS².
This exact positive term is multiplied by the same true top T in the ambient first moment. The desired positive mass susceptibility is controlled by a single true normalized average of L_miss/V, not arbitrary whole-space inverse moments. The split is a.e. on the regular sector; through singular bare D it is read by the polynomial identity after multiplying T and taking the appropriate limit, retaining any singular components or exterior law separately. A sufficient ambient estimate for the terminal portion of transport is thus ∫ W T L_miss = O(V Z_top), which is still open. No claim that pointwise terminal capture ensures this globally.
