# Stop the source-dependent auxiliary variation at the mesoscopic match

Independent OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Clarification/repair to np-trace-fixed-box-absolute-leading-tangent-theorem-candidate-dec27.md §§2–4, requested by independent root audit. Research only; not a new grade. Exact sources prior note's pins, especially Stationary §1, Trajectory §§1–2, Integrand §1, Rectangular (2), Connected (2)–(3), Trace action (18)–(19).

## 1. Exact finite transfer chain, preserving original saturation

At finite cutoff N and period d, let H_N be the actual microscopic unnormalized ket density of the original gauge and occupied construction. Fix its physical target δ^0 and abbreviate b_N=∂δ β_N(δ^0) (this b_N is a tangent coefficient, unrelated to the localization radius; below use τ_N=b_N to avoid notation collision). For two independent commuting square-zero variables ε,η set
    H_N(ε,η)=exp[−ε τ_N P_N(f)−η τ_N P_N(g)] H_N,
with τ_N=β_N' evaluated at δ^0. The restored microscopic constant can alternatively be retained; its derivative is a field-independent local scalar and has no mixed log contribution in this linear source convention. No δ second derivative is taken.

A single blocking map ℒ_s(ε,η) from s+1 to s is the actual gauge integration with a normalized conditional compact bond law (profile tangent in its coupling allowed), predictor/tag/repair probabilities normalized, and the actual linear occupied transfer, followed by the site-diagonal wave. These maps are linear on the incoming ket (gauge histories as arguments), even though the later representation as local exponent + packing is nonlinear. For each fixed incoming configuration and ket, integrating the normalized next gauge law and applying the outgoing filled bra gives the SAME incoming filled-bra functional. This is Stationary §1/Trajectory §1 and Rectangular (2) (bra preserved on every wedge), and the site-diagonal wave was proved to preserve it on EVERY ket. No inverse of the physical overlap matrix or nonsaturated vacuum determinant is used. The identities hold also with any original measured/source word already applied at the microscopic end. Thus they preserve all original saturation/contact coefficients, not merely normalized vacuum partition.

For the mesoscopic stop t=q+2K use a parameter-dependent auxiliary map only for transitions s+1→s ending at s≥t. For s<t set its auxiliary law to the actual fitted unperturbed map, independently of ε,η. Explicitly define
    U_s(ε,η)=ℒ_s(ε,η) for t≤s<N,
    U_s(ε,η)=ℒ_s(0,0) for 0≤s<t.
All support/repair/predictor thresholds stay fixed. For s≥t take physical profile tangent τ_{s+1} f,τ_{s+1} g on the normalized outgoing predictor bonds (the noise coefficient is the input coupling β_{s+1}), and z_s' f,z_s' g on actual outgoing wave slots. Other local changes that are just alternative Gaussian comparison parameterizations or additive counterterms are exact representations of these maps, not extra physical insertions. At s<t choose none of those source-dependent parameter changes: every such representation is the original unmarked one.

The full source partition is identically
    Z_N(ε,η)=L_0 U_0(0)⋯U_{t−1}(0) U_t(ε,η)⋯ U_{N−1}(ε,η) H_N(ε,η),
where L_s denotes integration over the remaining level-s gauge/tag variables and the filled bra. To verify, use L_s U_s(ε,η)=L_{s+1} successively, regardless of which profile-dependent maps are chosen. The result equals L_N H_N(ε,η). It is valid before source coefficient extraction, on the common finite cutoff, including if the original input ket carries other centered or ordinary physical words and their exact incident contacts. In the latter case apply them before the auxiliary chain as in Startup(1) and Rectangular(2). Only separated price-density marks are needed for the present Gram.

Consequently one is FREE to stop the source-dependent auxiliary re-expression at t; below t the exact ordinary unmarked integration propagates the actual source-marked array. Freezing below t does not mean freezing the physical source or erasing its mixed term at t.

## 2. Derivative chain in raw kets and in local marked representation

Write the finite map jets
    U_s=B_s+ε B_s^f+η B_s^g+εη B_s^{fg},
and incoming raw ket jets V_{s+1}=V^0+ε V^f+η V^g+εη V^{fg}. All source variables even. The exact product rule gives
    V_s^0=B_s V_{s+1}^0,
    V_s^f=B_s V_{s+1}^f+B_s^f V_{s+1}^0,
    V_s^g=B_s V_{s+1}^g+B_s^g V_{s+1}^0,
    V_s^{fg}=B_s V_{s+1}^{fg}+B_s^f V_{s+1}^g+B_s^g V_{s+1}^f+B_s^{fg} V_{s+1}^0.           (A)
There is no factor 2 or sign in the cross terms. At s<t all B_s^f,B_s^g,B_s^{fg} are zero by construction. The incoming two-label ket coefficient at N is the original product τ_N² P_N(f)P_N(g) H_N, not itself connected; connected extraction happens only after the actual source-dependent integration.

Let A_s^I denote the corresponding local source exponent/exceptional packing jet and scalar coefficients under the actual representation algorithm (Connected §1–3). Its finite-degree recursion is
    A_s^f=T_s A_{s+1}^f+F_s^f,
    A_s^g=T_s A_{s+1}^g+F_s^g,
    A_s^{fg}=T_s A_{s+1}^{fg}+Q_s(A_{s+1}^f,A_{s+1}^g)
       +R_s^f(A_{s+1}^g)+R_s^g(A_{s+1}^f)+F_s^{fg}.                  (B)
The scalar versions of T,Q,R,F are kept as usual. T is the ordinary linear marked map and Q the ordinary joint connected two-mark coefficient of the original unmarked map, including marked packing restoration and same-history Wick. F^f,F^g are first explicit source-dependent map derivative operands (weighted compact-noise law, compatible covariance/ratio comparison when used, local wave, and exact derivative representations of fitting normalizations). R^f(A^g) is the cross derivative of that explicit parameter dependence with one incoming mark, including its action on all actual coefficient factors and scalar extraction; same for g. F^{fg} is the mixed connected coefficient of the explicit profile-dependent transfer on an unmarked incoming density. These definitions are the chain rule for the exact nonlinear output representation of (A) at first/mixed order, not a replacement of its signed exterior transfer by a product of marginal averages. In particular B_s^{fg} in (A) and F_s^{fg} in (B) are not the same object: the latter includes the connected subtraction of first-order terms and induced packing corrections. At s<t all F and R vanish identically and (B) is exactly the original Connected(2),(3) recursion.

At s≥t, the derivative list and pointed bounds of the candidate theorem apply to F,R: every operand or mixed connection retains its original root, dependency window, complete actual masks, and any preexisting marks. Normalized reference comparison variation is paired with its exact compensating likelihood; its diagonal scaling preserves zero cross-window covariance. The mixed compact-noise log term at disjoint physical bond roots is zero; a mixed local wave log term at distinct sites zero; the mixed Gaussian precision chain carries actual f and g endpoints. The only nonzero F^{fg} and R^f(A^g) after connected extraction have support descendants reaching BOTH physical profile supports, up to the fixed actual read margins. This follows directly from the two connected sums: if the root/support groups are disjoint, factorization at fixed actual geometry and conditional integration makes their connected logarithm coefficient zero. The differentiated operations preserve that factorization (the diagonal scaled covariance preserves exact zeros, and the local wave derivative is a rooted site insertion). Consequently those explicit source-dependent forcing terms are accounted for in the high-tail recurrence with the same spare cover. Their absolute weights are the pointed one/two derivative majorants from prior audit, with no independent sampling. The high-tail induction must include these R and F terms, not just Q.

## 3. Stop tangent comparison and propagation below t

At s≥t compare A_s^f to the rooted derivative D_s(f) of the actual fitted unmarked family, using the exact homogeneous chain derivative at h=1. The first identity of (B) includes F_s^f, so subtraction yields the candidate theorem's error recurrence
    E_s^f=A_s^f−D_s(f)=T_s E_{s+1}^f+B_s(f),
where B_s(f) is the entire profile-root discrepancy, with the explicit weighted gauge corrections and additive conversion shifts. At N initial derivative is the actual microscopic price −τ_N P_N and the same startup local tangent plus its root-profile error. The corresponding g recursion holds. The first-moment estimate and parity-neutral Step transfer produce the bound at t and q previously derived.

Compare the actual source jets AT t to a second start with exactly the two independent stop fitted derivative marks D_t(f),D_t(g) and zero mixed effective exponent/packing jet (their ordinary product is still present in the marked exponential). At t the two first-order differences are high-tail errors. The actual mixed effective jet is exponentially small in profile separation by the high-s version of (B) including all R,F forcings, not assumed zero. At s<t run BOTH actual and comparison through the SAME U_s(0), same fitted unmarked density and same integrated coefficient family. Thus their difference recursion is now:
    Δ_s^f=T_s Δ_{s+1}^f,
    Δ_s^{fg}=T_s Δ_{s+1}^{fg}
       +Q_s(Δ_{s+1}^f,A_{s+1}^g)+Q_s(widetilde A_{s+1}^f,Δ_{s+1}^g)
(and the scalar analogues). The second identity is exact for the bilinear Q convention; if using symmetric polarization, maintain both orders with their prescribed coefficients. No external F,R remain below t. This is precisely the regime where normalized Step transfer controls the first difference and Connected/Short's pair difference recursion applies. It also fixes the potential oversight of using an ordinary unmarked difference recursion while the explicit source-dependent auxiliary laws continued varying below the stop. If these laws were not frozen, additional R,F derivative terms would indeed have to be retained. Freezing is justified by the finite partition identity in §1, not an approximation.

At the stop, D_t(f) includes −τ_t S_cl,t(f), plus the derivatives of its actual fitted regular and exceptional arrays and recorded scalar. Its physically scaled comparison coefficient for the original P_N is +τ_t/τ_N (two minus signs cancel for the pair). The actual first auxiliary input β_{s+1}' and output tangent β_s' are NOT set equal in the identity: the reset/tangent chain uses the actual derivatives and all local corrections. Trace (18) gives
    398/399 ≤ τ_s ≤ 400/399,
    |τ_N−τ_t| ≤ [399(1+log x_t)]^-1,
uniformly in N≥t. So τ_t/τ_N→1 as t→∞ on the retained cutoff/period history. The β_q scaling of the final connected Gram is a fixed scalar at the original target, not differentiated. Any apparent β_N'' term is an artifact of taking the homogeneous δ-family second derivative, which is NOT our two-source convention: the physical bare source is linear with τ_N frozen at δ^0, and the auxiliary profile family can use linear local input coupling and wave parameters while its normalization terms supply the actual mixed derivatives explicitly included in F_s^{fg}. At finite cutoff
    ∂ε∂η log Z_N(0,0)=τ_N² ω_N^c(P_N(f);P_N(g)),
with no β_N'' and no extra β_N/β_t factor. The stop model may then use β_q-scaled marks and covariance, multiplying both connected values by β_q²/τ_N² at the end.

## 4. Status

This is an exact finite-map-chain repair of the mesoscopic stop comparison, compatible with all original saturation and contact prescriptions. It makes the ordinary Connected/Short recursion below t legitimate, and lists the high-scale mixed forcing terms that must not be dropped. It corrects/clarifies the earlier candidate theorem rather than changing its claimed constant. The shared-label first/two-source rooted bounds in the high-scale part and the terminal free-model comparison still require the independent scientific review of the candidate theorem. No accepted absolute anomaly coefficient or canonical score change is asserted.
