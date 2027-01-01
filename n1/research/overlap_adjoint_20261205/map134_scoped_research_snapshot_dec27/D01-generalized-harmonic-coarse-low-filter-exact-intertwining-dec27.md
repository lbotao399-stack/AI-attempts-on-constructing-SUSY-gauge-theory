# Exact generalized harmonic coarse low-filter comparison at physical scale (no accumulated end constant)

Signed 947_breaking_scope, Dec27. New exact deterministic operator bridge for actual regular observation source (and any common regular+retained observation). Uses original frozen p0 at expectation stage, literal H=D†D, no coarse Wilson guess. Conditional on actual high-complement gap and physical normalized source moment in **same energy-adapted reconstruction**; identifies precise independently testable supplier. Does not infer from growing thin means (counterexamples remain) or solve actual regular Cobs_r.

## 1. Actual positive Schur and generalized metric coordinate
Fix any actual gauge-history observation Q coisometric, spin/chirality compatible as appropriate (can combine regular and retained defect rows; Q may be adaptive). Let P=1−Q†Q and assume high gap P H P|ran P≥γ² I. On p0-positive stratum, define embedded high Green G=P(PHP)^-1P, norm≤γ^-2. Exact harmonic lift L=Q†−G H Q†, QL=I, and U=L J^-1/2 isometry, J=L†L≥I. T=U†H U≥0 coarse generalized energy (NOT a new Wilson operator). Set
 A=U†, B=J^1/2 Q, R=A G.
Complete Schur identity I=LQ+G H gives A=B+R H and ||R||≤γ^-2. Harmonic orthogonality U†H P=0 gives T B=A H. Therefore
             T B−B H = R H².                                  (1)
This is an exact ORDER-H² intertwining of generalized coordinate B, stronger than naively A or Q. On physical E=1_{|D|≤q} (or subband), ||B E||≤1+q²γ^-2. No bound on ||L|| or thin frame end products enters this spectral relation.

## 2. Exact regularized observation vector and low spectral comparison
For actual positive operator regulator C_q=(H+q²I)^-1 (original massless p0 unchanged), G_q=P(PHP+q² I)^-1P, L_q=Q†−G_q H Q†. Exact B_obs,q=C_q−G_q=L_q (Q C_q Q†) L_q†≥0, and
 C_q^-1/2 B_obs,q f=C_q^1/2 Q† L_q† f.
Thus actual observation contribution to physical band is
 Z_obs=E C_q^1/2 Q† y=(B E C_q^1/2)† y', y=L_q†f, y'=J^-1/2 y.
There is NO assumed commutation of B_obs with E. All form identities hold at original same history. At singular p0-zero strata use original undivided source estimates; expectation only p0>0 here.

Resolvent integral for inverse square root, using (1):
 (T+z)^-1 B−B(H+z)^-1=−(T+z)^-1 R H²(H+z)^-1.
Let z=q²+t, integrate (1/π)t^-1/2 dt over t≥0. On E≤q², ||H²(H+z)^-1 E||≤q^4/z. Since ∫₀∞t^-1/2/(q²+t)^2 dt=π/(2q³),
 ||(T+q²)^-1/2 B E−B E C_q^1/2||≤(1/2)γ^-2 q.        (2)
No difference of high spectral projectors or physical gap needed. 

For any η>0 put P_low^T=1_{T≤(1+η)q²}, P_high=1−P_low. Sylvester equation from (1) for W=P_high B E:
 T_high W−W H_E=P_high R H_E².
Exact integral solution W=∫₀∞e^{-tT_high} P_high R H_E² e^{tH_E}dt (strict spectral separation η q²) yields ||W||≤γ^-2 q²/η. Thus high coarse leakage is order q², not order q from simple Dirac block relation. With ||(T+q²)^-1/2||≤1/q, (2) gives sharp leading comparison
 ||Z_obs|| ≤(1+q²γ^-2) ||P_low^T (T+q²)^-1/2 y'||
                      +(1/2+η^-1) γ^-2 q ||y'||.               (3)
No arbitrary multiplicative constant per RG step; leading coefficient tends1 for q≪γ. Good even with large lift norm J. This is one direct final-scale comparison, not repeated widening of physical window.

## 3. Exact physical normalized coarse source and quantitative bridge
Let observation nominal length h in fine units, a_c=h a; assume actual high gap γ≥c/h with c>0 uniform after whatever genuine regular/defect retention theorem. Define T_c=h² T, q_c=h q (physical cutoff q=a u →q_c=a_c u), and ACTUAL generalized coarse raw source
         f_c = h² J^-1/2 L_q† f.
Equation (3) exact becomes
 ||Z_obs|| ≤h^-1 (1+q_c²/c²) ||1_{T_c≤(1+η)q_c²}(T_c+q_c²)^-1/2 f_c||
                + C_η c^-2 q ||f_c||.                         (4)
The additive leakage now has fine q, NOT a factor h q or γ^-2 q, because source normalization cancels h². For fixed final physical spacing a_c (and fixed physical volume), actual same-history source theorem suffices:
 E0 ||f_c||² ≤C_{a_c},
 E0 ||1_{T_c≤(1+η)(a_c u)²}(T_c+(a_c u)²)^-1/2 f_c||² ≤C a_c²       (or with physical u power).
Then (4) gives E0||Z_obs||²≤C a²+C a²u² with fixed chosen a_c; dyadic first-inverse physical shell yields O(delta) actual normalized variation. If retained coarse space dimension fixed and actual **full** coarse weighted inverse moment E0<f_c,T_c^-1 f_c>≤C a_c² established, stronger suffices. The target is on f_c and T_c in this SAME energy-adapted observation, not separately normalized native fields. No averaging gauge field independent of f_c. One can also use smooth filter instead of projector in coarse bound, but not needed if a_c fixed and fully normalized finite rank.

Regularized source transform is close in OPERATOR NORM to harmonic isometric one:
 L_q−L=q² G_q G H Q† and G H Q†=Q†−L. Hence
 ||(L_q−L) J^-1/2||≤2 q²γ^-2,
 ||L_q J^-1/2||≤1+2 q²γ^-2.
This removes potentially huge raw lift norm from normalized coordinate (J metric essential). But multiplying by h² and acting on actual curvature-dependent f means ordinary op norm≤1 alone is insufficient to prove f_c physical moment: it only gives ||f_c||≤h² poly. Need actual source averaging/transport. At flat reference Gaussian curvature model E(ff†)≤C a⁴ I gives E||f_c||²≤C h⁴ a⁴ dim Q= C a_c⁴ dim Q (bounded final dim), so physical source scaling natural; cannot insert this independent covariance under interacting original p0.

## 4. Scope: common reconstruction with retained defects; exact remaining native bridge
If Q=S regular observation alone and complement contains rare tiny Schur directions, γ≥c/h fails; cannot use (4) directly for that isolated Cobs. Instead choose common reconstruction Q containing regular observations PLUS retained actual defect rows so complement has true high gap; then exact C_q=G_q+B_obs,q controls full observation contribution rather than unjustified comparison of Cobs vector from S to larger Q (PSD domination alone doesn't compare projected vector norms). Retained defect part of coarse source moment must be separated through true common-history Schur/source decomposition (previous rare shell estimates can be used if exact correspondence). Thin Q_h deterministic all-admitted high gap false by previous explicit Cartan/BPST examples; any final reconstruction needs actual stochastic regular hierarchy or genuine source-weighted exceptions. This note is conditional on high gap and source theorem, not claim those suppliers given.

Precise missing regular source supplier: on common reconstruction, show h² J^-1/2 L_q† f is actual native physical normalized coarse current plus a source-weighted error small in the SAME T_c low covariance, with full original raw/contact/physical wave factors (potentially using actual compatible rectangular transport and RG weak coefficient). Also show T_c resolvent/pair observation norm bounded under original p0 for those coarse rows. The exact B→T low filter (1)–(4) removes the need for informal spectral window preservation or multiplicative end norm. Previous actual auxiliary occupation ratios bound native fixed terminal rows, not this J-normalized harmonic lift; a quantitative matching is genuinely needed. No source covariance assumed, no grade.

