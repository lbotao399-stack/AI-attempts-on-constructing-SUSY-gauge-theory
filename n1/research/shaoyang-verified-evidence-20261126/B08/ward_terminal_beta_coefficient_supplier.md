# B08: exact candidate local coupling supplier and what the original source does not identify

## Evidence boundary

The pinned [PR158 §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L318-L338) names the real terminal coordinate of the complete blocking construction and explicitly does not assert an interacting supplier. Its §6 says that exact transport and final integration preserve the original source identities, with differentiated kernel normalizers included. The [local pinned-input review](ward_real_input_audit.md) has no normalization map, local projection of terminal action, or computed terminal jet. In particular the bare Wilson plaquette coefficient is not an extractor on the terminal law. There is no pinned identification of the terminal coordinate with the conditional plaquette contrast below.

**Non-identifiability from the identities alone.** Write an admitted hypothetical zero-source terminal scalar density in a chosen reference convention as (q(V)=exp[-B P(V)-R(V)]). If no rule on the plaquette direction of (R) is fixed, then for any real function (f(\beta,m)),
$$
 B'=B+f,\qquad R'=R-fP
$$
gives literally the same terminal density, Ward statistics, and source transport. Even positive \(B'\) on any bounded temperature rectangle can carry arbitrary prescribed local slope by taking a sufficiently large intercept. Likewise a parameter-dependent reference density can change a plaquette coefficient without changing the underlying law. Thus exact original Wilson responses and even an exact normalized blocked integral cannot by themselves lower-bound the original coordinate's slope or provide its target face signs. This is not an obstruction once an actual convention for the coupling coordinate and remainder is pinned. In particular it does not show that a real projected slope vanishes or a blocking map fails.

## An exact bridge *if* the original convention pins a terminal plaquette contrast

Fix (P(V_+)-P(V_-)=\Delta>0), independent of bare parameters. Interpret (V_\pm) as named terminal field configurations in a fixed reference and gauge/holonomy chart, not independently changing endpoints (which would give additional terms). For a fixed complete history let the actual unnormalized scalar endpoint weights be
$$
 q_j(\beta,m)=\int \exp(-\beta S_W(U)/4) w_m(U) K_{\beta,m}(V_j\mid U)\,dU,
 \qquad j=+,- .
$$
This is a schematic sufficient representation, not a claim that the actual terminal effective source algebra factors this way. If it does not factor, take the scalar zero-source integrand of the exact history and use its signed differentiated integrals directly. The product kernel notation must include actual scalar compensations, frozen gauge conventions, blocking stages and their normalizers, not just a one-step unnormalized transition. Require strict positivity of both scalar endpoint weights before logs. This is not implied by positivity of their integral over terminal fields in a signed Pfaffian ensemble.

If the unnormalized terminal effective action has exactly the above decomposition with positive (q), set (r=R(V_+)-R(V_-)). Then
$$
 B=\frac{\log(q_-/q_+)-r}{\Delta}.
$$
A terminal action normalized globally gives the same contrast; any scalar independent of (V) cancels. Thus face intervals need only two same-history outward enclosures for (q_-/q_+) and (r), or directly for their combined logarithmic contrast. With (0<l_j\le q_j\le u_j) and (r\in[r_l,r_u]), the enclosure is
$$
 \frac{\log(l_-/u_+)-r_u}{\Delta}\le B\le
 \frac{\log(u_-/l_+)-r_l}{\Delta}.
$$
If the reference convention itself declares contrast-orthogonality for (R) then (r=0); do not drop (r) merely because it is called an irrelevant remainder. For multiple frozen field tests a linear functional normalized on (P) and vanishing on constants works identically, but its matching with the actual coordinate still needs a theorem. Face inequalities compare this scalar on each whole mass segment, not just two masses.

For a slope with respect to the bare (\beta), define the terminal-conditioned normalized signed statistics
$$
 E_j[S_W]=\frac{\int S_W e^{-\beta S_W/4} w_m K_j}{q_j},
 \qquad
 C_j=\frac{\int e^{-\beta S_W/4} w_m \partial_\beta K_j}{q_j}.
$$
These use the actual signed finite-cutoff law, including weighted derivatives, and avoid dividing pointwise by a kernel that may vanish. At fixed bare mass and fixed endpoint charts one obtains the exact local supplier
$$
 \Delta B_\beta=\frac{E_+[S_W]-E_-[S_W]}4+C_--C_+-\partial_\beta r .
$$
The common bare normalization cancels in the difference, but the (U)-dependent kernel normalizer generally does not. For (K_j=\widetilde K_j/Z(U;\beta,m)), differentiation gives both \(\partial_\beta\widetilde K_j/Z\) and \(-K_j\partial_\beta\log Z\). A (V)-independent normalizer can still have different terminal-conditioned expectations and therefore cannot simply be canceled. A (\beta)-dependent density split/reference action contributes through its true derivative as in PR158 §6. An endpoint slope is certified if the lower outward action difference divided by 4 exceeds the upper envelope for the kernel-score difference and remainder derivative, with a strict gap; integrating a uniform lower slope still also needs a calibrated output value to locate a fixed target. Fixed-**output** Ward uniqueness additionally requires the separate mixed ratio from [branch composition](ward_branch_composition.md), not just (B_\beta).

Even a positive microscopic probability law cannot give the required sign from bounded action alone. For a two-input normalized example with actions (S_W(a)=0,S_W(b)=4), static kernel (K(V_+\mid a)=3/4,K(V_+\mid b)=1/4), other outputs the complements, and (w_m=1), put (x=e^{-\beta}). Then (q_+=(3+x)/4,q_-=(1+3x)/4), and
$$
 \partial_\beta\log(q_-/q_+)=-\frac{8x}{(1+3x)(3+x)}<0 .
$$
Swapping endpoint kernels reverses the sign; an input-independent kernel gives zero. This demonstrates insufficiency of the abstract exact-normalized transport premise alone, not failure of the original SUSY blocking map. It is not a gauge simulation.

## Shortest missing source object

Get the one **operative terminal coordinate projection with normalization on the full admitted history**, including its treatment of remainder and reference measure (an exact extractor expression or pinned code plus matching proof). If it is the contrast above, the shortest face-statistics export is two protected terminal scalar values, their same-history positivity and contrast remainder, all as outward intervals over each face segment. If it is a different projection, replace the statistics accordingly; do not retrofit a plaquette proxy. For the stronger slope export request (q_j), signed action insertions, differentiated compensated kernel insertions and the projected remainder derivative. No derivative statistics are required merely to prove two coupling face signs. No actual endpoint weights or slope are available in the checked sources.
