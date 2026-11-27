# True Wilson cross moment and event-conditioned full native Kbar improvement

Use the two true neighboring q,r links, all-T exterior, fixed marked V, AP N6→2, m=−1/2592, β=8 and independent z=log2 as c15_pair_wilson_marginal_odds.md (27d76b7e026404fd7d4bc74dc87f73b2ca00036ff7d90fdc2990d94feaf612b8), and original native incidence and per-tag Kbar upper in c15_native_q4_event_atten.md (9910e85bcb6525137cfe47f6288ebc80b76bfb2974b174ea5d3470552aeb44cf). No sampling, whole seven-star, Calendar or diagnostic signed denominator claim.

For exact coupled W law ν with W=8q·r+40T·q+40T·r let B_q={|Re q|>1/4}, B_r similarly; A=(B_q∪B_r)^c. Write d_q=||q−T||, etc, x=Re r, y=T·r. Previous exact nested Bessel marginal yields .0828<g=ν(B_r)=ν(B_q)<.0834. Under the true r marginal the angular factors for bad, good, and x² good after multiplying the Haar sqrt(1−y²) are respectively min(sqrt(1−y²),1/4), max(sqrt(1−y²)−1/4,0), and max((1−y²)^(3/2)−(1/4)^3,0)/3. The chord is sqrt(2(1−y)). All depend on actual y, not an approximate stationary mean.

**Genuine coupled cross moment.** Condition on r; the real q law has Wilson field a=40T+8r, s=||a||=sqrt(1664+640y), and vector mean a/s × Z'(s)/Z(s) by Haar rotation. Therefore the raw numerator for E_ν[d_q²; B_r] replaces Z(s) in the exact good-event marginal integrand by
  2 Z(s) − 2(40+8y) Z'(s)/s = 2 Z_w(w) − (40+8y) d/dw Z_w(w), w=s²/4.
Here Z_w(w)=Σ_{k≥0} w^k/[k!(k+1)!], with Z(s)=Z_w(s²/4). The term uses the actual neighboring conditional tilt, not multiplication of event probability by an unrelated radius moment. Bound this positive difference outward using an upper bound for Z at the right endpoint and lower derivative at the left endpoint (coefficient 40+8y>0). Same 65536 exact dyadic bins and Haar weights from the prior CPU marginal, with the differentiated positive Bessel recurrence. The rigorous outward moment checks are:
 E[d_q;B_q]<.03091,  E[d_q;B_q^c]<.203125,
 E[(Re q)²;B_q]<.008057,  E[d_q²;B_r]<.005573.
All denominators are the same actual normalized coupled Wilson law.

There is also a usable true joint good upper. Conditional on q, r has s≥32 and direction real component magnitude ≤8 |Re q|/32. Its transverse second moment <=1/s (Haar intergration by parts), so ν(B_r|q)≤16 E[(Re r)²|q]≤1/2+(Re q)². Then ν(B_q∩B_r)≤g/2+.008057 and ν(A^c)≥(3/2)g−.008057>.1161. PSD kernel weighted Cauchy from the prior note retains ν(A)≥(1−.0834)². For complement conditional chord, union and true cross Cauchy yield
 E[d_q|A^c] ≤ (E[d_q;B_q]+sqrt(g E[d_q²;B_r]))/.1161 < .452.
For A' = A\C with actual axial exceptional ν(C)<1e−30, ν(A')>.84 and E[d_q|A']≤E[d_q;B_q^c]/.84<.242. Symmetry gives same limits for r. These actual conditional radius expectations improve both prior upper estimates, especially the complement; no independence asserted.

**Native joint Kbar curves on the real broad events.** Insert those two distinct conditional radii into the verified native H2/marked-deficit estimates, with all shared labels still original. Using exact incidence sums Q (all unmarked directed, including temporal) and N (special temporal/marked) from prior notes, E H²≥27−(sqrt(2)/2) Q d; event Bessel positive Jensen gives E Kbar>15.95 on A' and >14.06 on A^c. Deficit ≥20−2sqrt(2) N d gives >15.54 on all A after separately accounting C via its tiny true probability, and >11.676 on A^c. Keep the same exact 11171 pointwise native comparator and attenuation secant 1−D/50 (no swapping roofs/normalizers):
       E_ν[Kbar|A]<7700,        E_ν[Kbar|A^c]<8563.
These are upper-conditioned angular native moments using the genuine joint Wilson reweighting and original shared-tag ancestry. The upper still uses a scalar graph envelope rather than directly evaluating full moments for arbitrary noncommuting q,r.

**Full positive measure.** Retain pointwise true lift .78<L/L(T,T)<25/24. Bound both positive native raw numerators with the same Wilson normalization and complements, using new A' mass>.84, ν(A)<.8839 and ν(A^c)>.1161, with previous valid complementary raw lower/upper replacements. Exact Fraction checks give
          .0072 < Pr_native(A) < 1−.000179.
This improves both ends; it still does not determine actual odds near a target threshold. The unresolved part is the native conditioned Kbar upper slack, not arbitrary Wilson comparison or ignoring the noncommuting angle variation. No samples, no GPU, no remote publication.

Replay python3 -I -B verify_c15_pair_wilson_cross_attn.py, bounded one CPU exact integer dyadic quadrature.
