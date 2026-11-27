# Minimal separated native magnetic source slice: equal action, opposite mark

Pin #53 9862aa2a5fe6493ebf35960501100dab6570dc5f,
ward_ensemble/ward_sample.py L23–43 native AP shifts/orthogonal projectors,
L67–89 measured source, sink and orientation, wilson_gauge.py original
four-cyclic-leaf curvature. Use N6, a time-zero magnetic origin 0, and
original full-chi spatial sum at t=N/3=2 with ordinary trace C (deck [1,0,0]).
This is one genuine native origin, not replacing the standard four-origin
mean. Gauge-field slice is deterministic; no samples or likelihood change.

All temporal links and all unlisted spatial links are I. Place the rational
link q=(3/5,0,0,4/5) in spatial direction 1 based at (0,0,1,0), and q or
q^-1 based at (2,0,1,0). The source and separated sink clovers lie at
spatial zero; the modified link occurs in exactly one cyclic leaf of
their (1,2) clover as inverse. Hence their only nonzero plane at those
sites is F_o=−(2/5)e_z and F_s=−s(2/5)e_z, s=±1. No other sink site
can be reached in two axial hops. The two modified links are separated
by two temporal steps and share no plaquette; all 12 changed plaquette
prices equal 2/5 in both fields. Actual Wilson S=24/5 for both, not
only equal leading action. Within the family with all other links
identity this uses the minimal two nontrivial links: at least one at
time zero is required for a magnetic source, and it cannot enter any
time-two full clover leaf on the native support (times 1–3).

Write D=mu I−H, mu=m+4. Native spin-complementary ± projectors make
each directional pair have norm <=1, so ||H||<=4. Source to sink first
appears at Euclidean length two: exactly the two reverse temporal hops,
without crossing the AP seam, carry P_+=(1+gamma0)/2 and identity colour.
(The other route around time needs at least four hops.) Bivector
Gamma12 commutes with gamma0 and squares to −I. Therefore the original
Wick minus yields native chi trace coefficient
 −tr[Gamma12 P_+ Gamma12] (F_s·F_o) = s 8/25
in front of mu^-3. The orientation-correct sign of the raw mark is
unchanged by oriented Pf for m>0, where the Pf is positive by
accretivity and continuity from large positive m.

For the full spatial sink, exact original clover enumeration yields
source norm² 16/25 and sink concatenated Frobenius norm² 128/25; their
product of norms is <2. Resolvent geometric tail from length >=3 has
operator norm <=4³/[mu^4(1−4/mu)], hence all terms beyond leading in
mu³ times native mark are bounded by 128/(mu−4). At the exact finite
mu=512 (bare m=508), this is 32/127<8/25. Thus both opposite complete
fixed-field native signs are strictly certified, not just symbolic
opposite asymptotic terms. This is deliberately outside the small B08
mass window and is not evidence of sign at any critical mass.

Conclusion: identical action weights and local clover magnitudes,
or previously calculated positive/negative restricted temporal Wick
cavities, cannot determine the sign of even this native magnetic
marked field integrand. Its relative transported clover direction is
essential. To infer an actual signed Haar integral from restricted
separators requires a common integration law, all shared variables
with ordered mark contractions and rigorously bounded complement.
No ensemble or actual B08 D/B sign follows.

Replay: python3 native_magnetic_slice.py.
