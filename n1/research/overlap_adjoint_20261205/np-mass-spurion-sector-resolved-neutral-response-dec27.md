# Exact sector-resolved mass-source response of a neutral physical Q-action reader

27 December 2026 UTC. Research only, no grade or intrinsic flat correction. This supplements np-massless-theta-cubic-gram-neutral-kappa-dec27.md and np-fixed-physical-scheme-absolute-obstruction-dec27.md. Exact original occupied exterior source convention Occupied(1),(5), blob 72170af7001bbbb355ebe1409d7f09eb4df5b1f1; signed integer index nu=N_+−N_−, trivial imposed center nu∈4Z; corrected common axial anomaly blob d517f1289ea54951a6948ee0fa24ee3da62a02f3. Use the orientation theta weight exp(i theta nu/4). No division by a fixed-background vacuum Pfaffian. Opposite orientation flips theta throughout.

## 1. Exact finite-cutoff mass-source spurion identity

At the actual fitted massless regulator introduce two independent even square-zero mass source marks on fixed disjoint compact profiles, M_i^sigma = integral(profile_i times a pure raw chiral mass bilinear), sigma=+1 or -1, charge 2 sigma. These are source derivatives at the massless point, not a refitted massive regulator. Let W be a fixed raw centered exterior word of charge k, with any bounded gauge-only factors, or an exact sum of such words by homogeneous charge. Define Z_theta(W;s) by the original complete Haar/Berezin integral with source product exp(s_1 M_1+s_2 M_2). For additional finite marks use the same definition. Coefficient of any monomial of mass marks vanishes unless total raw charge equals nu, including accidental singular strata because every kernel slot must be saturated. Therefore, algebraically at finite N,

 Z_theta(W;s)=exp(i theta k/4) Z_0(W; exp(i theta sigma_i/2) s_i).

The subscript 0 on the right sets theta=0, not mass sources to zero. The exact normalized functional omega=Z(W;s)/Z(1;s) obeys the same identity because Z_0(1;0)>0 and its formal unit inverse has a well-defined constant. This is a polynomial/formal-unit equality (analytic in a possibly cutoff-dependent neighborhood if marks are ordinary complex parameters). No fixed-mass continuum change of coupling is claimed. A mixed source column must be transported in all its raw charged components, not assigned a pure integer charge merely because it has fixed Z4 charge.

## 2. A neutral connected susceptibility isolates one topological sector

For k=0, a single chiral mass coefficient is exactly zero: nu=±2 is disallowed. At second order, same-chirality mass marks require nu=±4; opposite-chirality mass marks require nu=0. In particular, take W neutral and omega_0(W) nonzero. With unnormalized coefficient superscript (nu) denoting the actual restriction to that fine overlap index sector and theta=0 weights,

 d_1 d_2 log omega_theta(W;s)|_{s=0}
 = exp(i theta(sigma_1+sigma_2)/2) [
 Z_0^{(nu_*)}(W M_1 M_2)/Z_0(W;0)
 − Z_0^{(nu_*)}(M_1 M_2)/Z_0(1;0) ],
 nu_*=2(sigma_1+sigma_2).

The logarithm here is the formal normalized log about a nonzero value; no branch choice affects the second coefficient. Both numerator and denominator come from the same original integral. All one-mark terms vanish; no factor 2 for independent labels. Taking identical ordinary masses would introduce the familiar factorial when differentiating two equal marks. For same sign this is the precise first potentially nonzero charged-sector response of a neutral reader; in the trivial fine-index sector every such same-sign two-mark term is identically zero. This remains true if the actual |nu|=4 stratum has zero measure or does not occur: then the entire coefficient is zero. At arbitrary order at least 2|h| chiral mass marks are necessary for a neutral word in sector nu=4h. This gives a source-degree selection, not an asymptotic estimate.

## 3. Apply to fixed physical reader H_F

Freeze the mass-zero source stencils and their numerical normalizations, and use neutral raw representatives of the three physical separated readers G=G_O, B=opposite-chirality mass reader, A=axial-current reader, as in the fixed MOM ratio H_F=G B/A. The statement applies exactly to these finite raw neutral readers; if a high source column has mixed integer charges, use the declared full theta transport and verify the pure-neutral input for the reader before applying the sector assertion. Assume all three nonzero at zero marks; engineering constants do not affect the logarithmic derivative. Write unnormalized values Z_G,Z_B,Z_A and Z_v for the vacuum. Then H=Z_G Z_B/(Z_A Z_v) times fixed constants. For independent same-sign marks,

 d_1 d_2 log H_theta|_0 = exp(i theta sigma) [
 Z_G^{(4sigma)}[M_1 M_2]/Z_G
 + Z_B^{(4sigma)}[M_1 M_2]/Z_B
 − Z_A^{(4sigma)}[M_1 M_2]/Z_A
 − Z_v^{(4sigma)}[M_1 M_2]/Z_v ].

This is four complete unnormalized measured coefficients with exactly one common vacuum subtraction; independent fixed source supports avoid the automatic local coincident extension, but all retained-source transports and mass contact prescriptions still require actual verification for a continuum limit. Independent mixed signs give the same exact expression in nu=0 without a theta harmonic. A joint positive result with nonzero same-sign coefficient would demonstrate a genuine nontrivial topological *mass response* of this fixed neutral normalization ratio. It would not prove a nonzero neutral massless kappa correction: the latter is itself theta-neutral, whereas this is a derivative with respect to chiral mass sources. The actual signed numerator differences can cancel even if sector coefficients are nonzero; no nonzero claim is made. For an actual continuum result one must show the physical source normalization, local profiles, and finite volume/cutoff order carry the difference with its own uniform bounds. No use of an independently normalized fixed-index sector.

Exact independent rational checker np_mass_spurion_oracle_dec27.py: 2916 cases, two signs, unrelated vacuum/A/B/G coefficients; explicit truncated Laurent-charge polynomial formal inverse; all second coefficients and theta harmonics agree. This is exact finite algebra only. The useful next calculation is a common-source conditional normalized two-mass-mark sector coefficient on actual same physical trajectories, separated from the neutral all-orders comparison.