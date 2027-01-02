# The actual local knit event and Wilson projector comparison

Status: source-level mathematical derivation. Candidate Lean only; no new native full replay and no grading credit. No physical mass-gap premise.

## Native fold and replica in the same field

Use the original odd-ratio native forest F on ratio G, L=G.count, and the same tag/prediction and normalized noise as in NATIVE_STOCHASTIC_LOCAL_COMPARISON. For a positive fine bond i=(x,a) write y=x+step a. Let U be the incoming actual fine field used by the conditional prediction and W its repaired fine field passed to Skye.portU. In particular W=U on the genuine fixed startup support with all absolute repair flags empty. For later steps, the estimates below require the actual repaired W and U to agree on the full inspected local forest and prediction supports, or a separate error for that difference. No global repair identity is assumed.

Tree.Pines.Forest.bound, hike_lower and hike_root give a path from x to its own embedded parent of length at most 4L. The stays property, together with Lattice.Crossing's centered residue and parent-hop formula, keeps every step within that cell's universal lifted chart. For an odd L and coarse side at least two, assign each cell its centered integral box around an embedded root. In-cell steps in this box have their actual signed increments; when the upper face is crossed the next parent is advanced in the same axis. This chart also works across the periodic representative seam by choosing adjacent lifts. Where the coarse torus is smaller than a required patch, the local weak condition is imposed on the image of the entire lifted patch, not on a single representative box.

Tree.Cut.foldAt is the inverse of the x-to-root transporter. Thus

    gauge(F.foldAt W) W (x,a)
       = travel_W(root(x) -> x -> y -> root(y)).

The folded bond is exactly this path, not a different link action. Length at most 8L+1. Precision.replica on the actual parent-equal/internal bond is 1, on a crossing bond it is V(parent(x),a). Internal endpoints coincide as lifts, and the crossing endpoint is the next embedded root. Compare the two lifted endpoints using the finite path swap-and-cancel proof in NATIVE_STOCHASTIC_LOCAL_COMPARISON. If eps is a bound on the fundamental plaquette chord over every touched plaquette, then

    d(folded_W(i),1) <= 4(8L+1)^2 eps                  (internal)
    d(folded_W(i),Q0(parent(x),a))
        <= 4((8L+1)^2+L^2) eps                        (crossing)

with Q0 the straight length-L root transporter of the same W. Trunk bonds are exactly 1 by Tree.Cut.compress (no weak hypothesis needed on them). Choosing the weak box of radius 20R+2L+2, R=(J+3)L, around the crossing root covers all forest paths, sorted-path intermediate plaquettes and both predictor supports. In an internal cell the corresponding root box also covers all paths. Combine the actual prior prediction bound d(Q_tag,Q0)<=2D with the crossing bound to obtain

    d(folded_W(i),replica(V)(i)) <= C eps + d(V_b,Q_tag(b)),
    C eps = 4((8L+1)^2+L^2) eps + 2D,

where b=(parent(x),a) and D is the actual bound from the preceding packet. All estimates use the same fundamental SU(2) operator chord metric.

## Exact native local knit identity and uniform conditional failure bound

For fixed actual 0<d<firstRadius(group), there is a delta>0 (can choose delta<=1) such that chord(g,1)<delta implies

    exists a, ||a||<=d and group.lieExp(a)=g.

Gauge.Chart.plog_one and plog_diff give continuity of plog at 1, and plog_right holds eventually at the identity in the actual gauge group. The fundamental SU(2) matrix representation is a topological embedding (continuous one-to-one compact into Hausdorff); hence the actual chord ball of some positive delta lies in their common neighborhood. Choose a=plog(mat g). This is a radius for the *actual native* knitHere hypothesis, not an assumed equality of cutoff laws. Apply it to g=folded_W(i) replica(V)(i)^(-1). Native Skye.Knit.knitHere implies exactly portU(i)=folded_W(i), hence Skye.Hark.seine(i)=W(i) after undoing the same fold gauge. See ActualSmallGraft candidate for the pointwise identity.

Under the true independent one-bond conditional noise at t=beta*kappa>0, define Z_t as in the previous note. Differentiation under the bounded radial interval gives -(log Z_t)'=E_t r<=3/(2t). Integration from t/2 to t yields Z_(t/2)/Z_t<=2^(3/2). For chord>=s, r>=s²/2, therefore

    Prob_noise{chord>=s} <= (Z_(t/2)/Z_t) exp(-t s²/4)
                        <= 2^(3/2) exp(-t s²/4).

No lower bound on an unnormalized partition function or full path probability is used. If the local deterministic crossing cost C eps <=delta/2 and the internal cost is <delta, then a local crossing failure is contained in the event d(V_b,Q_tag(b))>=delta/2. To handle a finite set X of fine bonds, take B_X the *distinct* coarse crossing bonds of X. A union bound gives, for every tag,

    Prob{not all i in X have seine(i)=W(i)}
       <= min(1, |B_X| 2^(3/2) exp(-t delta²/16)).

The same bound holds for the actual conditional mixture by its normalized tag weights. No independence across different fine bonds sharing the same coarse crossing is presumed. The event requires only the finitely many crossing bonds of X, not every bond of the lattice. If beta, delta or weak eps are selected scale-dependent, the estimate retains those actual values. Nothing claims that the required weak condition has probability tending to one.

## Native finite Wilson band gives conditional projector locality, not a state estimate

Do not reproduce the spectral approximation unnecessarily: YM.CF.Lattice.Local.locality already proves the stronger exact-source entry comparison. For two admitted fermion link fields U_f,V_f with PlaqBound R (1/60) at the same cut,

    if Agrees(within x (1+2k)) U_f V_f, then
    ||projector(H[U_f])_(x,a),(y,b)-projector(H[V_f])_(x,a),(y,b)||
        <= 512 (511/512)^k.

This is the native finite regulator Wilson-kernel band, not physical mass gap. It is proved through approximateLocal and cost_approx, both direct native operator theorems. Paper.Step02.plaq_regular supplies the band on literal regular fields. On the original native cut and same representation, apply the theorem directly to links W and links(seine W V). The raw fine bond set X must contain both fine positive edges of each doubled straight link whose two fermion endpoints belong to within x (1+2k). Paper.Index.links_is identifies these doubled native links with the literal fermionLinks. The pointwise knit identities on X imply exactly the Agrees premise even at the periodic seam. No gauge-fixing difference is inserted in the Wilson kernel, since seine undoes foldAt.

Consequently, conditional on both fields admitted and the weak deterministic support hypotheses, the projector entry comparison holds on the local knit event, independently of all links outside the patch. Equivalently integrate the difference times the indicator of the admitted-field event: the good local event contributes at most 512 rho^k; the complement at most 2 times the above failure probability because both admitted projectors have norm <=1. This statement does not condition the probability measure on an arbitrarily small admitted event. It bounds the unnormalized indicator-weighted expectation under the original conditional law and does not give a bound on inadmissible Wilson projectors.

For fixed k and L the number of inspected crossing bonds has a volume-independent upper bound (e.g. four times the number of doubled sites in the finite covering patch). One can choose k increasing only if the corresponding larger weak region and local crossing cost remain controlled. Neither the global number of bonds nor a global all-link success probability has entered.

**Remaining source gap.** This is an entrywise regulator projector comparison. It does not automatically bound a normalized determinant-line phase, normalized Fock vacuum or relative-state coefficients around the graft. The relative basis expansion in the preceding packet was globally exact but had dimension-dependent coefficient bounds. A genuine local relative-state reconstruction still needs a local expansion with uniform weighted norm estimates plus control of the actual non-small region with the same physical marked law, including its normalization. One cannot infer that from the Wilson band or use global all-link smallness as a substitute.
