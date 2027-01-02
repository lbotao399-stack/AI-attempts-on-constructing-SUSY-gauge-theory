# Actual conditional strength attenuation and local joint fermion coefficient variation

Status exact source-level mathematical derivation, no native full replay or gate. The scalar noise factor concerns raw gauge strength alone. The actual outgoing F lambda field depends jointly on gauge and fermion transfer matrices; the explicit covariance estimate below retains that dependence.

## Scalar attenuation under exactly the native noise

Condition on the actual incoming raw gauge field and one of its true StepData tags. Write Q for that tag's predicted coarse bond field, t=beta*K.bind.penalty>0. Native StepData.noise has independent coarse bonds V_b=g_b Q_b with the same central normalized SU(2) density proportional to exp(-t price(g)) relative to Haar. As established earlier, price=r=1-ReTr(g)/2, chord(g,1)^2=2r, r has Haar density (2/pi)sqrt(r(2-r)) on [0,2].

By conjugation invariance E[g] is scalar, and inversion symmetry makes the scalar real. It is m_t=E[ReTr(g)/2]=1-E[r]. In the coordinate x=1-r the Haar weight is even and the exponential tilt is exp(t x); the numerator over x>0 is proportional to x(exp(t x)-exp(-t x))sqrt(1-x²), hence m_t>0 for t>0. Also m_t<1 since the measure is positive on every open subset away from identity. The existing IBP bound gives 0<1-m_t<=3/(2t). For distinct positive coarse bonds of a plaquette (rho!=sigma and actual coarse side>=2), each appears exactly once, either as itself or inverse. Thus

    E[V_b | tag] = m_t Q_b,
    E[V_b^(-1) | tag] = m_t Q_b^(-1),
    E[plaquette(V) | tag] = m_t^4 plaquette(Q),
    E[F_a(V) | tag] = m_t^4 F_a(Q).

Noncommutative matrix products are integrated in their explicit original order, using independence of distinct bonds; repeated bonds would not permit this step. The equal-axis face is identically one and its strength zero, not an exception needing a false attenuation of identity. No repairs, grafts, fermion matrices or conditional physical weight are inside this scalar identity.

The precise large-t coefficient follows directly by u=t r:

    t E_t[r] =
      [integral_0^(2t) e^-u u^(3/2) sqrt(2-u/t) du] /
      [integral_0^(2t) e^-u u^(1/2) sqrt(2-u/t) du]
      -> Gamma(5/2)/Gamma(3/2)=3/2.

Both integrands extended by zero above 2t are bounded by sqrt(2)e^-u u^power and converge pointwise; dominated convergence applies. Hence -log(m_t^4)=6/t+o(1/t). This refines the earlier tail/first moment; no external asymptotic formula for SU(2) Bessel functions.

## Actual depth rate constants, still not a composite anomalous dimension

On the same selected History with prescribed x at scale zero, Paper.Step12 applied from j=0 over n steps gives

    inverseCoupling(n) - x/4 =
       [6/(8*pi²)] n log L + O(1) + o(n).

The O(1) is its bounded gauge/gluino comparison constants; the remaining error divided by n tends to zero since the explicit step error e(j) tends to zero. Uniformity over allowed histories is exactly the theorem's quantifier. Thus beta_n/n -> gamma=3 log L/pi², including if the fine endpoint is selected from a different allowed depth-k history with the same x. The original fixed Grace has the same K.bind penalty kappa>0 at every depth. One block step from n+1 to n uses actual beta_(n+1), which has the same rate. Consequently, summing the scalar raw noise factors over actual steps in such a history with fixed x gives

    sum_(j<k) -log(m_(kappa beta_(j+1))^4)
      = [6/(kappa gamma)] log k + o(log k)
      = [2*pi²/(kappa log L)] log k + o(log k).

This statement assumes the relevant beta_j are positive (History.near supplies it for the actual fixed positive setting) and the finite early terms remain bounded uniformly, which follows from actual compact near bounds and fixed kappa. The product of these purely scalar attenuation factors is k^(-2*pi²/(kappa log L)+o(1)). Actual conditional predictions also change from step to step. This is NOT the expectation of a multiscale interacting plaquette, nor the composite F lambda renormalization; multiplying the scalar factors only identifies their cumulative hypothetical contribution, which is logarithmic in physical inverse length when a~L^-k.

For the true local graft/repair failure tail at fine depth j with fixed actual zeta>0 and fixed finite support, the same actual beta_j rate yields the upper estimate

    p0 <= const * N_j^(-3*kappa*zeta²/(4*pi²)+o(1)),

since N_j=N_0 L^j at fixed coarse period. If N_0 varies, retain its actual log in the comparison. Thus a polynomial marked/normalization loss N_j^p is beaten by this bound only if the true p is strictly below 3*kappa*zeta²/(4*pi²) (at equality inspect subleading terms); a growing support window adds its own factor. This is an upper bound, not a lower obstruction or evidence that no stronger result is possible. It cannot reproduce initial Pastures superpolynomial decay at arbitrary depths.

## Exact local ticket variation between actual repaired joint profiles

Use the same actual six Crown witnesses from ACTUAL_CROWN_WEIGHTED at common legal width e0 and positive support rate a. This argument uses their very same ticket decomposition over connected S and costs C_S, hence works for actual A,B and also other certified one-body matrices. Fix a smaller spatial rate a' with 0<=a'<a and a retained output or original input coordinate i (physical home y=home(i)). Consider the two profiles

    X(V) = unionP(seine(W,A V), A V),
    X0   = unionP(seine(W,A V0), A V0),

with the same actual fine repaired field W, same selected forest/chip/radius, same predicted Q and V0=(Q, same coarse depot tag as V). In the first expression A is the coarse Loom, not the transmission matrix. Both profiles are valid actual native JointB by the original Robes.tick for every coarse orbit, even the deterministic orbit of measure zero V0. The coarse Roof.paid is unconditional, and actual roomX<e<=e0 puts both into the same common legal domain. No smooth interpolation between profiles is assumed or needed.

To compare a row/column about y choose a finite support radius R. Include all fine leaks in the ball of radius R, all coarse leaks whose embedded endpoints are in that ball, the actual four scalar-plaquette bonds of the mark if any, and their repair windows, in the earlier local graft/repair event. The enlarged B'_X contains all coarse face edges needed for the disjoint-flags windows; the complete fine weak predictor/forest boxes for all these bonds must be included. With the earlier weak deterministic inequalities, the deterministic orbit V0 has zero noise and therefore the required local repair/graft identities. On the actual successful noise event E, the two repaired fine profiles coincide locally with the SAME original W (fine raw equality if needed as earlier), while both coarse repaired profiles agree there with the raw V and raw Q. The identities are actual native Roof.lamp and knitHere, not a claim of global equality. Let p0 be the genuine conditional failure bound for the enlarged set; it is uniform in the coarse depot tag and actual tag whenever the specified weak support holds. All costs retain actual radius/threshold. On deeper stages where weak support/noise rate does not suffice, keep the corresponding failure region.

The native Stage.tempo eval is exactly deal(S,X,X0)/e0 by Peaks.Guide, and deal=fare S on fine profile plus fare(cloudG G S) on coarse profile. Tulip.Lens.fare is sum over leaks, i.e. positive edges whose two endpoints lie in the site set. At most 4|S| such fine edges, and at most 4|S| coarse edges since the embedded cloud site map is injective. Each profile link is the pair brand=(matter,firstF) in both orientations. firstF is exactly fund (Cubes.Refine), and Paper.Index.matter_near gives the actual native op-norm difference ≤2 times the fundamental chord by unitary translation. Taking star for the opposite orientation preserves the norm, and the Bool-pi and pair norms are maxima. Thus on E, where local fine profiles agree,

    deal(S,X,X0) <= 2 sum_(b in leaks(cloudG G S)) chord(V_b,Q_b)

whenever S is contained in the inspected local ball. Native Expo.variation bounds |A_S(X)_ij−A_S(X0)_ij| by C_S(i,j)*deal/e0, while the uniform Expo.bounded gives ≤2 C_S on every state. For a nonzero ticket cost, Grove.lim places every vertex of S within |S|-1 of home(i) and of home(j). In particular |S|<=R implies S is in the inspected local ball for the fixed row/column. Taking conditional expectation on E and using the genuine E chord<=sqrt(3/t) gives

    E[|A_S(X)_ij−A_S(X0)_ij| 1_E]
        <= C_S(i,j) * 8 |S| sqrt(3/t) / e0.

On the complement E^c use 2 C_S and the same p0. For |S|>R use uniform 2 C_S regardless of E. In the reduced weight exp(a' d(i,j)), the original support rent exp(a|S|) leaves factor <=exp(-(a-a')R) on these large supports, since d(i,j)<|S|. Summing over S and the other coordinate and applying the original Ledger row/column bound C gives

    E[ sum_j exp(a' d(i,j)) |A(X)_ij−A(X0)_ij| ]
      <= C [8 R sqrt(3/t)/e0 + 2 p0 + 2 exp(-(a-a')R)] = V1.

The column estimate is identical, with origin home(j). The sum is finite and the coefficients share the exact field-independent Ticket decomposition; no interchange of a global maximum with expectation, no norm bound growing with lattice dimension. This is valid for each fixed anchor and its inspected local weak support, not an automatic entire-field Lipschitz estimate. It applies to stars by swapping row/column and complex conjugation. For the actual outgoing CAR coefficient row/column include the retained injection and the actual onsite scaleZ of ACTUAL_OUTGOING_CAR, which contributes at most exp(q0/2); it does not enlarge the local home radius. Any separately selected finite color basis change is tracked explicitly.

## Actual joint coefficient, retaining covariance instead of scalar factorization

Let f(V)=F_a(raw V) on the actual coarse plaquette, f0=F_a(Q), and let r(V) be the actual one-body coefficient row/column of a pulled outgoing coordinate CAR letter (A or B star and actual retained injection/scale). Let r0 be its value on the same deterministic profile X0. Write the estimate first without the harmless fixed scale and injection, which multiply all coefficient bounds by exp(q0/2). The associated literal strength coefficient is evaluated on repaired A V, so its difference from raw f(V) is exactly zero on E by the repair-window event; everywhere |f|<=1 and the repaired coefficient also has abs<=1. The actual conditional scalar attenuation then gives the exact decomposition

    E[F_a(A V) r(V)] - m_t^4 f0 r0
      = E[(F_a(A V)-f(V)) r(V)]
        + f0 E[r(V)-r0]
        + E[(f(V)-f0)(r(V)-r0)].

There is no factorization of the joint expectation. The first term has weighted coefficient norm <=2C p0, and the second <=|f0| V1. On |S|<=R and good event, |f(V)-f0|<=sum over its four distinct positive plaquette bonds of their noise chords, by unitary telescoping and |Tr(pauli A)|/2<=||A||. Multiply by the actual ticket variation bound 2 C_S/e0 times the coarse leaks sum. Cauchy-Schwarz (also for coincident bonds in the two sums) gives E[chord_b chord_l]<=3/t from the exact radial second moment bound, without assuming independence between these two factors. There are at most 4 * 4|S| terms, hence

    E[ |f(V)-f0| |A_S(X)_ij−A_S(X0)_ij| 1_E ]
        <= C_S(i,j) * 96 |S|/(e0 t).

On failure use ≤4C_S since |f(V)-f0|<=2; on large supports use the same rent gap with uniform 4C_S. The reduced-weight column/row sum of the third term is therefore bounded by

    C [96 R/(e0 t) + 4 p0 + 4 exp(-(a-a')R)] = V2.

The actual conditional joint coefficient deviation from m_t^4 f0 r0 is at most exp(q0/2) [2C p0+|f0| V1+V2], plus any exact finite basis factor. On the complete weak predictor support |f0|<=64 L² eps+8D by the prior native predicted-plaquette bound. Additional fixed-degree marked products can be compared by telescoping their actual coefficient products with the corresponding bounded rows, not by replacing correlated terms with products of means. For a fixed home patch this is a genuine local normalized conditional kernel estimate, uniform in unused links, but it is NOT an estimate of the normalized complex physical state without its original density receiver.

## Remaining scale and Ward issues

On the initial eligible Pastures family the universal Yep and same rateBet bounds can integrate these polynomial coefficient errors; the leading 1/t and |f0|/sqrt(t) factors then beat every side power using its strong beta versus log N restrictions (for the weak eps=tame bound and actual polynomial M0). At all depths of a fixed-x History, t grows only linearly in j. The 1/t term is not summable in j without further cancellation or a renormalization choice, and the local failure bound must beat the true physical normalized losses, for which the initial goodShare/Pastures receiver is not automatically available. An actual stage-local composite transfer must keep the joint coefficient covariance and its discarded-channel contributions; the scalar m_t^4 factor alone cannot serve as the anomalous current normalization. These are conditional finite-difference/Lipschitz bounds, not derivative estimates of hard frame/predictor tags across cut interfaces. They do not yet supply the new blocked Ward variation including those derivatives or the physical current nonzero/contact normalization.

For the initial fixed Grace/Robes Lace, support truncation may be chosen R=ceil((log N)^2) rather than fixed: every per-bond deterministic weak inequality is already uniform on Lace (all faces obey the same shrinking original threshold and each predictor box/radius L,J is fixed). Only the number of inspected bonds grows, bounded by a polynomial in R plus the fixed repair/window/predictor radii in dimension four. If the patch wraps, use its image, whose size is no larger. Thus the true local failure estimate has at most this extra polynomial factor and remains superpolynomial by the same beta/logN rate; the reduced rent tail exp(-(a-a')R) beats every N power. Also R/sqrt(t) and R/t beat every N power on the initial AdmittedSeries, and so do their weak F0 multipliers. With the same genuine original normalized density receiver and polynomial mark coefficients, the full displayed one-step local coefficient error can then be made superpolynomial in N. This growing support observation is restricted to uniform actual Lace and fixed per-bond geometry; it does not justify using increasing R on arbitrary local weak profiles or the deep fixed-x sequence.
