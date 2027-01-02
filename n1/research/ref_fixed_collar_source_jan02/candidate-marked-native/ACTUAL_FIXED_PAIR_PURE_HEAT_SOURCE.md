# Exact port fixed adjoint pairing: the actual omitted full heat log is pure charge two

This supersedes the conditional concern in ACTUAL_NEUTRAL_TOP_REG_BUDGET
that an unknown neutral mixed degree-two term of the actual heat log
might require a new top wave reset. That concern is relevant to a
general moving auxiliary pairing, but the current adjoint port is
stronger. The actual fixed pairing makes the term identically zero.
No full heat positivity or deep normalized marked identity is inferred.

## Exact current pairing, not a small variation hypothesis

The current port YM/CF/Matter/Pair.lean has literally
pairM (_u : V) := pairing. Thus fullM, localPair=spinJ tensor
fullM and Cfield at the fermion sites are independent of their
auxiliary vector argument. This is true for actual Cfield from
Phase/Design.bow= Cfield(grain...), and hence actual
Phase/Bridges.pair(U,z), for ALL sampled auxiliary z. C is
the same fixed adjoint pairing on the actual fine physical
chart, not a second copy or a change of Grassmann phase.

The actual source-level exact projector claim was already
strictly replayed in this lane's NativeAdjointExact.lean:
inter_hop_adj_exact and projector_pair_exact. Recall the proof:

1. Lattice/Slow.hop_mult is an exact intertwining of the oriented
   hop with conjugation and localPair(turn g v). Since localPair is
   constant, this is localPair(v) with no error; the real AP seam
   sign stays once. The jump identity gives shift*C=C cc(shift).
2. The exact same relation holds for adjoints and real linear
   combinations. spinJ_inter and spinJ_grading intertwine the
   actual four gamma operators and grading; Lattice/Slow.inter_spin
   lifts them. Operator/Gap.WilsonFrame defines
   lap=1-(T+T*)/2, diff=(T-T*)/2, inc=lap+gamma diff,
   H=chir(-1+sum inc). All are real-linear combinations and
   compatible products. Thus H C=C cc H exactly.
3. Native band Safe on the original admitted plaquette guard;
   Operator/Commute.Safe.antiunitary gives
   ||projector(H) C-C cc(projector(H))||
   <=16400 ||H C-C cc H||=0.
   The sign projector is the actual positive projector, equal to
   Phase.lens on that very kernel, not its complement. No
   physical massless Dirac gap is used.

The genuine Cfield is unitary skew by the original unit argument
(C_unit,C_skew), so for actual P=lens(U),

    P C=C cc(P), stage(P,C)=C,
    reserve(P,C)=C^{-1}P,
    driftB(P,C)=-C^{-1}P C cc(1-P)=0,
    weldB(P,C)=(1-P) C cc(1-P).

The last follows from C reserve C = P C and the outer
(1-P)P=0. Thus both nonzero pairing blocks have op norm <=1,
rather than the generic 3/2 and 5/2 bounds.

## Exact full log, before ANY scalar projection or cooker quotient

Ave/Silk.retire(U,z,T) is silt(T,wiel(U),pair(U,z)).
Its silt is literally
hang(Tour.Kcc(D_T,reserve), Tour.Kcg(D_T,driftB),
Tour.Kgg(D_T,weldB)), with D_T=decay(H,T).
The middle block is zero and independent of z. Pastry/Pie.quilt
and hang are homogeneous degree two on the doubled exterior
labels with the exact 1/2 and sign:
1/2 (faceD false false D + faceD false true A
     - faceD true false A^T + faceD true true B).
A=0, so the remaining terms have two false or two true labels
only. Quilt.mast gives pane=0. This is an identity in Ewe itself
(not just modulo the kernel of nursery.cook). Its physical
cooker diect is the same sheet from Phase.BaseState.

Denote this exact auxiliary-independent Ewe element R_T(U).
Maize/Peak.chillT is
hollow(fund(U,z)-cabinQ(W,U,z)) + R_T(U).
The actual motor in Petal/Cabin integrates the same bet/law
weight. At every fixed U the factor exp R_T(U) is constant in
the integration. On the original zero weight support the
integrand is zero identically. On the admitted support the
scalar factor above is exactly the given complex exponential;
no need to assume its phase positive or even independent of z.
Thus Bochner linearity gives

    motor(exp chillT)(U) = a(U) exp(R_T(U)),
    a(U) = integral_z [actual scalar law] exp(fund-cabin).

This is on the same original auxiliary measure, with the same
support and weights. Integrability follows from the actual
nozz integrated exponential representation: exp Y is invertible
and nonzero, so the original integral cannot have been defined
by the nonintegrable-zero convention. Multiplication by
exp(-R_T) is a bounded invertible linear map in the finite
exterior algebra, giving the scalar integrability as well.
Since pane is a continuous algebra character (Pastry/Bliss.paneExp),
a(U)=exp(pane Y(U)), and in particular it is nonzero. There is
no pointwise division by a massless fermion overlap; this scalar
is the nonzero auxiliary exponential of the given exact log.

Divide this algebra identity by the nonzero constant exp(pane Y):
exp(Y-hollow(pane Y))=exp R_T. Both exponents belong to the
positive-degree nilpotent ideal in the finite exterior algebra.
On that ideal exp and log(1+X) are finite mutually inverse
polynomials (formal power series identities modulo the nilpotence
order, over C). Thus exactly

    Y(U)-hollow(pane Y(U)) = R_T(U).

No choice of the scalar complex log branch affects this equality.

Gully/Cove.CordQ only adds scalar candle and T energ. Marsh
is the actual cisT reindex by ore_b(helix), the pairing label
component is unchanged; signs sort the same ordered fermion
basis. It preserves pane, degree and true/false count.
Therefore the actual full physical log V and port scalar W
satisfy exactly

    V-W = Marsh(R_T(U)),

homogeneous degree two and charge two. The previous hypothetical
neutral non-scalar part L0 is IDENTICALLY ZERO on the actual
chosen fixed adjoint pair. There is consequently no need for a
new neutral MarkF correction or mintv counterterm to represent
that part; the actual scalar start W remains exactly the neutral
log projection. The prior neutral-reg-budget construction is
a valid conditional construction, but vacuous for this specific
current auxiliary pairing.

## Physical read implication and limits

On the actual admitted rank-mod-four physical fields from the
previous packet, use the same Hake quarter action on bra and
filled ket. If O is a genuine charge-zero physical FC probe,
the exact full finite heat read is

    primal exp(pane V) <mateK, O cosh(A_T) changeM>,

where A_T=tank(spar,Marsh R_T). For charge two replace cosh
by sinh. In particular the neutral denominator is NOT
automatically scalar: charge-two pairs can be contracted twice.
The finite heat proof of reflection positivity for the original
full law cannot be transferred just because the neutral log is
scalar.

There is an improved uniform finite bound: the former nonzero
sheet matrices now have norms <=exp(-T), only two terms and
factor 1/2. The trace-norm dyad estimate yields
||A_T||<=d exp(-T). For neutral O the original same absolute
scalar weight from ACTUAL_TOP_HEAT_MARK_ERROR therefore gives
error factor cosh(d exp(-T))-1 instead of exp((7/2)d exp(-T))-1.
For charge-two O it is bounded by sinh(d exp(-T)).
These are fixed-volume estimates, and do not obviate the true
deep microscopic d problem or the denominator condition.
The actual local omitted source is already degree2, with no
mixed wave component, and its per-root exponential degree price
is given by the original full nozz / Maize/Ten certificates.
A neutralization of the full read by cosh introduces a degree4
log starting with A_T^2/2, which is a global product of two
possibly distant charge-two terms. The previous local source
budget does not make that product a connected interaction or
prove summable normalized connected physical moments. No score
or full physical reflection positivity claim follows.

Exact assembled sources:
Matter/Pair 463e5311fdac6136fea5134d21cf160be36fdc8d,
Lattice/Slow e9b531a9779a83f1ced81227ea2422ef628b5a88,
Operator/Commute 1329678edab9576b9f520c792903e7479abed12f,
Ave/Silk d31eb4117b95eb14fed19f9c06f9c6671159af14,
Maize/Peak 06a6861ec29b352c672a10786320ef668caa1235,
Gully/Fibre 5b6146842f2d2fa227c51e6667ea56a5f528b486.
