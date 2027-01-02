# Actual finite-heat omitted excitation: exact projection and uniform finite bound

This result uses the current port's actual full auxiliary heat and
its scalar selected receiver from ACTUAL_SOLVED_MARKED_GRANT_AND_TOP.
It does not change the physical family or prove microscopic
reflection positivity. No physical mass gap is used. The only gap
below is the actual finite Wilson regulator Safe margin.

## Exact scalar receiver as projection of the actual heat ket

Use the notation of Phase/BaseState.lean, Gully/Fibre.lean and
Gully/Cove.lean on the original nonzero auxiliary support, with actual
raw U, auxiliary z, northZ cut, T=heat time >=0,
A=wiel(U), P=projector A=lens(U), C=pair(U,z).
Phase.BaseState.produced gives, exactly,

    quant(grow A T) pairWave C
     = exp(T energ(U)+fund(U,z)) exp(sheet(U,z,T)) sound(U).

The original real law factor is net(U,z) at beta=0, with the
TallyR support; the exact complex scalar exp(-cabinQ(W,U,z))
comes from RP.Str.amplitudeF/ratioRF with k=1, not an extra physical
Boltzmann factor. The outer gauge multiplier is Nova.primal of the
same physical clip/beta/threshold. Keep all factors, including
fund's phase. The actual sound sea is unit and filled by P
(Phase.Global.unity); A is Safe by wiel_ok on the actual Guard.
There is no assumption of a massless physical Dirac gap.
The physical changeM reference is exp(-candle)*cartsL(sound) by
Brace.fundus. Its native pairing coordinates are the same actual
ones used by Gully.Fibre.chord_D; the factor exp(candle) in CordQ
there cancels this exp(-candle), in both the scalar and the full
receiver.

Each hideF(P) letter removes from occupied P and each seekF(P)
letter creates in the complementary unoccupied modes, with the
actual anti-linear removal convention. In an orthonormal basis
diagonalizing P, every nonzero ordered positive-degree word changes
the occupancy set from the filled reference. All these words are
orthogonal to sound; repeated labels either vanish or remain
positive-degree (zero mutual CAR, Pastry/Pie.rind).
The exact sheet is a pair of such excitation letters. Consequently

    |sound><sound| exp(sheet) sound = sound.

This is also true after the actual Fock relabel to physical changeM.
The exact integrated auxiliary heat ket has its physical reference
component given by the scalar part of the exterior exponential:
since pane is a character and pane(exp(V))=exp(pane(V)), the ket
computed from scalar W=hollow(pane(V)) is precisely this orthogonal
reference projection, with no new phase or normalization.
This explains why the exact scalar pane alone delivers one
particular receiver, not all-FC marked reads.

## Uniform finite estimate with actual coefficients

By the actual kappa theorem, C is unitary skew, and
norm(P C - C cc P) <= 1/3. Switchboard.stage_gap implies
norm(stage(P,C)-C)<=1/3. The inverse norm of stage is therefore
at most 3/2 by the Neumann inverse of C^*stage.
The native definitions Affine.reserve, driftB, weldB give

    ||reserve|| <= 3/2, ||driftB|| <= 3/2, ||weldB|| <= 5/2.

No inverse of the massless overlap D is introduced. The only inverse
here is the actual stage of the auxiliary unitary pairing.
Glacier.slows gives ||D_T|| <= exp(-T/2) for D_T=decay A T.
By its nextX and shot definitions the three coefficient matrices are
cc(D_T) reserve cc(D_T)^T,
cc(D_T) driftB D_T^T,
D_T weldB D_T^T. Their norms are respectively at most
(3/2,3/2,5/2) exp(-T). The middle matrix occurs twice, with its
exact transpose and minus sign in inning; the coefficient 1/2 is
retained.

For any d-by-d coefficient M and two sets of native contracted
creation/removal letters f_i,g_i as in the dyad, an SVD M =
sum_j σ_j u_j v_j^* gives

    ||sum_ab M_ab f_a g_b||
      <= sum_j σ_j <= d ||M||.

Indeed each projected one-body creation/removal argument of a
unit column (including the conjugation required for remove) has
norm <=1 by the CAR; their product has operator norm <=1.
This is a trace-norm bound, not an assertion that matrix entry l1
is bounded by d||M||. SVD is on the finite one-body space.
Using the exact 1/2 of inning gives

    ||sheet_T|| <= (7/2) d exp(-T).

Thus with the unit sound and actual physical relabel,

    ||(exp(sheet_T)-1) sound|| <= exp((7/2)d exp(-T))-1 =: eta(T,d).

All terms above are independent of the auxiliary point on its admitted
support. This is stronger than applying the entire-Fock spectral
error to a pairWave whose norm is not normalized relative to its
filled component. It uses the actual finite Wilson regulator
margin, unit auxiliary C and true stage gap, not an invented
physical gap. The factor d is the actual one-body dimension:
Xmind(m,B)=Model(CSide(m,B)),
Model=Site×SpinIdx×Slot, SpinIdx=Fin 4, Slot=Fin1×Fin3,
so d=12*(CSide(m,B).val)^4. The fine gauge side is separate.

## Normalized receiver error on the same physical law

Define the absolute scalar envelope, on the SAME admitted
gauge/auxiliary variables and physical prior, by

    A_T(U) =
       primal(U) * |exp(T energ(U))|
       * integral_z 1_TallyR |net(U,z) exp(fund(U,z)-cabinQ(W,U,z))|.

Primal is the actual nonnegative gauge cutoff/exponential. This is
not the signed scalar measure after overlap. With the actual
unitary relabel, the full microscopic ket difference has norm at
most eta(T,d) A_T(U) by the integral triangle inequality. This can
also be derived without ever dividing by an auxiliary amplitude.

For a bounded physical probe O(U) on the same field and its original
ordered insertion, the integrated beam difference obeys

    |num_full(O)-num_scalar(O)|
      <= eta(T,d) integral_U ||mateK|| ||O(U)|| A_T(U).

The actual atlas/depot integration does not multiply the bound: on
the same admitted top FleetS the physical density is depot-independent
and depot has mass one, or use exactly the admitted roof support
and integrate the same field-mark envelope. Both raw and scalar
cutoff zero outside the physical primal support. This bound is with
the actual physical source coefficients; any compensating Z matrices
or large marked RG coefficients must stay in ||O||. In particular if
one transports an observing mark by the actual Granted history, its
native pushed operator norm, not its original engineering dimension,
belongs here.

Let Z_s=num_scalar(1) be the actual common observing partition of
the selected Solved tower. Let B_O denote the displayed absolute
integral, with B_1 for the empty. No positivity of the complex
auxiliary scalar amplitude, no pointwise massless inverse and no
uniform Z_s floor is assumed. If Z_s nonzero and eta B_1<|Z_s|,
then |Z_f|>=|Z_s|-eta B_1, and the same finite normalized difference
obeys

    |num_f(O)/Z_f - num_s(O)/Z_s|
      <= eta (B_O+|num_s(O)/Z_s| B_1)/(|Z_s|-eta B_1).

This is a sufficient comparison theorem on the actual absolute
weight, not a claim that the denominator conditions presently hold.
For a fixed finite family of probe matrices the estimate can be
applied entrywise, and if the physical reflected heat source is
positive semidefinite, transfer to a limiting physical scalar form
requires this normalized error to vanish for the same probes.

## Scale and precise limitation

The native physical top donor of Buffered/Shooting.Shots.heat is
heat=radiusB(hat R.L x n); DPress/Yarn/Harvest.Lendc uses exactly
the same radius and its Scroll at mesh M R.L n; the latter is the
old actual donor, not automatically the present port's physical
startup witness. Native Vale/Inca mesh(m,L,n)=m*L^n and
cell=CSide(mesh,B)=2*B*m*L^n. Vale/Palm.hat=x+n billX(L);
Pressure/Seeds.radiusB=ceil(log(hat)^2). Hence its genuine top
dimension is d=12 (2 B m L^n)^4, not the level-zero observing
dimension. In particular at fixed observing x,m,B and L>1,
log d grows as 4 n log L while T=O(log^2 n). Thus d exp(-T)
diverges, and the preceding global bound does not even tend to
zero before the absolute-envelope/partition factor is considered.
This is a limitation of the bound, not a proof that the actual
marked discrepancy diverges. For separately prescribed small boxes
or larger heat time one sufficient first requirement is
T-log d -> +infinity; the actual normalized B_O/|Z_s| factor
must be controlled as well. Do not carry the level-zero
AdmittedSeries size bound to the native microscopic top.

A new local comparison is necessary for the actual long-tower
marked limit: either use the genuine finite-degree physical marked
receivers and connected localized excitations with normalization
to the actual scalar partition, or prove a true stronger
physical source/denominator estimate. A fixed number of external
fermionic letters alone does not justify truncating the sheet:
mateK need not coincide with the U-dependent occupied sound,
and can detect extensive excitations even with a degree-zero
external mark. No full Ward restoration, Eyes, daylight, or T
gate follows from the above finite inequality.

Exact assembled source pins (in declaration order):
Phase/BaseState 7af7cee8752918445ee862a174adb768cbab8b75,
Phase/Global 1d5a74d6aaf472b5f0934bb54ed97d07cad74c68,
Fock/Glacier d8d0195d84d618afea9dded9e2e4ce09b9260f10,
Fock/Switchboard b3a6ebbc1ab57bd47ead7baa9a50fb8f8fd90cdd,
Fock/Affine 4db0908754e8a86b02fecb2f6f5a5e3d7510230f,
Fock/Dyad ed33e81f68bd689660a32450ba948eba8c61aa3d,
Gloss/Year ade99dbc933d4b01445756a09efae453b3db8e23,
DPress/Yarn/Harvest 153f0cb4d0875056d18c5c95047767694077dfdd,
Vale/Inca 7a75b8483f1002aaf7cbccb95e7475189806771d,
Vale/Palm 64b09358616cd939a74bcecc233e0f54c7fb87bb,
Pressure/Seeds bc8fb0f106d0db6c7222e2e492f7a4faeb77de4d.
