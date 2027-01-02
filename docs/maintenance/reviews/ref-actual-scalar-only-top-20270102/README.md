# A fixed smooth target cutoff below the original roof threshold: scalar-only finest intake

**Scope.** Exact mathematical source candidate for a NEW choice of the one
fixed physical cutoff in the existential paper target; the candidate Lean
adapter is not elaborated. This does not change a previously fixed physical
law, imply that the later coarse fields satisfy a bare cutoff, or discharge
the actual subsequent fitted histories. No mass-gap assumption.

## 1. Exact quantifiers and a positive-type cutoff

In the pinned #1639 port, the following are the native source blobs (full Git
blob ids):

* `Paper/Target.lean` 967fa99dc901bf0d66349b641fde1156cf62364c:
  `SuperYangMills` starts with existential `c : SU2 → ℝ`, before
  (N,a,β,Z), and uses one fixed `IsCutoff c`.
* `YM/CF/Vp929/RateZero.lean` def8766d317f0f3276259e93b2dc5bbae41d11ac,
  `dactual`: one fixed `J : Robes M V W` precedes the later depth and
  preparation parameter quantifiers.
* `YM/CF/Vale/Spur.lean` c0b7a596f65eaa791c52efd0e23c7cd6b3cfce44:
  `Robes.k` is absolute and `J.ht : 0 < J.k`;
  `roof(N,H)` uses that identical fixed threshold for every allowed N.
* `YM/CF/Py/Wall.lean` 3ae13b90289a137c1edf9062f23d5209bc9ff9f1,
  `RocketV.paid : Roof _ J.k J.roomX J.n A`.
* `YM/CF/Skye/Pine.lean` d4d45ad3a80d440ba473191701b4f4552be73f31,
  `Roof.lamp`: disjoint actual roof flags imply literal repair equality
  at the queried link.

Choose a fixed δ>0 so that 2δ is smaller than J.k (with conversion to
the actual fundamental chord if needed), the physical index regularity
radius, and 1/1000. This choice depends only on fixed preparation constants,
not on β,N,Month, the actual field, or selected pivot. Packet148
`target-hard-two-compound-rescaled-convolution-cutoff-same-law-dec31.md`
(main 45ce403..., blob 2885fff98a9ba579c0c8bfa48eec7efe7747391d)
already permits further shrinking of its fixed convolution radius.

Write r(g)=||g−1|| in the fundamental defining representation and s=r².
Let fδ(g)=exp[−1/(1−s/δ²)] for s<δ² and zero otherwise, and choose the
central convolution

    c(g)=∫ fδ(v) fδ(g⁻¹v) dv.

It is smooth, nonnegative, c(1)>0, c(g)≤c(1) by Cauchy–Schwarz,
and central by conjugation invariance of Haar. If c(g)>0 the integrand is
positive somewhere, so r(g)≤r(v)+r(g⁻¹v)<2δ by unitary invariance.
Thus its support is contained in the closed r≤2δ ball and the strict margin
to the native roof threshold holds on the entire support. Positive type is
the exact Haar Gram identity
∑ conj(a_i)c(g_i⁻¹g_j)a_j = ∫ |∑ a_j fδ(g_j⁻¹v)|² dv ≥0.
This addresses gauge cutoff positive type, not full coupled RP.
A nonconstant positive-type cutoff with a plateau equal to c(1) on an open
identity neighborhood is not required (indeed it would be constant on
the connected group).

The central function c has a smooth trace representative k. For SU(2),
use the angle θ: an even smooth function of θ near 0 has a smooth function
of θ², by the even Taylor expansion with derivatives/remainders to
arbitrary order, and θ² is smooth in 2−2cosθ. On the open interval of traces
the inverse angle is smooth; at −2 the cutoff is identically zero nearby.
A smooth extension outside [−2,2] is available at both endpoints.
Therefore the literal trace-cutoff conditions of `IsCutoff` hold.
Define κ=−(d/ds)log(k(2−s)/k(2)) at s=0; κ≥0 because c has its maximum
there. Near s=0, k>0 and log(k(2−s)/k(2))+κs=O(s²), with each fixed
derivative bounded on a fixed positive collar. This gives the original
physical ζ=β+2κ shift; no plateau κ=0 assumption.

When the physical density ∏c(U_p) is nonzero, every physical plaquette
passes the actual fixed roof flag threshold J.k: the native fundamental
normalized chord equals the fundamental operator chord for SU(2) (or use
the conservative norm conversion). Thus all roof flags vanish and
`Roof.lamp` gives A(V,τ)=V for every link and EVERY τ. The repaired operator
remains globally defined by Roof.paid even off support. No raw-to-repair
occupied-state restoration or equal-rank owner formula is needed at this
finest intake. Outside that support the scalar physical density is exactly
zero; later stage b.threshold flags are not zero in general, and retained
fields do not inherit this bare cutoff.

## 2. Exact same-law scalar registration

Set s_p=2 SU.group.price(U_p)=2−Re tr(U_p). The physical scalar factor
after removing the gauge independent factor (exp β c(1)) per positive
plaquette is exp(−ζ s_p/2) q(s_p), where

    q(s)=k(2−s)/k(2) · exp(κs).

Use χ_t(s)=1−smoothTransition((s−t²)/(3t²)) and
E_t(s)=χ_t(s)log q(s) where k(2−s)>0, zero otherwise.
Choose every admitted late threshold 2t inside the fixed positive collar.
This is smooth with derivatives controlled by the fixed collar;
log q=O(s²), not O(s). The actual regular array adds the protected
E_t term and the original residual correction. Its closed Healthy mask
agrees with the strict native pingS on the actual Rue.FleetS a.e. set
(`shoreK`); no pointwise strict/closed equivalence is claimed.

The literal original scalar force data are in
`YM/CF/Vp929/Retag/Energy.lean`
c884764aecbe3c0f4ebacb6974418b1cde75ce4b,
`Entry.lean` b660c3dfcd8bb41053699820a3a29110069506c2,
`Registrars.lean` 113cc1ea6333f17cbf83fc9edc593b27e0ac85b7,
`Afford.lean` ee6721b3d4b63dea8270f7e6fae1b918f58a1629,
`Mint.lean` 4ad4e5329785f55164f898519460b225d51072a7.
Use original Key indexed by signed channel and cell; its native anchor,
oriented frame and skin are untouched. Denote its `share` by w, the inverse
cardinality of Signed. For each key i with its physical face p, put

    h_i = (k(2−s_p)/k(2))^w · exp[w (κs_p − 1_Healthy(i) E_t(s_p))].

The real nonnegative w-power is only a value representation; no derivative
at zero is used. Each signed channel bijects the positive physical faces,
so ∏_i h_i=∏_p q(s_p) exp(−∑_i w 1_Healthy(i) E_t(s_p)), including
zeros. If Healthy(i) holds then s_p≤t² by the actual incident face flags,
χ_t=1 and h_i=1. Otherwise its skin meets flags(t), and the fixed native
nearby radius places its anchor in halo B flags(t).

Let D range over the ORIGINAL disjoint parts(widen b,flags(t)).
Their tiles are halo4B D. Each native key anchored in halo B flags
belongs to exactly one such halo B D, by reconstruction and disjointness
of tiles; no new owner or overlapping price. Let H_D be product of h_i
over exactly its original keys anchored within halo B D. The original
`Key.owed_zero` outside halo B flags, together with original
`channel_split`, gives the total unprotected Wilson residual sum:
∑_D charge(c,b,D,U)=share ∑_i Key.owed(c,b,i,U).
This is the same finite disjoint proof as original book_sum
(no comparison with an unflagged higher threshold required).
At the same threshold b,b, `debt` drops its mask difference, so
book(c,b,b,D,U)=charge(c,b,D,U) and

    T_D = tagEnergy(c,b,b,D,U)
        = (charge(c,b,D,U)+charge(c,b,D,echo U))/2.

The original solvent average `channels_echo` averages the unmasked Wilson
principal/scalar correction; each physical price and residual is echo
invariant. Thus original native positive action split and its protected
regular exponent, with exactly the ζ factor, give the scalar identity

    normalized physical gauge weight =
        exp(regular exponent) ∏_D [ H_D exp(−ζ T_D) ].

Use the CP average together with `channel_split`, not a different
Wilson action or extra independent CP sample. The residual after the
native regular polynomial is accounted exactly once (see prior
ActualSmoothRegBudgetJan02); no duplicate charge for a cutoff failure.
All zero-cutoff factors are represented: if k=0 then s_p outside the
positive collar and the key is an actual b flag, h_i=0.

## 3. Owner numerical cap and exact source locality

For D⊆flags(t), original charge_price bounds both echo summands by
|D| gain(b), hence T_D≥|D|gain(b). The scalar H_D is nonnegative.
Each factor is bounded by exp(w(4κ+sup|E_t|)), since k≤k(2), s∈[0,4].
The number of keys in halo B D is at most
|D|(2B+1)^4 · |Signed| · |PlaqAxes|. Consequently H_D≤exp(C(B+1)^4|D|)
for a fixed C. The actual owner budget can take

    σ = Re ζ · gain(b) − C(B+1)^4.

Original gain(b)=share t²/16. For the original admitted delayed schedules
Re ζ ≥ .53 y, B=poly(log y) fixed degree, t~S_y/√y, and S_y² dominates
the actual fixed polynomial (B+1)^4, so σ is eventually ≥(constant) S_y².
This claim uses that actual delay, not volume or a physical gap.
For real-linear A with |A x|≤|x| the mint
A(H_D exp(−ζ T_D)), set zero unless D⊆flags(t), is bounded by
offer(σ,D). Use this stronger direct charge price, not the old Unmasked b b
predicate (impossible for nonempty flagged D).

The cutoff key has precisely its original local physical face and skin
read. Key.readable and spins_healthy, original Rill.news and the original
tails/tiles proof imply LocalOn(tiles b D) of H_D and of the mint.
All moving endpoints in tiles are frozen by original openG b D
(`Entry.frozen`, 5B halo). Thus all actual tangent derivatives of this
scalar mint are zero even at k=0, with no differentiation of fractional
root or a hard selector. Gauge and signed covariance follow from face
price conjugation/inversion invariance, Key.perm/oriented and flagsA;
echo invariance from echo price/flag invariance. Measurable dependence
follows from continuous nonnegative root and original measurable flags.

For the ORIGINAL Force record i, take Used(b,i) unchanged, and value
moldV[card(patch i)^{-1} mint(marks i)] when Used, zero otherwise.
Original ForceB.shape applies verbatim to this measurable local gauge
invariant scalar: only empty exterior crumb, its norm bounded by the
offer, tariff identity, no nontrivial derivative. The original anchor
Chart is in bijection with tiles; summing the actual divided entries gives
exactly one mint. Original unclamp on FleetS and Registrars' disjoint
record bijection prove fueled=∏_D moldV[mint(D)]. Original TagRoom.earns
supplies rooted quote sum. No independent Gaussian or fermion insertion.

For real ζ and A=Re, each mint is precisely the original nonnegative
H_D exp(−ζ T_D). The literal `ActualSmoothScalarForceJan02.lean` provides
source-candidate native key, mint, entry, price, and all local/gauge/
measurability statements. Final shape, covariance and registry must be
elaborated against original modules; they are not strict receipts.

## 4. All ordered marked words and remaining gate

On the physical support the original roof agrees with the raw field, so
the #3125 Cutoff.Transition.all_sources and Cutoff.Ordered.ordered_flow
all-source finite dictionaries can be used without restoring a different
occupied vector; outside support the scalar exact zero kills every word.
The normalization by the gauge-independent (exp β c(1)) per plaquette
and the existing common massIntegral/orientation factor is restored once
or cancels in the same-law marked ratio. The regular and forced scalar
products multiply the same original bare vector. In particular no
projection of a raw exponent by charge and no arbitrary rank change
need enter this physical intake.

This completes the stated finite mathematical scalar identity and its
owner value/locality cap under the admitted source geometry. It does not
yet establish the native complete ForceB/registry/history construction,
actual fitting of modified startup arrays, or uniform marked comparison
along the same fitted sequence. The original #3125 marked_correlation
sharp-density premise is not silently converted to a smooth conclusion.
No T05/T13 credit is claimed.

The same source candidate also contains adapted native `smoothScalarShapeJan02`,
`smoothScalarShapeTurnJan02`, `smoothSumChartJan02` and
`smoothRegistryJan02` using copied original registrar private helper proofs;
all remain unelaborated as a single candidate.

Independent finite registration diagnostic `python check_scalar.py`:
PASS 256 exact signed finite registration models (rational root powers and
exponents, disjoint owner sums, zero cutoff factors and positive reserve).
This is a finite algebraic model, not an actual 4D fitted source or Lean replay.

## 5. Native source provenance and native timing correction

The `Paper/Target.lean` statement is from public reference PR #1639 head
886cfeabfa1d5407e5c06ebb1895c4e19ae4b608; `formal/upstream.json`
SHA256 b4b48cf80cd5a8733a431c4c7e62391b80047e8546a6b28912d7cb7ef9aae678,
formal digest 16b701f56d3a82e80876adf31e454241fdc7d846442bff9364124128b30f8e38.
The native modules above are assembled locally from the ORIGINAL upstream
yang-mills-group/OpenAI-chiral-20261115 commit
986dd35e0c0c930b90b0cd5886fb066ff7126be0 plus the pinned #1639 overlay.
The listed native identifiers are local Git blob hashes, NOT a claim that
those blobs are accessible from Botao's repository. See SOURCE-PROVENANCE.md
for actual extraction excerpts and raw SHA256. In particular the Entry.lean
blob b660c3df... is the overlay (adds the actual neutrality field to shape).

The stronger exact native timing bound comes directly from
`SplitFlag.capacity` in Retag/Size.lean: writing Q=Timing.M(log y), the
actual Location.Boot yields y*t²=Q², and `Timing.many` there gives
(2B+2B+1)^4 ≤ Q/4. The existing native `buy_retag` in Arrival.lean uses
Re ζ≥y/4, not the .53y bound from the earlier physical lane.
Thus Re ζ * gain(b) ≥ share Q²/64, while our cutoff cost
C(B+1)^4=O(Q). In fact choose the SAME original σ=3Q for the full scalar
mint, without changing native TagRoom, quote, γ or dleaf.
For all sufficiently late y this follows from Q→∞ and the explicit
fixed cutoff constants. This supersedes the generic delay phrasing in §3
for the actual native `Location.Boot`.
The new `smoothScalarEarnsJan02`, `smoothScalarTopRealJan02` and
`smoothScalarTopHoloJan02` source-candidate adapters keep original
Dark, real slice, and exact complex parameter holomorphic pair. The cutoff
factor has no z dependence and is constant on the fixed field.
They have not been elaborated; full native startup and all later fitted
source remain open.

## 6. The actual prepared branch assembly

The added source candidate `ActualSmoothScalarPreparedJan02.lean` now
combines the literal new regular array and the true scalar force into
one start pair on each original Spine and Month; its force is the actual
original real-linear Re/Im scalar mint. Native Charged has distinct
IncX and Dark fields, each with the same dleaf/1000 cap (not an addition
that consumes twice that cap). The regular Ionic and mintv tests use the
literal native identity/two-jet as already proved source-level, not the
forced component. `scalarPhysicalBonJan02` preserves the original can,
prices, late, and pilot fields and replaces only cap/film of the sharp
zero start, explicitly via the concrete new start. The new
`scalarPhysicalRepJan02` reduces actual top representation to
`Branch.gram_top` and the literal same real trial.

The candidate `scalarPhysicalDenZJan02` states the exact final local
substitution: with hE/hK the newly registered scalar regular and force
values and hScalar the already established signed physical scalar
identity, the entire native vector is the same physical raw vector.
It uses native GramM.board, betaL, zero slip, Vale.pig_b,
Vale.curtain, and the actual tank algebra hom on the *genuinely guarded*
repaired field supplied by Roof.paid. If the scalar owner product u=0,
the board and physical scalar both vanish, before any required equality
of raw and repaired references. Otherwise the fixed small cutoff
ensures u≠0 implies all J.k flags empty: zero cutoff physical face would
be an actual stage flag with a literal zero key factor on its unique
owner. Thus Roof.lamp supplies literal S(v)=v. The scalar equality does
not require any massless determinant division. This is exactly the
earliest local receipt needed by the prior PhysicalParcel preparation
and still must be elaborated. No claim that the source candidate is a
complete native proof. The source includes actual widened charge sum
and mint value bound, keeping the original key halo radius separate
from the wider tiles.
