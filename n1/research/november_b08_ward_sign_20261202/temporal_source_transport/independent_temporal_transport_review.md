# Independent review of the complete temporal transport contributions

2 December 2026. Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra
Pro, `/root/temporal_actual_test`. This is an internal AI review distinct
from the authors `/root/temporal_intertwiner` and `/root/thermal_relative`.
It is not an external human review or a formal proof-assistant result.

## Reviewed exact files

| File | SHA-256 | Result |
| --- | --- | --- |
| `temporal-intertwiner-next/complete_temporal_source_padding.md` | `cc7ffe85255af8f72c1a5b79f1cf9f0474091a92c8bb70a34842d43f33e963de` | Pass |
| `temporal-intertwiner-next/complete_ward_temporal_transport.md` | `4d0fae122d3e0e4be74ec06da74cc62d755c6bdb12f4e53af3ef6ca6bf318dbc` | Pass |
| `temporal-intertwiner-next/verify_complete_temporal_source_padding.py` | `64115910b5f45fc8fd7c6a50e607581ebbc259cb81eaaf37399b990488a9693d` | Pass |
| `thermal-relative-next/complex_and_mixed_temporal_bounds.md` | `42ecc6b535b6f7171c0b38ef321987cc434db51247c6245ce39837445ef9740e` | Pass |
| `thermal-relative-next/verify_complex_and_mixed_temporal_bounds.py` | `2f525b192f7dcebaa2b2f6b3b191d255d9685c6002f9019e9dd8e358d210fe16` | Pass |

## Original normalization and ordered derivative

The reviewer fetched and read the immutable original
`full_ward_defect_adjoint.md` at commit
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, Git blob
`fe4608211f6a5f446ec334451e326bb1cb7d63e3`, together with
`source_transfer_theorem.md`, blob
`75324f1cb1179284b54652d2eb2dc8f16e2087a5`.

The original strip equation (12) fixes

\[
T_{\partial_0^cS_0}^{(4)}
=\frac12(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2).
\]

An earlier draft used the opposite operator convention. Its internal
algebra was consistent with that convention, but the pinned original
trace order is decisive. The final files listed above use the original
sign. Their direct ordered trace gives the original reading at `t+1`
minus that at `t-1`, retaining the common odd-source sign. The exact
span-four norm is the full centered second difference with both mixed
terms combined into `-2 c_2(s)`; this norm is unchanged by the earlier
convention correction.

The original canonical normalization is retained in every padded step.
The denominator is the same `N^3 Z_N c_2(t)` as the original complete
two-step current, because its four-step padding is `T T_chi T`.

## Full Ward source and mass-domain extension

The complete field polynomial contains all force, product, Bianchi,
Wilson and point-split cubic action-variation terms. The original
reflection proof accounts for the two endpoint gauge derivatives, the
fermionic bilinear order reversal and the temporal direction sign.
Its full four-step operator has the same unitary row adjunction as the
original current. Thus the contraction concerns the entire sum,
including its cross terms and coherent contacts.

The original strip proof needs real `m`, `beta>0`, and
`0<kappa<1/6`, equivalently `m>-1`. Its positive canonical spatial
matrix satisfies `(1+m)I<=B_m<=(m+7)I`. At each fixed regulator and
each fixed mass in this open interval, the full finite Fock density
and its inverse are continuous on the compact original gauge space.
All local derivatives and the complete strip kernels are bounded at
that regulator. The point-split differentiated hopping has no mass
derivative, because the link derivative kills the mass term. Neither
the exact reflection nor the unfixed-strip integration by parts uses
a small-mass estimate.

The center variation leaves both physical strip boundaries unchanged.
The temporal gauge change is applied after the Ward integration, and
its boundary action is trivial on the original physical wavefunctions.
This proves the mass-domain extension of the operator identity, while
retaining its restriction to disjoint complete strips when it is used
in a thermal word. All clocks in the final theorem obey that separation
condition for `3|N`, `N>=36`.

Consequently equation (5) of the complete Ward transport note preserves
an existing full-defect bound relative to the original current. It
does not supply the initial small bound. The derivative estimate in
its equation (7) correctly retains `chi^B-chi^E` on the right; it does
not replace it by the original `chi^B+chi^E`.

## Exact derivative coefficient

With the complete symmetric transfer-energy pairs retained, the ratio
for an inward shift `k` is bounded by

\[
2e^{-2k|E_r-E_s|}\sinh^2(|E_r-E_s|).
\]

For `k>1`, its derivative vanishes at
`coth(|E_r-E_s|)=k`; the maximum equals

\[
\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k.
\]

The boundary values vanish when `k>1`. At `k=3` the maximum is exactly
`1/32`, and the maximand decreases pointwise as `k` increases. Thus
`k=floor(N/12)>=3` proves the stated all-period bound. The matrix fixture
checks its ordered implementation; the analytic maximum proves the
bound for the complete original spectrum.

## Complex coefficients and mixed spatial forms

Adjunction of an arbitrary complex electric-magnetic coefficient pair
conjugates the pair. Exchanging the thermal exponents consequently
transposes the full two-by-two Gram matrix. It does not imply that the
off-diagonal Gram entry is real. The final complex theorem uses the
correct conjugate-coefficient endpoint. Its interpolation weight is
exactly `2k/(N-2t)=6k/N`, and the conjugate-pair sum contracts.

Throughout the inward interval, the two exponents have sum `N-4` and
minimum at least `t-2`. The published complete source-plane energy
argument therefore keeps its coefficient `(N-4)/(t-2)<=16/5`. Spatial
covariance is unchanged. The same original spatial plaquette bound
and the exact six-link halo count give the displayed constant, with
the same potential-centered cut.

The mixed trace has arc shift `j+k`. Its inward collar has separation
`t+2k`, whereas holding the original separation requires `j+k=0`.
Both shifts can then lie in the inward interval only at `j=k=0`.
The short-side and long-side source-to-cut shifts are both outside
the proved interval. The final note states these restrictions
explicitly. A positive spatial multiplier costs the full form bound;
a general single matrix multiplier in a linear mixed form costs its
square root. Those two cases are correctly distinguished.

## Concurrent four-reader and complete Ward halo extension

The reviewer read the original files `reader_closed_current_gram.md`
and `residual_gram_ward_orientation.md` at concurrent commit
`e29f4c008f45ef84958ac43ecf7689e26127646a`. Their full byte contents
match Git blobs `f1bfec2c8d7cfac1b7ce5e2afa662c71afab6465` and
`a70cf20098b6fcba78c3d0688e1edb5530cc73e0` respectively.

The four-reader coefficient involution conjugates every coefficient
and negates the coefficients of both `gamma_0`-transformed currents.
The reflected partner of the frozen positive reader weight
`G_+ I+(partial_0^c c_1) gamma_0` is therefore
`G_+ I-(partial_0^c c_1) gamma_0`. The original weighted norm is
exactly `N^3 Z_N W`, with
`W=G_+ c_2+(partial_0^c c_1)c_1`. Its reflected partner norm is
`N^3 Z_N [G_+ c_2-(partial_0^c c_1)c_1]`. The exponent `6k/N`
in the relative multiplicative estimate follows from the same exact
endpoint interpolation. Weighted arithmetic--geometric mean gives
the displayed convex combination; comparison with the largest and
smallest eigenvalues of the full positive spinor weight gives the
stated condition-number bound. All scalar readers remain frozen at
the original clock. A constant-one bound for a single weighted norm
is not claimed.

For the complete `B_0` halo corollary, the original physical strip
identity gives precisely the columns with coefficients `-1/2` and
`+1/2` at shifts `k+1` and `k-1` for the source
`gamma_0(chi^B-chi^E)`, plus coefficient `1/2` at shift `k` for
`chi`. All three shifts lie in the inward interval when
`1<k<=N/12` and `N>=36`. The former real source reflects to its
negative; its squared norm therefore still contracts with constant
one. Its halo bound follows from the complete four-reader source
theorem. Taking the smaller of the halo bound and the independent
full temporal derivative bound, followed by the triangle inequality,
proves the displayed complete-defect halo estimate with every mixed
term priced. The exact initial
`norm(chi^B-chi^E)^2/norm(chi^B+chi^E)^2` ratio remains in the result.

## Root integration statement

The root integration README was reviewed at SHA-256
`798cee2550eea3ebb24ba8e5d8847349dec0d31b173b978b4143e50e8ddd87ae`,
at `temporal_source_transport/README.md` in the publication stage.
Its equations (1)--(7), full Ward source interpretation, source
normalization, frozen-reader boundary and unchanged score statement
agree with the reviewed proofs and the pinned original sources.
It distinguishes the shifted derivative clock from the prescribed
Ward clock and retains both opposite-shift and initial-residual
requirements. No new acceptance criterion is represented as complete.

## Independent exact replays

The reviewer inspected both scripts, then ran:

```text
python -I -B temporal-intertwiner-next/verify_complete_temporal_source_padding.py --source-cache temporal-intertwiner-next/source_cache --output temporal-actual-next/independent_temporal_padding_replay.json
python -I -B thermal-relative-next/verify_complex_and_mixed_temporal_bounds.py --source-cache thermal-relative-next/source_cache --output temporal-actual-next/independent_complex_mixed_replay.json
```

The first replay passed **471 exact operator assertions** and **24
source-byte checks** on eight immutable original sources. The final
extended second replay passed **1,200 exact assertions**, including **24
source-byte checks** on eight immutable sources. Every original spinor output and
every occupation in each finite algebra fixture was retained.

These computations check the ordered identities, adjunction and
coefficient arithmetic. The source-specific analytic proofs establish
the all-period estimates on the stated finite regulators. No finite
fixture is treated as an evaluation
of the signed interacting gauge integral. The negative original Ward
numerator and B08.3.3 completion are not established by these notes.
