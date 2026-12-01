# Independent full-source and thermal-normalization review

1 December 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/qcd_transfer`. The complete Wilson trace
argument is by `/root`; the simultaneous spatial tilt and its
composition are by `/root/chiral_transfer`. The reviewer identified
the stronger prior magnetic estimate and supplied the pin to the
already proved `31/(60t)` scalar inequality. Neither prior result is
claimed as a new theorem here. A separate review by
`/root/construction_review` covers the complete Wilson trace and
pressure order independently.

**Disposition: the frozen proof passes at its stated finite-regulator
scope. Accepted-score change: zero.**

## Reviewed versions

| Item | SHA256 |
|---|---|
| `simultaneous_spatial_tilt.md` | `4d1f6e253bde3b337bb043e64e761fefca64937bb17e30691dc0a3b98c4cc390` |
| `spatial_tilt_sources.json` | `cb2180ba9e9e74628e68bbb9d16c3b9548c2e63ed31ec3a08dd136a812bcbfa1` |
| `verify_full_wilson_trace.py` | `9b2884cd3b41f8be300643dddc0d76bb3ed998085689e3e951e65eaddab6f734` |
| `full_wilson_trace_receipt.json` | `2f7c55c583e08ad3306ed5ce7a04afd69c565d459442ca4b712a8a5d4a4a4ade` |

The eight retrieved source files were independently matched to their
Git blob hashes and SHA256 values. The decisive inputs are:

| Exact input | Git blob | Use |
|---|---|---|
| Original `current_and_ward.md` at main `85526eb1237315a51e674408f064023da3a32b7a` | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` | Complete original Wilson matrix and clover convention |
| `wilson_mass_normalization.md` at the same main | `4ee9b8002ebc3b729d54cf3f2a25879079a0f901` | Complete Fock mass comparison and leading Pfaffian coefficient |
| `source_transfer_theorem.md` at `b67367dc14f178fc21b122bad062671ed8113830` | `75324f1cb1179284b54652d2eb2dc8f16e2087a5` | Original physical transfer and source placement |
| Signed magnetic pressure at that campaign pin | `0abbd3a91a4703fc628123cb4ee857b5f7d7bd21` | Complete pure-gauge half-coupling inequality |
| Prior spatial thermal magnetic estimate at PR239 `ec52621d5f3b68c565bc20562091d8332c18b6bb` | `ef7761e26ac7231752a819bd75654ca79b515fbe` | Full magnetic square, both orientations, and prior constant `48` |
| Complete paired magnetic bound at that PR239 pin | `22062a1cc86e3d3e91700ec42faffd1b307a7fb7` | Already proved scalar bound `31/(60t)` |

The manifest also includes the earlier complete two-gap theorem and
campaign rubric. Its full paths and immutable source URLs determine
the citations above.

## 1. Complete Wilson matrix and the signed normalization

The four entire directional hopping operators include their factors
`1/2` and are unitary. Each carries all four spinor outputs. Their
mixed-direction products and their individual shifts have no diagonal
site entries at the stated periods. Thus the trace is over all `12V`
original variables and gives

\[
\operatorname{Tr}(D_W(m)^\dagger D_W(m))
=12V(m^2+8m+20).
\]

The normalized Pfaffian's fourth absolute power equals
`det(D_W^dagger D_W)`. Arithmetic–geometric mean on the complete
positive matrix therefore gives the exponent `3V`, including at
singular backgrounds. The bound does not assert a positive
background Pfaffian.

The full Fock lower comparison remains valid after a bounded positive
spatial scalar tilt: its same-mass-order congruence and leading
polynomial coefficient are unchanged. The physical numerator and
denominator are therefore compared to their respective pure-gauge
integrals with exactly one fermion comparison cost.

For the quarter-coupling tilt, the scalar multiplier is
`exp[(3 beta_N/4) sum_spatial(1-tr U_p/2)]`. It commutes with the
local gauge/Fock multiplication density; no commutation with the
thermal transfer is used. Schatten Hölder and the positive original
slice marginal give the coefficient `4/(3 beta_N V)` in the pressure
chord. The sign of this chord is correct.

In the pure-gauge comparison, one halving costs `2^(3V/2)`.
Two halvings for each of three spatial orientations cost `2^(9V)`.
Other anisotropic coefficients remain fixed and positive during each
comparison. The auxiliary rotations contain no fermions, so they do
not change the original temporal spin structure.

The full-cap rational ratio is

\[
\frac{10367^2+4\cdot2592^2}{2591^2}
=\frac{134348545}{6713281}.
\]

Its mass-dependent predecessor has derivative
`-2(3m+16)/(1+m)^3`, which is negative for `m>-1`.
The two finite exponential sums in the proof give the strict spatial
pressure constant `102/5` by exact rational arithmetic.

## 2. Complete magnetic row, color normalization, and both arcs

The inherited four-leaf estimate has the original color convention
`tr(T_c T_d)=-delta_cd/2`. Summing its leaves counts each spatial
plaquette four times. The resulting factor is exactly eight.

The complete canonical magnetic square is exactly

\[
2\sum_{1\le i<j\le3}\langle F_{ij},B_m^{-1}F_{ij}\rangle I.
\]

It contains the full spatial-color matrix and its off-diagonal entries.
Applying `B_m^(-1)<=I/(1+m)` to that entire quadratic form, and then
the four-leaf estimate, gives the factor `16/(1+m)` multiplying the
original spatial action. Both canonical orderings agree. The proof
uses the exact Hilbert-space insertion product and does not equate it
with an independently mapped coincident Grassmann product.

Its original thermal expectation is bounded by

\[
\frac{16}{1+m}\frac{102}{5\beta_N}
=\frac{1632}{5(1+m)\beta_N}.
\]

For each unordered unequal-eigenvalue pair, the complete derivative
coefficient contains

\[
\frac12(\lambda_r^N+\lambda_s^N)
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}.
\]

The second thermal orientation is present in the denominator. The
coherent adjoint makes the full spin-summed matrix-element norm
symmetric in the pair. Thus the complete thermal row budget is spent
once. Equal-eigenvalue contributions have their exact zero derivative.

The previously proved scalar maximum is `31/(60t)`. The exact
normalization and constants are

\[
\frac{1632}{5}\cdot\frac12\cdot\frac{31}{60}
=\frac{2108}{25},\qquad
\frac{1632/5}{24}=\frac{68}{5}.
\]

This proves the frozen manuscript's two-branch bound. Substituting
`t=N/3`, `beta_N=4 log N`, and `1+m>=2591/2592` gives

\[
\frac{2108}{25}\cdot\frac34\cdot\frac{2592}{2591}
=\frac{4097952}{64775},
\]

which is the stated coefficient of `1/(N log N)`. No common momentum
or independent history is identified across the original Ward readouts.

## 3. One independent exact full-operator fixture

Executed from the reviewer scratch directory:

```sh
python3 -I -B verify_full_wilson_trace.py --source-cache ../chiral_score_20261201/source_cache > full_wilson_trace_receipt.json
```

The verifier also runs standalone without the optional source-cache
argument. It requires Python's standard library only; the executed
version was Python `3.12.14`, with `fractions.Fraction` for all real
and imaginary matrix entries. The final recorded runtime was
`0.576667` seconds.

The single fixture builds the complete `972` by `972` Wilson matrix
on the odd `3^4` torus. It includes all `324` site-dependent rational
adjoint links, a noncommuting link pair, a nonidentity temporal-spatial
plaquette, periodic spatial spinors, and both orientations of all `27`
antiperiodic temporal seam bonds. There are `38880` stored nonzero
entries; the other entries are structural zeros of that full matrix.

Exact entrywise summation gives

\[
\operatorname{Tr}(D_W(m)^\dagger D_W(m))
=972m^2+7776m+19440.
\]

The scalar identity is insensitive to reversing the temporal seam
signs. The receipt states that limitation explicitly; this check does
not claim to detect the spin structure from that scalar. It computes
no Pfaffian, determinant, gauge integral, or interacting Ward sign.

## 4. Prior overlap and scientific scope

The initial proposal using only the older signed magnetic pressure
was rejected as duplicate: the live PR239 source already proves
`48/beta_N` and the corresponding complete magnetic bound. The
revised manuscript improves that unconditional spatial pressure
constant by exactly

\[
\frac{102/5}{48}=\frac{17}{40}.
\]

Applying the same already proved `31/(60t)` envelope to both the old
and new pressure budgets gives this same improvement factor in their
inverse-coupling derivative constants. The scalar envelope, full
source identity, inverse-coupling rate, and both-arc mechanism are
inherited. Source-dependent thermal envelopes may give additional
bounds; this review does not claim that the new absolute constant
dominates all of them.

The estimate is in original lattice curvature units. It provides no
oriented lower sign for the original Ward numerator, no lower bound
for its independent-history determinant, and no comparison with the
actual long-current normalization. The physical inverse-spacing
curvature factors and the interacting critical trajectory remain
uncontrolled. No scored leaf is closed by this improvement.
