# The Ward identity at real time

This directory proves the leaf `WardAtRealTime` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean (text of #1952, unchanged): `WardReal.wardAtRealTime` has no hypotheses except
those of the leaf.

**Statement.** Take a reconstructed theory (`Axioms` and `Built`). Let `J_μ` be an odd current with `Σ_μ ∂_μ J_μ = 0`, and let `δ` be a linear map on the labels. Assume the Euclidean Ward identity: in
every word of fields with disjoint supports, the flux of `J` around one field `V` is the field `δV`. Let `f = η(t) χ(x)` be a charge density with `∫ η = 1`, `supp η ⊆ [-τ, τ]` and `χ = 1` for `|x| ≤ r`.
Let `h` have its support in the double cone `|t| + |x| < ρ`, and let `2ρ + τ < r`. Then, for all words `a`, `b` of fields with compact supports,

$$\langle\Omega,\,a\,\bigl(J_0(f)\,V(h)\mp V(h)\,J_0(f)\bigr)\,b\,\Omega\rangle=\langle\Omega,\,a\,(\delta V)(h)\,b\,\Omega\rangle ,$$

with the upper sign for even `V` and the lower sign for odd `V`. The assumption is Euclidean, the result is at real time.

**This does not change a score.** The leaf is the last step of `ChargeWitness` (proved from it in #1952). The Euclidean Ward identity itself is the leaf `EuclideanWard` about the lattice, and it is open.

## Relation to the notes

The argument is that of Locality (`overlap_locality_dec26.md`), proof of Theorem 2, steps (5) and (6); Schedule operators (`overlap_schedule_operators_dec26.md`), Theorem 4 (b) has the same geometry.
The note also works with functions of two complex times, and moves the Euclidean flux to real time through the flux `S` through the sides. Differences here:

- **`S` across the line.** The note takes distributional boundary values of `S` and uses locality at real time and the theorem on the edge of the wedge. Here one Euclidean rotation gives a continuous function
  on both sides of the line (leaf `Swap`, node `WedgeExchange`), before any boundary value is taken.
- **The charges are not continued.** The derivative of the charge is needed only on its own side of the line, and the jump is a limit with an error proportional to the regulator.
- **Zero vacuum energy is not assumed.** The note has it as a premise of Theorem 2; this argument does not use it. The premise belongs to the Euclidean Ward identity.
- The other fields are at Euclidean points, not smeared, until step 7.

The case of two fields is [`flux_real_time_20261230`](../flux_real_time_20261230). Two of its files are used here.

## Proof

Let `z = (z_1, …, z_k)` and `z'` be Euclidean points at positive increasing times, and `A(z) = φ(z_1) ⋯ φ(z_k) Ω` the vectors of `reconstruction_leaves_20261230`. All points of `A(z)*` lie at Euclidean times
below `-K`, all points of `A(z')` above `K`, for some `K > 0`. Let `v` be the complex time of the current and `ζ` that of the field; their space parts `x`, `y` are real.

1. **The Ward identity at points** (`Word`, `Point`). The hypothesis speaks of test functions and has the current at the first place. Exchanges of neighbours move it to any place. Both sides are continuous in the
   points of the other fields, so these can be points: `Σ_μ ∫ ⟨… J_μ(X) V(Y) …⟩ ∂_μ F(X) dX = ⟨… (δV)(Y) …⟩` for every cutoff function `F` with `F = 1` near `Y` and with support away from the other points.
2. **The flux is the jump of the charge** (`Slices`, `Kern`). For `F = θ(time) χ(space)` and by the divergence theorem in the strip `|time| < K`, the left side is the limit of `N(σ - ε) - N(σ + ε)`. Here `σ` is the time
   of the field, and `N(s) = ∫ ⟨… J_0(s, x) V(σ, y) …⟩ χ(x) dx`.
3. **One function for both orders** (`Ext`, `Conf`). For `|Im v|, |Im ζ| < K` the matrix element with the current before the field is holomorphic where `Im v < Im ζ`, and with the current after the field
   where `Im v > Im ζ`. They continue each other where `Im v = Im ζ` and `|Re v - Re ζ| < |x - y|` (`WedgeExchange`), with the sign of the exchange. The common function is continuous there (`ext_continuous`).
4. **The derivative of the charge** (`Strip`, `Flux`, `Jump`). At imaginary times conservation gives `∂_v N = E`, with `E(v, ζ) = -i Σ_k ∫ ⟨J_k(v, x) V(ζ, y)⟩ ∂_k χ(x) dx`. Both sides are holomorphic, so this holds
   for complex times on both sides of the line `Im v = Im ζ` (`deriv_of_axis`). In `E` only points with `|x| ≥ r` occur, and they are spacelike to `y`. So `E` is continuous across the line for `|Re v - Re ζ| < r - ρ`.
5. **The jump at real time** (`charge_of`, `jmp_bound`). Hence `N(ζ + t - iε, ζ) - N(ζ + t + iε, ζ)` has a limit as `ε → 0`, the limit does not depend on `t`, and it is holomorphic in `ζ`. At imaginary `ζ` and `t = 0` it is known
   from steps 1 and 2. So it is `⟨… (δV)(ζ, y) …⟩` for all `ζ`, with an error of at most `2 C ε`, where `C` is a bound for `E`. `C` is uniform on compact sets (`sid_bound`).
6. **The regulator** (`Ops`, `Reg`, `Smear`, `Comm`). In both orders put the field at `ζ = y⁰ + 2iε`, and the current at `x⁰ + iε` before it or at `x⁰ + 3iε` after it; the points `z'` move by `3iε`. This is a product
   of heat operators between the fields. It converges by the energy bounds, and step 5 gives the difference up to `O(ε)`. After smearing, `|x⁰ - y⁰| ≤ τ + ρ < r - ρ`; this is the condition `2ρ + τ < r`.
   Result (`element`): the identity between `A(z)` and `A(z')`.
7. **All words** (`Dense`, `Leaf`). A vector orthogonal to all `A(z)` at Euclidean points is orthogonal to them at all points of the tube, and then to all words, which are limits of smeared `A(z)`. Apply this on both sides.
   A general `V` is the sum of an even and an odd label.

## Files

| File | Content | uses |
| --- | --- | --- |
| `Strip` | steps 4 and 5 for abstract functions | `RealFlux.Holo` |
| `Slices` | step 2 for an abstract current | `RealFlux.Slices` |
| `Word`, `Point` | step 1 | `Recon` (points of a word) |
| `Ext`, `Conf` | step 3 and the geometry of the points | `Recon` (`WedgeExchange`) |
| `Kern`, `Axis` | the Euclidean kernel with a current, and the values at imaginary times | |
| `Flux`, `Jump`, `Bound` | steps 4 and 5 for the reconstructed theory | |
| `Ops`, `Reg`, `Smear`, `Comm` | step 6 | `Recon` (`PointPairing`, `PairBoundary`) |
| `Dense`, `Leaf` | step 7 and the theorem | `Recon` (`PointChain`, `ChainLimit`) |

`Recon` is the package of Hope7Happiness, [`reconstruction_leaves_20261230`](../reconstruction_leaves_20261230). `RealFlux` is [`flux_real_time_20261230`](../flux_real_time_20261230).

## Checks

```
python3 n1/research/ward_real_time_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. `wardAtRealTime` has the text of the leaf written out. The leaf is on `main` since
#1952, so the script also compiles `example : LatticeDag.ChargeWitness.WardAtRealTime := WardReal.wardAtRealTime`.

Results with Lean 4.19.0:

```
PASS 327 modules compiled, 17 of them here; 9 theorems use only Classical.choice, Quot.sound, propext; the leaf has its exact type.
```

The run was on this package merged with `main` at `3786a7498`, with base objects compiled from source.

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
