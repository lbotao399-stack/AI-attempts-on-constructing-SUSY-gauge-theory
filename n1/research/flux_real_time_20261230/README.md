# The charge at real time is the Euclidean flux

This directory proves the leaf `FluxAtRealTime` of [`lattice_gap_dag_20261229`](../lattice_gap_dag_20261229) in Lean, with its text unchanged: `RealFlux.fluxAtRealTime : FluxAtRealTime` has
no hypotheses.

**Statement.** Let `f` be a charge density, `f = η(t) χ(x)` with `∫ η = 1`, `supp η ⊆ [-τ, τ]` and `χ = 1` for `|x| ≤ r`. Let `g` have its support in the double cone `|t| + |x| < ρ`, and let
`2ρ + τ < r`. Let `h` be a cutoff function that is 1 near the support of `g`. Then

$$\langle\Omega,\{\bar J_0(f),J(g)\}\Omega\rangle=\sum_\nu\int\!\!\int \langle\bar J_\nu(x)J(y)\rangle_E\,\partial_\nu h(x)\,g(y)\,dx\,dy .$$

The left side is at real time, the right side is Euclidean.

**This does not change a score.** The leaf is one step of the node `VacuumEnergyZero`. The leaves about the lattice, in particular `BoxFlux`, are open.

## Relation to the notes

The argument is known: Locality (`overlap_locality_dec26.md`), proof of Theorem 2, step (6), and Operators, Theorem 4 (b) for the geometry. That proof assumes zero vacuum energy `e = 0`, and
uses locality at real time, energy bounds, and the theorem on the edge of the wedge for distributions.

**Here none of the four is used.** The leaf serves to prove `e = 0`, so it must not assume it. The proof below replaces them by one Euclidean rotation. From `Axioms` and `Built` it uses only: smooth point functions
and the exchange of odd labels, translations, rotations by unitary matrices, derivatives, the null labels, and the function in the tube with its Euclidean values and its boundary values.

## Proof

Write `J` for the field at the origin and `γ_ν(s, x) = ⟨J(0) J̄_ν(s, x)⟩` for the Euclidean function, for all `(s, x) ≠ 0`. It is smooth, and `Σ_ν ∂_ν γ_ν = 0`. Exchange of the two odd fields gives
`⟨J̄_ν(s, x) J(0)⟩ = -γ_ν(s, x)`.

1. **Two orders, one Euclidean function** (`axis`, `exchange`, `sides`). The order `J J̄` is a function `w₊(z, x)`, holomorphic for `Im z > 0`. Minus the order `J̄ J` is a function `w₋(z, x)`, holomorphic for
   `Im z < 0`. On the imaginary axis `z = is` both are `γ_0(s, x)`. With a regulator the functions depend only on the difference of the points (`difference`).
2. **The quarter turn** (`Turn`, `wide_continuous`). Rotate by 90° in the plane of the Euclidean time and a unit vector `n`. The point `(s, x)` gets the time `n·x`, and `-s` becomes its coordinate along `n`. For complex time
   `z = is` the imaginary part of the new point is `(n·x, (Re z) n)`. It lies in the forward cone when `|Re z| < n·x`. So with `n = x/|x|` each `γ_ν` continues to a function `E_ν(z, x)`, holomorphic
   in the **whole strip `|Re z| < |x|`**, across the real axis. This is locality of the two-point function; no complex Lorentz group is needed.
3. **The charge in one variable** (`charge_deriv`). Let `ψ` be a cutoff function on space, equal to `c` for `|x| ≤ R`, and `N_±(z) = ∫ w_±(z, x) ψ(x) dx`. On the imaginary axis conservation gives
   `N_±' = -i Σ_k ∫ E_k(z, x) ∂_k ψ(x) dx`. Both sides are holomorphic, so this holds for all `z` in the half plane with `|Re z| < R`.
4. **The commutator does not depend on the time** (`commutator`, `comm_bound`). Integrate step 3 from `0` to `t`, for `|t| < R`:

   $$N_+(t+i\varepsilon)-N_-(t-i\varepsilon)=\int\psi\,[\gamma_0(\varepsilon,\cdot)-\gamma_0(-\varepsilon,\cdot)]-i\int_0^t\!\!\sum_k\int[E_k(v+i\varepsilon,x)-E_k(v-i\varepsilon,x)]\,\partial_k\psi(x)\,dx\,dv .$$

   The last term goes to zero with `ε`, because `E_k` is continuous across the real axis. This is uniform in `|t| ≤ T < R` and in `ψ`.
5. **The jump is the flux** (`flux_slices`). For any `h` with compact support that is 1 near the origin, `∫ψ[γ_0(ε,·) - γ_0(-ε,·)]` tends to `-c Σ_ν ∫ γ_ν ∂_ν h`. This is the divergence theorem for the
   two half spaces `s > ε` and `s < -ε`. It also shows that the flux does not depend on `h`.
6. **Smearing** (`smeared_limit`, `euclid_side`). Shift each point `y` of the support of `g` to the origin. Then `|t| ≤ τ + ρ`, and the shifted cutoff function is constant for `|x| ≤ r - ρ`. The condition `τ + ρ < r - ρ` is
   exactly `2ρ + τ < r`. With `∫ η = 1` both sides are `(∫ g) L` with the same number `L`.

No bound on the growth of `w_±` near the real axis is needed: the ball `|x| < R`, where they are singular, enters only through `N_±`, and step 4 moves it to the imaginary axis.

## Files

| File | Content |
| --- | --- |
| `Holo` | uniqueness from the imaginary axis; integrals of holomorphic functions |
| `Slices` | steps 3 and 5 on the Euclidean side |
| `Core`, `Uniform`, `Smear` | steps 3, 4, 6, for abstract functions with the properties of steps 1 and 2 |
| `Turn` | the quarter turn with its two matrices in `SU(2)` |
| `TwoPoint`, `Data` | steps 1 and 2 for a reconstructed theory |
| `Leaf` | the theorem |

The first five files need only Mathlib.

## Checks

```
python3 n1/research/flux_real_time_20261230/verify.py               # the analysis
python3 n1/research/flux_real_time_20261230/verify.py --objects DIR
```

`DIR` holds the objects of `gap_of_theory_20261227/verify.py --out DIR`. The second run also checks that the theorem has exactly the type `LatticeDag.Energy.FluxAtRealTime`.

Results with Lean 4.19.0 against the DAG package at `3b4b14310`, in this order:

```
PASS 5 modules compiled, 5 of them here; 7 theorems use only Classical.choice, Quot.sound, propext.
PASS 220 modules compiled, 9 of them here; 13 theorems use only Classical.choice, Quot.sound, propext.
```

This is a machine check, not a review of the proof.

The proof was written by Claude (Anthropic, Opus 5.6), an AI. No person and no other model has reviewed it.
