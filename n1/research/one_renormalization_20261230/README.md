# One renormalization for the fields of all dimensions

This note answers a question on [`FreeLimit`, `Rotations` and the clauses `onto`, `dim`, `null`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8210494141):
[Field equations](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md) §5 does not show that the fields normalized at one **fixed** level give all fields. Is there one renormalization
for all dimensions for which it is known?

**Answer: yes, on the given notes.** Normalize the new labels of each dimension `w` at a small scale `a_{q(w)}` that depends on `w`. Every lattice then has one linear map from labels to lattice polynomials, as in
`Renormalization`, and up to each dimension it gives all fields. The scales `q(w)` and the map on each lattice are chosen once, before any subsequence. The limits of the coefficients can depend on the subsequence. For one fixed level the question stays open, but it is not needed.

The argument uses [Short distance](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md), Theorem 1 and (4), and Field equations, Theorem 1. **It is conditional on the same November inputs as these notes.**
The linear algebra is proved in Lean ([`OneChoice/Split.lean`](OneChoice/Split.lean)). No grade is changed.

## Setting

Fix a parity. `V_w` are the invariant polynomials of dimension `w`, and `𝒱_w` is the space of all `(v_{u,γ})` with `v_{u,γ} ∈ V_u`, `u + |γ| ≤ w`, where `v_{u,γ}` stands on the profile `∂^γ f`. The coordinates of
`𝒱_w` belong to one reference level `r_w` (Short §1), chosen once for each `w`. A change of the reference level is an invertible matrix that does not raise `u + |γ|` (Symmetry §1). It identifies `𝒱_w` with a subspace of
`𝒱_{w+1}`, so the `𝒱_w` form one filtered space `𝒱` of fields.

- `A_w = ⊕_{u ≤ w} V_u` are the labels, and `ι_w : A_w → 𝒱_w` puts a polynomial on the profile `f` itself, in the coordinates `r_w`. The change from `r_w` to `r_{w+1}` does not carry `ι_w` to `ι_{w+1}`.
- `ω` is a limit functional on a subsequence on which the matrices `𝓛_{q,r}`, `e_q`, the numbers `β_q` and all fields of all `𝒱_w` converge (Short §1). Every subsequence has such a further subsequence.
- `𝒩 ⊂ 𝒱` are the null fields of `ω`, and `𝒩⁰_w ⊂ 𝒱_w` those of the free theory, in the coordinates `r_w`. `𝒩 ∩ 𝒱_w` has the dimension of `𝒩⁰_w` (Field equations, Theorem 1).
- `I_q = a_r^{-4} 𝓛_{q,r}^{-1} E_q` on `𝒱_w`, `r = r_w`, is the change to the coordinates at the scale `a_q`: `O(I_q V; f) = O^{[q]}(E_q V; f)`. It is invertible and maps the vectors with `u + |γ| ≤ w'` to themselves for each `w' ≤ w`.
  `𝒩_q = I_q^{-1} 𝒩`.

**`I_q`, `𝒩`, `𝒩_q` and the maps `J_w`, `R` of step 2 depend on `ω`**, because two subsequences can have different limits of the matrices. The levels `q(w)`, the projections of step 2 and the map on each lattice do not.

## Step 1: a small scale that does not depend on the subsequence

**Lemma 1.** *For each `w` there is an index `j(w)` such that for every interior level `q` of larger index and every limit functional `ω` of the schedule, with its own `𝒩_q`,*

```
𝒱_w = ι_w A_w + 𝒩_q ∩ 𝒱_w .
```

*Proof.*

1. **Free theory.** `ι_w A_w + 𝒩⁰_w = 𝒱_w`, because `v` on `∂^γ f` is equal to `(-∂)^γ v` on `f` modulo the elements (S) of Field equations (1), and this does not change `u + |γ|`.
2. **Finitely many tests.** `𝒱_w` has finite dimension. So there are finitely many products of free fields with separated supports such that `V ∈ 𝒱_w` is in `𝒩⁰_w` if the free values of `Φ(V; f)` beside them are zero.
   Hence `dist(V, 𝒩⁰_w) ≤ C_w max |⟨Φ(V; f) ∏ Φ(v_i; f_i)⟩₀|`, with the maximum over these products.
3. **A rate.** Let `V ∈ 𝒩_q ∩ 𝒱_w`, `|V| = 1`. In `ω` the field `O^{[q]}(E_q V; ·)` is a number beside separated words. The free mean value of `Φ(V; f)` is zero. So Short distance (9), for one label and for the products in 2, gives
   `dist(V, 𝒩⁰_w) ≤ C'_w ε_q` with `ε_q = exp(-(1 + log log x_q)⁴)`. The onset of (9) and the constant depend on `w` and on the finite list of tests only, not on `ω`: in Short §§3–6 all bounds are uniform in the cutoff and the period, and
   an onset that depends on the period does not matter, because the cutoff is removed first at a fixed period.
4. **Open condition.** By 1 there is a complement `C` of `𝒩⁰_w` in `𝒱_w` with `C ⊂ ι_w A_w`. It does not depend on `ω`. Let `κ_w > 0` be the smallest distance of a unit vector of `C` from `𝒩⁰_w`. If `C'_w ε_q < κ_w`, then `C ∩ 𝒩_q = 0` by 3.
   Since `𝒩_q ∩ 𝒱_w` and `𝒩⁰_w` have the same dimension, `C + 𝒩_q ∩ 𝒱_w = 𝒱_w`. □

Field equations, Corollary 1, has the same argument for the complements `U_w`, along one functional. Step 3 makes the scale uniform. This is needed, because the renormalization of the programme is fixed before the subsequences are selected.

## Step 2: one map for all dimensions

Choose for each `w` an interior level `q(w)` of index larger than `j(w)`, and for each `ω` put `J_w = I_{q(w)} ι_w` on `A_w`. Let `Q_w` be a linear projection of all labels onto `A_w` that commutes with fermion parity and with the
reflections of the lattice. It exists: take the mean of any projection over this finite group (`OneMap.exists_proj` of the DAG package). Let `P_w = Q_w - Q_{w-1}`, and

```
R = Σ_w J_w P_w .
```

For each label the sum is finite. A label in a complement of `A_{w-1}` in `A_w` is normalized at the scale `a_{q(w)}`, up to labels of lower dimension.

**Lemma 2** (`Steps.glue_mem`, `Steps.glue_full`). *For every `ω`, with its own `R` and `𝒩`: `R A_w ⊂ 𝒱_w`, and `R A_w + 𝒩 ∩ 𝒱_w = 𝒱_w` for all `w`.*

*Proof.* The first part is clear. The second one is an induction. Let `X = P_w V` with `V ∈ A_w`. Then `P_w X = X`, so `R X - J_w X = Σ_{u<w} J_u P_u X` lies in `𝒱_{w-1}`. Also `J_w (V - X)` lies in `𝒱_{w-1}`. So `J_w V` is in
`R A_w + 𝒱_{w-1}`, and `𝒱_{w-1} ⊂ R A_{w-1} + 𝒩` by induction. By Lemma 1 the `J_w V` fill `𝒱_w` modulo `𝒩`. □

**On the lattice.** For a cutoff `N` and a period `d` let `J_w^{N,d}` be given by the same formula as `J_w`, with the matrices `e_{q(w)}` and `𝓛_{q(w),r_w}` of this lattice. These matrices exist only if the lattice is fine and large enough for the
level `q(w)`: the field in Short (7) starts at the level `q + 2K_q`, so `N ≥ q(w) + 2K_{q(w)}` is needed, and the period must be past its onset. **On all other lattices let `J_w^{N,d}` be the bare polynomial.** The switch is made
in each `J_w^{N,d}` for itself and not by the dimension of a label, so

```
ren = Σ_w J_w^{N,d} P_w
```

is linear. This is a map as in `Renormalization`:

- it depends on the lattice only;
- the part on `∂^γ f` has dimension at most `w - |γ|` (`ren_dim`);
- `ren_bound` holds. Where the matrices exist, they are bounded for each `w`, uniformly in the cutoff and the period, so the coefficients have the size of a normalization at a fixed level, with a constant that depends on `w`. The
  coefficients of a bare polynomial do not depend on the lattice, and the power of `a_N` in `ren_bound` is bounded below for the monomials that occur. So the constant does not depend on the period;
- it commutes with the lattice reflections and with parity, as `OneMap.Covariant` of the DAG package asks. The `P_w` and the bare polynomials do, `e_q` does by the proof of Short, Theorem 5, and `𝓛` by Reflection §5.

For each `w` and each period past its onset, only finitely many cutoffs use the bare polynomial. So on a subsequence as above `ren` tends to the `R` of its limit functional `ω`.

## What follows for the leaves

The leaves speak about every selection of subsequences on which the fields of the renormalization converge. Such a selection is first thinned until the matrices and all fields of all `𝒱_w` converge too. This does not change its limits, and then
Lemma 2 applies with the `R` and `𝒩` of this limit.

- **`onto`, `dim`.** Each field of `𝒱_w`, with any normalization and with derivatives on the profile, is the field of a label of dimension at most `w`.
- **`null`.** The labels in `A_w` whose field is a number have the same dimension as in the free theory. For each `w` this is one count with the coordinates `r_w`: `finrank_null` is used for `R`, `𝒩` and for `ι_w`, `𝒩⁰_w` (`Steps.null_count`, where the free
  data may depend on `w`). A null label of mixed parity has null parts, because `ren` commutes with parity, and a word of one parity sees one part only.
- **`Derivatives`.** `O(V; ∂_μ f)` with `V ∈ A_w` is a field in `𝒱_{w+1}`, so it is the field of a label of dimension at most `w + 1`.
- **`Rotations`.** The generators act on `𝒱_w / 𝒩` by Symmetry, Theorem 1, hence on the labels modulo null labels, with their dimensions. This needs nothing about the vacuum energy. The covariance of the correlation functions, which the leaf
  asks for, is Symmetry, Theorem 2 (b). **It needs vacuum energy zero, `e = 0`**, as the leaf itself says.
- **`FreeLimit`.** Choose linear maps `σ_u : 𝒱_u → A_u` with `R σ_u Y - Y ∈ 𝒩`; they exist by Lemma 2. Let `Y_{q,u}` be the part of `I_q ι_w V` with total weight `u`, and `T_q V = Σ_u σ_u Y_{q,u}`. Then the field of `T_q V` is the field `V` normalized at `a_q`,
  up to a number, so its two-point functions tend to the free ones by Short, Theorem 1. The leaf pairs `T_q V` with the reflected label of `T_q W`. The reflection carries `O^{[q]}(e_q(v); g)` to `O^{[q]}(e_q(θv); θg)` (Short, proof of Theorem 5), so this
  is again a two-point function of fields normalized at `a_q`.
  For the size, `|Y_{q,u}| ≤ C_ε a_q^{u-4-ε}` for every `ε > 0`. Symmetry, Lemma 3 (a) prints this with `ε = 1/100`. Its proof gives every `ε > 0`: powers of `P_q` and of `log M_{0,q}` are smaller than each power of `M_{0,q}`, and the factors
  `1 + C L^{-9/10}` of the single steps are close to one except for finitely many steps, since the ratios `L` tend to infinity along the schedule. This is `CanonicalSize` with `A_{q,u} V = a_q^{4-u} σ_u Y_{q,u}`. The maps `σ_u` depend on
  the selection, which the leaf allows.

## What is not shown

- Whether one fixed level gives all fields.
- Anything for ordinary polynomials: the fields here are ordered by themselves, as in the notes. The step to ordinary polynomials is `ContactIsLower` (#1884). It changes the lower subtractions and must be combined with the choice above.
- The small periodic torus and a residual mass.
- An explicit value of `q(w)`.
- The November inputs of the notes.

## Check

```
python3 n1/research/one_renormalization_20261230/verify.py [--lean LEAN] [--library DIR ...]
```

It compiles `Split.lean` with Mathlib only and prints the axioms. The author ran it on this version: `PASS 4 theorems use only Classical.choice, Quot.sound, propext.`

## Review

The version `f3d129f57` was reviewed by Gemini 4 Carbon High, with a check of the quotations by Claude Opus 5.6, both through Hope7Happiness
([comment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1905#issuecomment-8212145167)). The result was: the idea holds, and Lemma 1, item 3 in particular; six repairs are needed. This version makes them: the
dependence on `ω`, the bare polynomials on lattices that are too coarse, projections that commute with parity and reflections, one reference level for each `w` in the count, the premise `e = 0`, and the exponent and the reflection in `FreeLimit`.
**This version has not been reviewed.**

Written by Claude (Anthropic, Opus 5.6), an AI, through Li Botao's account.
