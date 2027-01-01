import TargetReconstruction.Statements.Sectors

/-!
# What is left for `Paper.SuperYangMills`: the inputs

`Root` says that `Paper.SuperYangMills` follows from `Inputs`. The proof uses the theorems of this package for the rest: `Reconstruction`,
`Derivative`, `Sectors`, `Restriction`, `TargetOps`, `TargetWightman`, `InteractionFromEuclidean`, `OneSequence`. Each field of `Inputs` names the step of
`paper/main.tex` that has to supply it, and says whether there is a proof on paper (*paper*) or not (*open*). None of them is proved in Lean.

This file has definitions only. The conventions are those of `TargetReconstruction.Statements`.

* **No field contains `IsWightman`, `Supersymmetry` or `Interacting`.** These are conclusions.
* **Rotations are an input** (Step 17, in `Euclidean.rotation`). The forward cone that `Reconstruction` gives is derived from them. So it must not be
  used in a proof of Step 17, which needs the cone of Step 19 (b).
* **Not needed:** the integral of `T₀₀` (Step 23 (b)) and the anticommutators of the charges (Step 30 (b)). The algebra of the charges follows from the
  algebra of the variations of labels, because the charges annihilate the vacuum. That they do follows from their covariance and the uniqueness of the vacuum.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The coordinate vector of a field of the target. -/
abbrev unit (l : Field) : Field → ℂ := Pi.single l 1

/-- The combination of target labels that is the component `S^μ_α` in `Paper.QuantumTheory.supercurrent`. -/
def current (z y : ℂ) (μ α : Fin 4) : Field → ℂ :=
  ∑ ρ, ∑ σ, ∑ β, (z • (diracGamma ρ * diracGamma σ * diracGamma μ) + y • (diracGamma μ * diracGamma ρ * diracGamma σ)) α β •
    unit (.strength ρ σ β)

/-- The label `F_{ρσ} (γ^ρ γ^σ λ)_α` in `Paper.Supersymmetry.transformation`. -/
def varied (α : Fin 2) : Field → ℂ :=
  ∑ ρ, ∑ σ, ∑ β, (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β • unit (.strength ρ σ β)

/-- The span of the words with labels in `M`, applied to the vacuum. -/
def Theory.words (T : Theory V) (M : Set V) : Submodule ℂ T.domain :=
  Submodule.span ℂ {χ | ∃ (w : List (V × Test)) (Ω : T.domain), (Ω:T.H) = T.vacuum ∧ (∀ e ∈ w, e.1 ∈ M) ∧ χ = T.word w Ω}

/-- The same theory, seen by the fields of the target only. Its Euclidean correlations are those of the target theory. -/
def Theory.seen (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) : QuantumTheory where
  H := T.H
  vacuum := T.vacuum
  domain := T.domain
  field l := T.field (j (unit l))
  poincare := T.poincare
  continued l := T.continued fun i => j (unit (l i))

/-! ## The limit of the lattice theories -/

/-- **Steps 14 and 15**, with the bounds of Step 16. `m` counts the periods and `n` the cutoffs. First the cutoff is removed at a fixed period.
Convergence along one sequence is the special case in which nothing depends on `m`. `G` are the limits, for labels `j l`. -/
structure LatticeLimit (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ) : Prop where
  /-- Choices: cutoff function, spacings, couplings, periods, block form of the renormalization (Steps 13 to 15, *paper*). -/
  cutoff : IsCutoff c
  positive : ∀ m n, 0 < a m n
  spacing : ∀ m, Tendsto (a m) atTop (𝓝 0)
  coupling : ∀ m, Tendsto (β m) atTop atTop
  period : ∀ R : ℝ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, R ≤ (N m n : ℝ) * a m n
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  /-- Step 14, then Step 15 (*paper*). The comparison of the lattice of the flow with the lattice of the target is a part of it (not written). -/
  converges : ∃ S : ℕ → ∀ k, (Fin k → Field) → 𝓢(Fin k → Space, ℂ) → ℂ,
    (∀ k l f, TimeOrdered f → ∀ᶠ m in atTop,
      Tendsto (fun n => latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f) atTop (𝓝 (S m k l f))) ∧
    ∀ k l f, TimeOrdered f → Tendsto (fun m => S m k l f) atTop
      (𝓝 (∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i))))
  /-- The bounds of Steps 14 and 15 (*paper*), at decreasing times, uniform for large `m` and then large `n`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (C : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f

/-! ## Labels -/

/-- **The fields of the target among all fields.** If these equations hold only up to null labels, take `V` modulo null labels; the operations are
defined there, by `Euclidean.null_star` and `Euclidean.null_rot`. -/
structure TargetLabels (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) : Prop where
  /-- The operations of the target; they exist by `TargetOps`. -/
  target : ForTarget o'
  /-- The renormalized fields have the adjoints and the Lorentz transformation of the target (Steps 17 and 20, *paper*). -/
  star : ∀ v, j (o'.star v) = o.star (j v)
  rot : ∀ g v, j (o'.rot g v) = o.rot g (j v)
  /-- The field strength is antisymmetric (Step 14, *paper*). `Paper.fieldStrength` is so exactly. The renormalization `Z` has to respect it. -/
  antisymmetric : ∀ ρ σ α, j (unit (.strength ρ σ α)) = -j (unit (.strength σ ρ α))

/-- **Derivatives and variations of labels.** `d μ v` is the label of the derivative in the direction `μ` of Euclidean space. `δ α v` and `δstar α v` are the labels of the
flux of `S_α` and of its adjoint around the field `v`. All equations are for Euclidean correlations at different points: `IsNull` says that a field
vanishes beside others at a distance. No charge and no real time occur. -/
structure LabelLaws (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) : Prop where
  /-- Derivatives of local fields are local fields (Steps 14 to 16, *paper*). -/
  derivative : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
    HasDerivAt (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
      (G k x (Function.update u i (d μ v))) 0
  /-- The supercurrent is conserved (Step 26 (a), *paper*). The factor `I` belongs to the Euclidean time. -/
  conserved : ∀ α, IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))
  /-- The transformation law of the bilinears (Step 29, *paper*). -/
  w_ne : w ≠ 0
  upper : ∀ α, IsNull G (δ α (j (unit (.bilinear true))) - w • j (varied α))
  lower : ∀ α, IsNull G (δ α (j (unit (.bilinear false))))
  /-- The flux of `S*` in the flux of `S`, and in the other order: together they translate each field (Steps 23 (a) and 27 (a), *paper*). The derivatives stand
  for `P_μ`: `[P₃, φ] = ∂₃ φ` in Euclidean time and `[P_i, φ] = -i ∂_i φ`. A number `e` in the flux of `S` around `S*` has no effect here. -/
  algebra : ∀ α β v, IsNull G (δ α (δstar β v) + δstar β (δ α v) - (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v)
  /-- Two fluxes of `S` anticommute (Steps 27 (a) and 30 (b), *paper*). -/
  algebra_zero : ∀ α β v, IsNull G (δ α (δ β v) + δ β (δ α v))

/-! ## Charges in one sector -/

/-- **Step 28, and the covariance of Step 29** (*paper*), for one theory `T`. In the paper they use `e = 0`, Step 30 (a).

The vectors are words applied to the vacuum. On all smooth vectors `charge` is false: the norm of `S⁰(h R) Ω` grows with `R`, so the matrix elements are not bounded
uniformly. -/
structure Charges (o : Ops V) (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H) : Prop where
  adjoint : ∀ α, ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ, ⟪Qstar α ψ, (χ:T.H)⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ
  /-- The graded commutator with a field is the flux around it. The sign is in `o.par`. -/
  variation : ∀ α v (f g : Test), (∀ x, g x = conj (f x)) → ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
    ⟪(ψ:T.H), Q α (T.field v f χ)⟫_ℂ - ⟪(T.field (o.star (o.par v)) g ψ : T.H), Q α χ⟫_ℂ = ⟪(ψ:T.H), T.field (δ α v) f χ⟫_ℂ
  variation_star : ∀ α v (f g : Test), (∀ x, g x = conj (f x)) → ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
    ⟪(ψ:T.H), Qstar α (T.field v f χ)⟫_ℂ - ⟪(T.field (o.star (o.par v)) g ψ : T.H), Qstar α χ⟫_ℂ = ⟪(ψ:T.H), T.field (δstar α v) f χ⟫_ℂ
  /-- The charges commute with translations and form a Weyl spinor (Step 29). -/
  covariant : ∀ a A α, ∀ ψ ∈ T.words Set.univ, ∀ χ : T.domain, T.poincare a A ψ = χ → T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ
  /-- The charge is the limit of the integrals of `S⁰`, between words in the fields of the target. -/
  charge : ∀ α h, IsChargeSequence h → ∀ ψ ∈ T.words (Set.range j), ∀ χ ∈ T.words (Set.range j),
    Tendsto (fun R => ⟪(ψ:T.H), T.field (j (current z y 3 (Fin.castAdd 2 α))) (h R) χ⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), Q α χ⟫_ℂ)
  /-- The charges do not leave the closed subspace of the fields of the target. This does not follow from `charge`. In the paper it follows from strong convergence for
  special profiles in time. -/
  inside : ∀ α, ∀ ψ ∈ T.words (Set.range j), ∀ s > 0,
    (∃ χ ∈ T.words (Set.range j), ‖Q α ψ - χ‖ < s) ∧ ∃ χ ∈ T.words (Set.range j), ‖Qstar α ψ - χ‖ < s

/-! ## All inputs -/

/-- **Inputs.** `V` are the labels of all local fields, or of any smaller class that contains the fields of the target and is closed under the adjoint, rotations, derivatives and
the two variations. -/
structure Inputs where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  δstar : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  /-- The limits of the correlations at different Euclidean points. -/
  G : Points V
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  /-- Steps 14 and 15. -/
  limit : LatticeLimit G j c N a β Z
  /-- Steps 16, 17, 18 and the energy bounds of Step 20 (*paper*), for all labels in `V`. -/
  euclidean : Euclidean o G
  labels : TargetLabels o o' j
  /-- Steps 23 (a), 26 (a), 27 (a), 29. -/
  laws : LabelLaws G j d δ δstar z y w
  /-- **In almost every vacuum sector.** `T` is the theory that `Reconstruction` gives for `G`, and `F` are its sectors, which `Sectors` gives. A proof may use everything that these two
  theorems say, and `SectorIdentities`. The statement is for each such pair, since both theorems only say that one exists. -/
  charges : ∀ (T : Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, ∃ Q Qstar, Charges o (F s) j δ δstar z y Q Qstar
  /-- Step 22 (*open*), in almost every sector. The paper reduces it to two limits (i), (ii) for the average, which are open. -/
  interaction : ∀ (T : Theory V) (hT : Wightman o T), Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ᵐ s ∂P, LogarithmicTwoPoint ((F s).seen j) ∧ WickDefect ((F s).seen j)

/-- **The root.** -/
def Root : Prop := Nonempty Inputs → SuperYangMills

end
end TargetReconstruction
