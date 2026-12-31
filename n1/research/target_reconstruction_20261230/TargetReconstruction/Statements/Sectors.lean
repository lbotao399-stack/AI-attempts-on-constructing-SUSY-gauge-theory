import TargetReconstruction.Statements

/-!
# Vacuum sectors (Step 21): statements

`Sectors` starts from a theory that may have several vacua and writes it as an average over theories with one vacuum. The input has the type that
`Reconstruction` gives. So this step comes before `Restriction`, which changes the domain; `Restriction` is then applied to each sector.
This file has definitions only.
-/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `T` is the average of the theories `F s`, with the same labels and the same operations on labels.

There is no clause `Continues`: the correlations of a sector are defined by its function `continued`. -/
structure Decomposes (o : Ops V) (T : Theory V) (hT : Wightman o T) {S : Type} [MeasurableSpace S] (P : Measure S) (F : S → Theory V) : Prop where
  prob : IsProbabilityMeasure P
  /-- Each sector satisfies the axioms, with the same bounds as `T` has, and has one vacuum. (There is an exceptional null set at first. A sector outside
  it can be used in its place.) Step 28 uses `Regular` in each sector. -/
  wightman : ∀ s, Wightman o (F s)
  regular : ∀ s, Regular (F s)
  unique : ∀ s, (F s).Unique
  /-- The functions `continued` average, in the whole tube, and they are bounded on compact sets uniformly in `s`. -/
  average : ∀ {k : ℕ} (v : Fin k → V), ∀ z ∈ tube k, Integrable (fun s => (F s).continued v z) P ∧ ∫ s, (F s).continued v z ∂P = T.continued v z
  bounded : ∀ {k : ℕ} (v : Fin k → V) (K : Set (Fin k → Fin 4 → ℂ)), IsCompact K → K ⊆ tube k → ∃ C : ℝ, ∀ s, ∀ z ∈ K, ‖(F s).continued v z‖ ≤ C
  /-- The same for test functions, in the form of `Paper.SuperYangMills`. -/
  smeared : ∀ {k : ℕ} (v : Fin k → V) (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
    Integrable (fun s => ∫ y, f y * (F s).continued v (euclidean y)) P ∧
      ∫ s, (∫ y, f y * (F s).continued v (euclidean y)) ∂P = ∫ y, f y * T.continued v (euclidean y)
  /-- The average over a part `A` of the sectors belongs to a vector that is invariant under translations. So an identity that holds in `T` beside each
  such vector holds in almost every sector. This is how the charges pass (`SectorCharges`). -/
  part : ∀ A : Set S, MeasurableSet A → ∃ Ω' : T.domain, (∀ a, T.poincare a 1 Ω' = Ω') ∧ (A = Set.univ → (Ω':T.H) = T.vacuum) ∧
    ∀ w : List (V × Test),
      Integrable (fun s => ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(wightman s).vacuum_mem⟩⟫_ℂ) P ∧
      ∫ s in A, ⟪(F s).vacuum, (F s).word w ⟨(F s).vacuum,(wightman s).vacuum_mem⟩⟫_ℂ ∂P = ⟪(Ω':T.H), T.word w ⟨T.vacuum,hT.vacuum_mem⟩⟫_ℂ
  /-- Linear equations between fields pass to almost every sector: labels with the field zero, derivatives, conservation laws. -/
  equation : ∀ (n : ℕ) (v : Fin n → V) (D : Fin n → Test →L[ℂ] Test), (∀ f ψ, ∑ i, T.field (v i) (D i f) ψ = 0) →
    ∀ᵐ s ∂P, ∀ f ψ, ∑ i, (F s).field (v i) (D i f) ψ = 0

/-- **R2. Sectors** (Step 21). A theory with countably many independent labels is an average of theories with one vacuum.

Hypotheses: `Wightman` and `Regular` from Steps 19 and 20 (`Reconstruction`). Uniqueness of the vacuum, supersymmetry and the Euclidean data are not
used. -/
def Sectors : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T), Regular T →
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (F : S → Theory V), Decomposes o T hT P F

/-! ## Charges -/

/-- Supercharges as operators on the domain, with their action on all labels. The first four clauses are those of `Paper.Supersymmetry`.
`δ` and `δstar` are the variations of labels. -/
structure ChargeLaws (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.domain) : Prop where
  adjoint : ∀ α (ψ χ : T.domain), ⟪(Qstar α ψ : T.H), χ⟫_ℂ = ⟪(ψ:T.H), Q α χ⟫_ℂ
  algebra : ∀ α β (ψ χ : T.domain), ⟪(Qstar α ψ : T.H), Qstar β χ⟫_ℂ + ⟪(Q β ψ : T.H), Q α χ⟫_ℂ =
    2 * ∑ μ, sigma μ α β * ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ
  algebra_zero : ∀ α β (ψ χ : T.domain), ⟪(Qstar α ψ : T.H), Q β χ⟫_ℂ + ⟪(Qstar β ψ : T.H), Q α χ⟫_ℂ = 0
  covariant : ∀ a A α (ψ χ : T.domain), T.poincare a A ψ = χ → T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • (Q β χ : T.H)
  /-- The graded commutator with a field. The sign is `+` between the two terms for a fermionic label. -/
  variation : ∀ α v f χ, Q α (T.field v f χ) - T.field (o.par v) f (Q α χ) = T.field (δ α v) f χ
  variation_star : ∀ α v f χ, Qstar α (T.field v f χ) - T.field (o.par v) f (Qstar α χ) = T.field (δstar α v) f χ

/-- **R2, charges** (Step 21 (b)). If the average has supercharges, so has almost every sector, with the same variations of labels.

Hypotheses: `Decomposes` from `Sectors`; `ChargeLaws` for the average from Steps 28 to 30, where the vacuum energy is zero (`ChargeDomain` makes the
charges operators on the domain). Steps 28 to 30 are done in each sector, so this statement is not needed, and no proof is planned. -/
def SectorCharges : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V) (hT : Wightman o T), Regular T →
    (∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
    ∀ (δ δstar : Fin 2 → V →ₗ[ℂ] V) (Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.domain), ChargeLaws o T δ δstar Q Qstar →
      ∀ᵐ s ∂P, ∃ Q' Qstar' : Fin 2 → (F s).domain →ₗ[ℂ] (F s).domain, ChargeLaws o (F s) δ δstar Q' Qstar'

end
end TargetReconstruction
