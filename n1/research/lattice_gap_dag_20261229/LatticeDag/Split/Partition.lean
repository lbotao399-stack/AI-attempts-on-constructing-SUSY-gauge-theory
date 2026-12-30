import LatticeDag.Energy.Family

/-!
# The partition functions on the complex disk, by formulas

`Disk` has the continuations `F`, `FP` as data. In the notes they are formulas: `D(δ) = e^{-u₀(δ)} 𝒵(β_bare(δ))` with the scalar `u₀` and the bare coupling at the complex
displacement `δ`. With the formulas (`Formulas`) the leaf `PartitionSize` splits into a closed routine leaf, `PartitionHolomorphic`, and the bound of the notes, `PartitionBound`.
-/

noncomputable section
open MeasureTheory LatticeGap LatticeDag.BoundsSplit XuGap.ActualFiniteSU2OverlapU01

namespace LatticeDag.Energy

/-- The Wilson weight of one plaquette at a complex bare coupling. -/
def weightC (β : ℂ) (u : Mat2) : ℂ := Complex.exp (β / 2 * traceReal u) * collar u

/-- `Z_A` and `Z_P` at gluino mass 0 and a complex bare coupling. Only the gauge weight depends on it. -/
def zA (n : ℕ) [NeZero n] (β : ℂ) : ℂ :=
  ∫ U : Config n, (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4, if μ < ν then weightC β (plaquette U x μ ν) else 1) * vacuum U 0 ∂linkMeasure n
def zP (n : ℕ) [NeZero n] (β : ℂ) : ℂ :=
  ∫ U : Config n, (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then weightC β (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) else 1) * Magnetic.berezin U 0 1 ∂linkMeasure n

theorem weight_real (β : ℝ) (u : Mat2) : weightC β u = (plaquetteWeight β u : ℂ) := by simp [weightC, plaquetteWeight]

/-- At a real coupling these are the integrals that are used everywhere. -/
theorem zA_real (n : ℕ) [NeZero n] (β : ℝ) : zA n β = denominator (n := n) β 0 := by
  unfold zA denominator gaugeDensity
  congr 1; ext U; congr 1; push_cast
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  split_ifs <;> simp [weight_real]
theorem zP_real (n : ℕ) [NeZero n] (β : ℝ) : zP n β = Magnetic.vacuum n β 0 := by
  unfold zP Magnetic.vacuum Magnetic.integral Magnetic.gaugeDensity
  congr 1; ext U; congr 1; push_cast
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  split_ifs <;> simp [weight_real]

/-- **Leaf. Routine, closed.** Both integrals are entire functions of the bare coupling: it occurs only in the exponent of the Wilson weight, and the space of link fields is compact. -/
def PartitionHolomorphic : Prop := ∀ (n : ℕ) [NeZero n], Differentiable ℂ (zA n) ∧ Differentiable ℂ (zP n)

/-- **Choice.** What `F` and `FP` are in the notes. `W` is the scalar `u₀` at a complex displacement. It is holomorphic on the disk: "The densities, scalars and integrals in (1)
are holomorphic in the displacement on the disk before norms are taken." [First boxes §1, after (1), OA `overlap_division_small_dec24.md`; the disk there is `|δ| < r₀/8`.
`FP` has the scalar and the coupling of `F`: Vacuum energy (2)] -/
structure Formulas {fam : CouplingFamily} (S : Disk fam) (W : ℕ → ℕ → ℂ → ℂ) : Prop where
  W_eq : ∀ i N, ∀ δ ∈ fam.I, W i N δ = (S.w δ i N : ℂ)
  W_hol : ∀ i N, DifferentiableOn ℂ (W i N) (Metric.ball 0 S.R)
  F_def : ∀ i N z, S.F i N z = Complex.exp (-W i N z) * zA ((fam.tr fam.lo).size i N) (S.b i N z)
  FP_def : ∀ i N z, S.FP i N z = Complex.exp (-W i N z) * zP ((fam.tr fam.lo).size i N) (S.b i N z)

/-- **Leaf. Core.** The bound of `PartitionSize`, uniform in period and cutoff. [OA First boxes (1), third line:
`sup_{|z|<1} |D_{i,N}(z)| ≤ e^(M V₀)`, where `D = e^(-u₀) Z`; for the twisted boundary condition Vacuum energy, Lemma 1 (b)] -/
def PartitionBound {fam : CouplingFamily} (S : Disk fam) : Prop :=
  ∃ M : ℝ, ∀ i N, ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖S.F i N z‖ ≤ Real.exp (M * S.L i ^ 4) ∧ ‖S.FP i N z‖ ≤ Real.exp (M * S.L i ^ 4)

/-- **`PartitionSize`** from the routine leaf, the core bound and `CouplingRate`, which has the holomorphy of the bare coupling. -/
theorem partitionSize {fam : CouplingFamily} {S : Disk fam} {W : ℕ → ℕ → ℂ → ℂ} (f : Formulas S W) (h : PartitionHolomorphic)
    (c : CouplingRate S) (b : PartitionBound S) : PartitionSize S := by
  obtain ⟨M, hM⟩ := b
  obtain ⟨C, hC⟩ := c
  refine ⟨M, fun i N => ⟨?_, ?_, hM i N⟩⟩
  · exact (((f.W_hol i N).neg.cexp).mul ((h _).1.comp_differentiableOn (hC i N).1)).congr fun z _ => f.F_def i N z
  · exact (((f.W_hol i N).neg.cexp).mul ((h _).2.comp_differentiableOn (hC i N).1)).congr fun z _ => f.FP_def i N z

end LatticeDag.Energy

#print axioms LatticeDag.Energy.partitionSize
#print axioms LatticeDag.Energy.zA_real
#print axioms LatticeDag.Energy.zP_real
