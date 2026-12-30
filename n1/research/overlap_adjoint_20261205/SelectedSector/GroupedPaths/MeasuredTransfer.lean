import GroupedPaths.MeasurableEntries

/-! The projected inverse is measurable from the five numerical matrices. No regularity of a chosen path decomposition is needed for its signed evaluation. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [MeasurableSpace Ω] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

variable {V : Transfer Ω F G J} {C : Ω → Matrix (F ⊕ G) J ℂ}

structure Transfer.Measured (V : Transfer Ω F G J) : Prop where
  p : MeasurableEntries V.P
  h : MeasurableEntries V.H
  b : MeasurableEntries V.B
  f : MeasurableEntries V.AF
  g : MeasurableEntries V.AG

omit [DecidableEq F] [Fintype F] [Fintype G] [Fintype J] [DecidableEq J] in
theorem Transfer.Measured.projection (m : V.Measured) : MeasurableEntries V.projection := by
  rintro (i|i) (j|j)
  · exact m.p i j
  · exact measurable_const
  · exact measurable_const
  · exact ((MeasurableEntries.const 1).sub m.h) i j

omit [DecidableEq F] [Fintype J] [DecidableEq J] in
theorem Transfer.Measured.compressed (m : V.Measured) : MeasurableEntries V.compressed :=
  ((m.f.mul m.b).cols m.g).mul m.projection

omit [DecidableEq F] in
theorem Transfer.Measured.inverse (m : V.Measured) (k : Resolves V.projection V.compressed C) :
    MeasurableEntries C := by
  rw [show C = fun x => V.projection x * (V.compressed x)ᴴ *
      (V.compressed x * (V.compressed x)ᴴ)⁻¹ from funext k.original]
  exact (m.projection.mul m.compressed.adjoint).mul
    (m.compressed.mul m.compressed.adjoint).inv

omit [DecidableEq F] in
theorem Transfer.Measured.ends (m : V.Measured) (k : Resolves V.projection V.compressed C) :
    MeasurableEntries (V.internal C) ∧ MeasurableEntries (V.particleEnd C) ∧
    MeasurableEntries (V.holeEnd C) ∧ MeasurableEntries (V.outputGraph C) := by
  have u : MeasurableEntries (fun x => (C x).toRows₁) := fun i j => m.inverse k (.inl i) j
  have v : MeasurableEntries (fun x => (C x).toRows₂) := fun i j => m.inverse k (.inr i) j
  exact ⟨(m.b.mul u).mul m.f, v.mul m.f, ((m.b.mul u).mul m.g).mul m.h,
    fun i j => (((v.mul m.g).mul m.h) i j).neg⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Transfer.Measured
#print axioms XuGap.GroupedPaths.Transfer.Measured.projection
#print axioms XuGap.GroupedPaths.Transfer.Measured.compressed
#print axioms XuGap.GroupedPaths.Transfer.Measured.inverse
#print axioms XuGap.GroupedPaths.Transfer.Measured.ends
