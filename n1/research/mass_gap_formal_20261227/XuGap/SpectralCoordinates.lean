import XuGap.SectorInterior
import XuGap.ConeDensity

/-!
# Multiplication coordinates for a joint spectral measure

Only the indicated vectors and their bounded spectral multipliers
enter this representation. Other sectors may have singular measures,
even an uncountable family on disjoint mass shells.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : JointSpectrum H}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}


theorem joint_split (k : Momentum) : jointVector (splitPosition k) = k := by
  ext j
  cases j using Fin.cases <;> rfl

theorem split_joint (p : FourMomentum) : splitPosition (jointVector p) = p := by
  apply Prod.ext
  · rfl
  · ext j
    rfl

/-- Linear representatives for the joint multiplication model, allowing
arbitrary multiplicity and point spectrum. The exceptional sets can
depend on the vector and the symbol. -/
structure SpectralCoordinates (J : JointSpectrum H) (μ : Measure Momentum)
    (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (M : Set H) where
  eval : Momentum → H →ₗ[ℂ] Y
  meas : ∀ x ∈ M, StronglyMeasurable fun k => eval k x
  norm : ∀ x ∈ M, J.vectorMeasure x = spectralDensity μ (fun k => ‖eval k x‖^2)
  multiply : ∀ f, BoundedSymbol f → ∀ x ∈ M, ∀ᵐ k ∂μ,
    eval k (J.read f x) = f (splitPosition k) • eval k x

variable {M : Set H} (D : SpectralCoordinates J μ Y M)

theorem SpectralCoordinates.energy (e : ℝ) (x : H) (hx : x ∈ M) :
    ∀ᵐ k ∂μ, D.eval k (J.cut e x) = if k 0 ≤ e then D.eval k x else 0 := by
  filter_upwards [D.multiply _ (energySymbol_bounded e) x hx] with k hk
  rw [JointSpectrum.cut,hk,energySymbol,ite_smul,one_smul,zero_smul]
  rfl

theorem SpectralCoordinates.future (x : H) (hx : x ∈ M) :
    ∀ᵐ k ∂μ, ‖(splitPosition k).2‖ ≤ k 0 ∨ D.eval k x = 0 := by
  let f : FourMomentum → ℂ := fun p => if ‖p.2‖ ≤ p.1 then 0 else 1
  have h : BoundedSymbol f := by
    refine ⟨Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst)
      measurable_const measurable_const,1,fun p => ?_⟩
    unfold f
    split <;> simp
  have hz : J.read f x = 0 := J.future_zero h (by intro p hp; simp [f,hp]) x
  filter_upwards [D.multiply f h x hx] with k hk
  by_cases hw : ‖(splitPosition k).2‖ ≤ k 0
  · exact Or.inl hw
  right
  rw [hz,map_zero,show f (splitPosition k) = 1 from if_neg hw,one_smul] at hk
  exact hk.symm

open scoped Classical in
theorem SpectralCoordinates.forward (e : ℝ) (x : H) (hx : x ∈ M) :
    ∀ᵐ k ∂μ, D.eval k (J.cut e x) =
      if k ∈ forwardCut e then D.eval k x else 0 := by
  filter_upwards [D.energy e x hx,D.future x hx] with k hc hf
  rw [hc]
  rcases hf with h|h
  · have a := forward_iff_le (splitPosition k) h e
    rw [joint_split] at a
    simp only [a]
    rfl
  · simp [h]

#print axioms XuGap.joint_split
#print axioms XuGap.split_joint
#print axioms XuGap.SpectralCoordinates.energy
#print axioms XuGap.SpectralCoordinates.future
#print axioms XuGap.SpectralCoordinates.forward

end XuGap
