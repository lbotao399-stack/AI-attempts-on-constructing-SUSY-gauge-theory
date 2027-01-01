import TargetDistinctPairContacts.Rigidity
import TargetDistinctPairContacts.Square

/-! Nonnegative centered coefficients for any finite list of distinct full pairs on the actual overlap. A zero at the initial endpoint is allowed. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
variable (cut : Paper.Lattice N) (U : GaugeField N)
theorem sign {f : ℝ → ℂ} (hf : Continuous f) (im : ∀ s, (f s).im = 0)
    (h : 0 ≤ f 0) (z : ∀ s, s < 1 → f s ^ 2 = 0 → ∀ u, f u ^ 2 = 0)
    {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) : 0 ≤ f t := by
  refine Complex.nonneg_iff.mpr ⟨?_,(im t).symm⟩
  by_contra! e
  have c : Continuous (fun s => (f s).re) := Complex.continuous_re.comp hf
  obtain ⟨s,hs,v⟩ := intermediate_value_Icc' p c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f t).re (f 0).re from ⟨e.le,(Complex.nonneg_iff.mp h).1⟩)
  have lt := lt_of_le_of_ne hs.2 (fun a => e.ne (a ▸ v))
  have w : f s = 0 := Complex.ext v (im s)
  have y : f t = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp
    (z s (lt.trans_le q) (by rw [w]; norm_num) t)
  exact e.ne (by rw [y]; rfl)

theorem distinct (g : Regular U) (l : List (Slot N)) (hl : l.Nodup)
    {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1) :
    0 ≤ cofactor (overlap cut U) (word l t) := by
  apply sign (cofactor_cont (overlap cut U) l) (cofactor_real cut U g l)
    (cofactor_raw cut U g l) _ p q
  intro s r e u
  rw [square _ (overlap_transpose cut U g) l hl] at e ⊢
  exact persistent cut U g l r e u

theorem strict_before (g : Regular U) (l : List (Slot N)) (hl : l.Nodup)
    {t : ℝ} (p : 0 ≤ t) (q : t < 1) :
    0 < cofactor (overlap cut U) (word l t) ↔
    ∃ u, cofactor (overlap cut U) (word l u) ≠ 0 := by
  refine ⟨fun h => ⟨t,h.ne'⟩,?_⟩
  rintro ⟨u,h⟩
  refine lt_of_le_of_ne (distinct cut U g l hl p q.le) fun k => h ?_
  have z := square _ (overlap_transpose cut U g) l hl t
  rw [← k, zero_pow (by decide : (2:ℕ) ≠ 0)] at z
  apply (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [square _ (overlap_transpose cut U g) l hl]
  exact persistent cut U g l q z.symm u

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.sign
#print axioms TargetDistinctPairContacts.distinct
#print axioms TargetDistinctPairContacts.strict_before
