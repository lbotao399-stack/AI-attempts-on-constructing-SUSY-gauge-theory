import XuGap.ActualU1ResidualStageDec30
import ReflectedPair.GramLimit

/-! Finite ordered word pairs with the original residual-mass denominator.
Supply the reflected left factors in their actual order, including the
reflection phases. No finite reflection positivity is used. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
set_option maxHeartbeats 3500000

variable (s : ActualU1ResidualStage)

structure ReflectedWord where
  count : ℕ
  row : s.reference.gaugeConfig → Fin count → s.reference.slots → ℂ
  continuous : Continuous row
  gauge : s.reference.gaugeConfig → ℂ
  regular : Continuous gauge

variable {s} (a b : ReflectedWord s)

def ReflectedWord.integrand (U : s.reference.gaugeConfig) : ℂ :=
  (a.gauge U * b.gauge U) * ((gaugeDensity s.reference.beta U : ℂ) *
    fieldWord U s.mass (a.count + b.count) (Fin.append (a.row U) (b.row U)))

theorem ReflectedWord.integrable :
    Integrable (a.integrand b) (linkMeasure s.reference.geometry.n) := by
  letI : IsProbabilityMeasure (linkMeasure s.reference.geometry.n) := by
    unfold linkMeasure; infer_instance
  have hc : Continuous (fun U => Fin.append (a.row U) (b.row U)) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp a.continuous
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp b.continuous
  have h := (a.regular.mul b.regular).mul (actual_weighted_word_continuous
    s.reference.beta s.mass _ _ hc (actual_slack_admitted s.reference.beta))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def ReflectedWord.entry : ℂ :=
  ∫ U, a.integrand b U ∂linkMeasure s.reference.geometry.n

variable (s) (V : Type) [AddCommGroup V] [Module ℂ V]

structure ReflectedTable where
  n : ℕ
  m : ℕ
  left : Fin n → ReflectedWord s
  right : Fin m → ReflectedWord s
  bra : Fin n → V →ₗ[ℂ] ℂ
  ket : Fin m → V →ₗ[ℂ] ℂ
  live : s.Z ≠ 0

variable {s V} (R : ReflectedTable s V)

def ReflectedTable.raw (x y : V) : ℂ :=
  ∑ i, ∑ j, conj (R.bra i x) * R.ket j y * (R.left i).entry (R.right j)

def ReflectedTable.form : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ where
  toFun x := {
    toFun := fun y => R.raw x y / s.Z
    map_add' := by
      intro y z
      simp only [ReflectedTable.raw,map_add,mul_add,add_mul,Finset.sum_add_distrib,add_div]
    map_smul' := by
      intro c y
      simp only [ReflectedTable.raw,map_smul,smul_eq_mul,RingHom.id_apply,
        ← mul_div_assoc,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,ReflectedTable.raw,
      map_add,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,ReflectedTable.raw,
      map_smul,smul_eq_mul,map_mul,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem ReflectedTable.cost (x : V) (b : ℝ) :
    (R.form x x).re ≤ b^2 ↔ (R.raw x x * conj s.Z).re ≤ b^2 * Complex.normSq s.Z := by
  change (R.raw x x / s.Z).re ≤ _ ↔ _
  rw [Complex.div_re,← add_div,div_le_iff₀ (Complex.normSq_pos.mpr R.live),
    Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]

#print axioms XuGap.NativeSchwartz.ReflectedWord
#print axioms XuGap.NativeSchwartz.ReflectedWord.integrand
#print axioms XuGap.NativeSchwartz.ReflectedWord.integrable
#print axioms XuGap.NativeSchwartz.ReflectedWord.entry
#print axioms XuGap.NativeSchwartz.ReflectedTable
#print axioms XuGap.NativeSchwartz.ReflectedTable.raw
#print axioms XuGap.NativeSchwartz.ReflectedTable.form
#print axioms XuGap.NativeSchwartz.ReflectedTable.cost
end XuGap.NativeSchwartz
