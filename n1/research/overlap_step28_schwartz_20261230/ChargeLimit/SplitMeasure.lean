import ChargeLimit.FiniteSplit
import ChargeLimit.FiniteSpectrum
import ChargeLimit.ExactRank

/-! Atomic probability space for the numerical decomposition. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.GNS.Split
open Physical Ordered
variable {m : Word → ℂ} {k : ℕ} (D : Split m k)

def law : Measure (Fin D.n) := Measure.sum fun i => ENNReal.ofReal (D.p i) • Measure.dirac i

instance probability : IsProbabilityMeasure D.law where
  measure_univ := by
    rw [law,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (D.pos i).le),D.total,ENNReal.ofReal_one]

lemma mass (i : Fin D.n) : D.law {i} = ENNReal.ofReal (D.p i) := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype,Finset.sum_eq_single i]
  · simp [Measure.smul_apply]
  · intro j _ hj
    simp [Measure.smul_apply,Measure.dirac_apply',Set.indicator_of_notMem,hj]
  simp

lemma mass_real (i : Fin D.n) : D.law.real {i} = D.p i := by
  rw [Measure.real,D.mass,ENNReal.toReal_ofReal (D.pos i).le]

lemma ae_iff {P : Fin D.n → Prop} : (∀ᵐ i ∂D.law, P i) ↔ ∀ i, P i := by
  rw [ae_iff_of_countable]
  exact ⟨fun h i => h i (by rw [D.mass]; exact (ENNReal.ofReal_pos.mpr (D.pos i)).ne'),
    fun h i _ => h i⟩

lemma average (f : Fin D.n → ℂ) :
    MeanValue D.law f (∑ i, (D.p i:ℂ) * f i) where
  integrable := Integrable.of_finite
  mean := by
    rw [integral_fintype Integrable.of_finite]
    simp only [D.mass_real,← Complex.real_smul]

def tables (i : Fin D.n) := Tubes.euclidean (D.M i)

theorem table (i : Fin D.n) : WightmanData (D.tables i) := (D.axioms i).reconstruct.1
lemma number (i : Fin D.n) : (D.tables i).moment = D.M i := (D.axioms i).reconstruct.2

lemma word_mean : WordMean D.law (fun i => (D.tables i).moment) m := by
  intro w
  simp only [D.number]
  rw [D.mean w]
  exact D.average _

end ChargeLimit.GNS.Split
