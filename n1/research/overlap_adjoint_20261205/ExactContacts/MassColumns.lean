import ExactContacts.MassEntries
import ExactContacts.StrengthProfile

/-!
# The original unnormalized column at positive mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def massiveColumn (β m : ℝ) (w : Point n → Point n → ℝ) (U : Config n) :=
  ∑ p, ∑ q, w p q * massiveEntry β m p q U

def massiveIntegral (β m : ℝ) (w : Point n → Point n → ℝ) :=
  ∫ U, massiveColumn β m w U ∂linkMeasure n

theorem massive_integrable (b : Geometry) (β m : ℝ) (w : Point b.n → Point b.n → ℝ) :
    Integrable (massiveColumn β m w) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  refine integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => ?_
  exact ((massiveEntry_cont b β m p q).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _

theorem column_zero (b : Geometry) (β : ℝ) (w : Point b.n → Point b.n → ℝ) (U : Config b.n) :
    massiveColumn β 0 w U = pairedColumn β w U := by
  simp only [massiveColumn,pairedColumn,entry_zero b]

variable {P : Programme} {X : Xi.Auxiliary P} {i : ℕ} {f g : GoT.Test} {m : ℝ}
    (t : Profiles X.d f g) (s : 2*X.d ≤ P.tr.side i) (N : ℕ) (u : 0 ≤ m) (v : m ≤ 1)

include t u v in
theorem physical_term (U : Config (X.size N)) (p q : Point (X.size N)) :
    (twistedGauge (P.tr.β i N) U : ℂ) *
      ((cell X.d f (fraction p.1) : ℂ) * (cell X.d g (fraction q.1) : ℂ) *
        gaussian (charge * deformed (Magnetic.overlap U) m) (mark p * mark q)) =
    ((profileMask X N f g p q * massiveEntry (P.tr.β i N) m p q U : ℝ) : ℂ) := by
  rw [unit_site,unit_site,massiveEntry]
  by_cases h : twistedGauge (P.tr.β i N) U = 0
  · simp [h]
  split
  next e =>
    rw [e,←Complex.ofReal_mul,no_same_site t N,Complex.ofReal_zero,zero_mul,
      mul_zero,mul_zero,Complex.ofReal_zero]
  next e =>
    rw [switched_reading (X.lattice N) ((gauge_eq (P.tr.β i N) U) ▸ h) e u v,
      Complex.ofReal_mul,Complex.ofReal_mul,profileMask,Complex.ofReal_mul,mul_left_comm]
    rfl

include t s u v in
theorem massive_read (U : Config (X.size N)) :
    (Magnetic.gaugeDensity (P.tr.β i N) U : ℂ) *
      Magnetic.berezin U m (X.plus i N f U * X.plus i N g U) =
      (((X.Z i N * P.tr.a N)^2 *
        massiveColumn (P.tr.β i N) m (profileMask X N f g) U : ℝ) : ℂ) := by
  rw [aligned_pair X s N f (t.sep.1 f (by simp)).2,aligned_pair X s N g (t.sep.1 g (by simp)).2,
    LatticeDag.Exchange.magnetic_eq,Magnetic.majorana,←deform_eq,read_all,map_mul,
    read_smear,read_smear,smul_mul_smul_comm,map_smul,smul_eq_mul,
    weighted_cell t.left,weighted_cell t.right,expand_period,←gauge_eq,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_mul,←sq,mul_left_comm]
  simp only [massiveColumn,Finset.mul_sum,Complex.ofReal_sum,physical_term t N u v]

def massivePair (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) (m : ℝ) :=
  Magnetic.integral (P.tr.β i N) m (fun U => X.plus i N f U * X.plus i N g U) /
    Magnetic.vacuum (X.size N) (P.tr.β i N) m

end ExactContacts.Marked
