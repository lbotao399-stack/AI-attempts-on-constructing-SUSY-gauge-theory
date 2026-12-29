import XuGap.ActualStationaryCompleteRawRead944
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Finite actual signed observer integrability from original positive
compact raw SU2 density and genuine bounded Borel complete coefficient.
No separate per-coordinate probability measure or unexplained Adm
integrability. Countable interacting sum still needs its true bound. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRawBoundedRead944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944

variable {K:Type*}[Fintype K]

theorem raw_density_continuous (y:ℝ)(Q:K→SU2):
    Continuous (fun V:K→SU2=>originalRawRosterDensity944 y Q V):=by
  unfold originalRawRosterDensity944
  apply continuous_finset_prod
  intro e _
  unfold originalNativeBondDensity944
  exact ((originalNativeBondRawContinuous944 y).comp
    ((continuous_apply e).mul continuous_const)).div_const _

theorem raw_density_nonnegative (y:ℝ)(hy:0≤y)(Q V:K→SU2):
    0≤originalRawRosterDensity944 y Q V:=
  Finset.prod_nonneg fun k _=>(originalNativeBondDensityPositive944 y hy (Q k) (V k)).le

theorem bounded_complete_raw_integrable (y:ℝ)(hy:0≤y)(Q:K→SU2)
    (f:(K→SU2)→ℂ)(hf:Measurable f)(C:ℝ)(hC:∀ V,‖f V‖≤C):
    Integrable (fun V=>f V*(originalRawRosterDensity944 y Q V:ℂ))
      (Measure.pi fun _ :K=>gaugeHaar):=by
  have hCont:=raw_density_continuous y Q
  have hi : Integrable (fun V=>originalRawRosterDensity944 y Q V)
      (Measure.pi fun _ :K=>gaugeHaar):=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (hi.const_mul C).mono'
  · exact (hf.mul (Complex.continuous_ofReal.measurable.comp hCont.measurable)).aestronglyMeasurable
  · filter_upwards [] with V
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (raw_density_nonnegative y hy Q V)]
    exact mul_le_mul_of_nonneg_right (hC V) (raw_density_nonnegative y hy Q V)

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {S O:Type*}[MeasurableSpace O] {y:ℝ}

/-- Exact complete observer with actual finite bounded measurable
output coordinate admissibility, no independent integrability field.
The literal physical out must still be supplied and measurable. -/
def boundedCompleteRawStep (hy:0≤y)
    (U:S→Config n)
    (s:S→Config n→Site m→A→ℝ)
    (b:S→Config n→(Site m→A)→Link m→B→ℝ)
    (t:S→Config n→(Site m→A)→(Link m→B)→T→ℝ)
    (Q:S→OriginalWholeTag944 m A B T→K→SU2)
    (out:S→OriginalWholeTag944 m A B T→(K→SU2)→O)
    (hs:∀ x j,∑ a,s x (U x) j a=1)
    (hb:∀ x i e,∑ j,b x (U x) i e j=1)
    (ht:∀ x i j,∑ k,t x (U x) i j k=1)
    (hout:∀ x R,Measurable (out x R)):
    CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y where
  U := U
  s := s
  b := b
  t := t
  Q := Q
  out := out
  hs := hs
  hb := hb
  ht := ht
  Adm F := Measurable F ∧ ∃ C:ℝ,∀ o,‖F o‖≤C
  integral x F hF R := by
    obtain ⟨hFM,C,hFC⟩:=hF
    exact bounded_complete_raw_integrable y hy (Q x R)
      (F∘out x R) (hFM.comp (hout x R)) C (fun V=>hFC (out x R V))

end XuGap.ActualStationaryCompleteRawBoundedRead944
end
#print axioms XuGap.ActualStationaryCompleteRawBoundedRead944.raw_density_continuous
#print axioms XuGap.ActualStationaryCompleteRawBoundedRead944.bounded_complete_raw_integrable
#print axioms XuGap.ActualStationaryCompleteRawBoundedRead944.boundedCompleteRawStep
