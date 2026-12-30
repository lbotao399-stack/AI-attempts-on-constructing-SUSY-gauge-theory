import XuGap.WardAdaptiveTable

/-!
# Rewrite every row with the two genuine positive probabilities
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.Measured.Sea (total total_pos probability)
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

def probabilityAt (v : ℝ) (s : Set (Config n)) :=
  (probability n β (nextMass m v)).real s

def physicalTotal (v : ℝ) (n : ℕ) [NeZero n] := total n β (nextMass m v)

theorem physicalTotal_pos (e : Even n) {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    0 < physicalTotal β m v n := total_pos β _ e (nextMass_pos m hv hu)

theorem event_probability (e : Even n) {v : ℝ} (hv : 0 < v) (hu : v < 1)
    {s : Set (Config n)} (hs : MeasurableSet s) :
    event β m v s = physicalTotal β m v n * probabilityAt β m v s := by
  have h := WardResolvent.sea_marginal β _ e (nextMass_pos m hv hu)
    (s.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  have he (U : Config n) :
      Measured.Sea.density β (nextMass m v) U * s.indicator (fun _ => (1:ℝ)) U =
        s.indicator (seaEntry β m v) U := by
    by_cases hp : U ∈ s <;> simp [hp,seaEntry]
  simp_rw [he] at h
  rw [integral_indicator hs] at h
  rw [probabilityAt,h,physicalTotal,mul_div_cancel₀ _ (total_pos β _ e (nextMass_pos m hv hu)).ne']
  rfl

variable {J : ℕ}

def overlapPart (b : ℝ) (i : Key J (slotCount n)) :=
  4^i.1.val * (probabilityAt β m (vAt b i) (cell (n:=n) β m b i) ^ 2 /
    probabilityAt β m (2*vAt b i) (cell (n:=n) β m b i))

def overlapSum (b : ℝ) (J n : ℕ) [NeZero n] :=
  ∑ i : Key J (slotCount n), overlapPart (n := n) β m b i

def prefactor (v : ℝ) (n : ℕ) [NeZero n] :=
  physicalTotal β m v n ^ 2 / (total n β m * physicalTotal β m (2*v) n)

theorem overlap_nn (b : ℝ) (i : Key J (slotCount n)) : 0 ≤ overlapPart (n:=n) β m b i :=
  mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) measureReal_nonneg)

theorem physical_row (e : Even n) {b : ℝ} (hb : 0 < b) (hs : 2*b^2 < 1)
    (i : Key J (slotCount n)) :
    squarePart (n := n) β m b i / total n β m =
      prefactor β m (vAt b i) n * overlapPart (n := n) β m b i := by
  have hf := cell_measurable β m e hb i
  have hv := slot_range hb hs i.1.val
  rw [squarePart, event_probability β m e (show 0 < vAt b i from hv.1)
      (by linarith [show 2*vAt b i < 1 from hv.2]) hf,
    event_probability β m e (show 0 < 2*vAt b i from by exact mul_pos (by norm_num) hv.1)
      hv.2 hf, prefactor,overlapPart]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

#print axioms XuGap.WardAdaptive.probabilityAt
#print axioms XuGap.WardAdaptive.physicalTotal
#print axioms XuGap.WardAdaptive.physicalTotal_pos
#print axioms XuGap.WardAdaptive.event_probability
#print axioms XuGap.WardAdaptive.overlapPart
#print axioms XuGap.WardAdaptive.overlapSum
#print axioms XuGap.WardAdaptive.prefactor
#print axioms XuGap.WardAdaptive.overlap_nn
#print axioms XuGap.WardAdaptive.physical_row

end XuGap.WardAdaptive
