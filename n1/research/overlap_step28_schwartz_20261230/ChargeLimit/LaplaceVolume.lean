import ChargeLimit.LaplaceBall

/-! A polynomial bound at arbitrary pairs of radii in product Haar measure. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

abbrev dim (E : Type) [Fintype E] := Module.finrank ℝ (Ambient E)

def volumeAt (E : Type) [Fintype E] (r : ℝ) :=
  (law E).real (cap 1 r)

lemma relative (E : Type) [Fintype E] (hr : 0 < r) (hR : 0 < R) :
    volumeAt E R * r^dim E ≤ (R+r)^dim E * volumeAt E (2*r) :=
  by
    letI : MeasurableSpace (Ambient E) := borel _
    letI : BorelSpace (Ambient E) := ⟨rfl⟩
    exact compare (point_cont E).measurable (cap_measurable 1 R)
      (a:=point (1:Links E)) (fun _ h => h) (fun y => off_center y hr) hr hR

theorem doubling (E : Type) [Fintype E] (hr : 0 < r) (hR : 0 < R) :
    volumeAt E (R*r) ≤ (2*R+1)^dim E * volumeAt E r := by
  have h := relative E (show 0 < r/2 by positivity) (show 0 < R*r by positivity)
  rw [show R*r+r/2 = (2*R+1)*(r/2) by ring, mul_pow, mul_assoc,
    mul_comm ((r/2)^dim E),← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem full (E : Type) [Fintype E] : volumeAt E 3 = 1 := by
  have h : cap (1 : Links E) 3 = univ := by
    apply eq_univ_of_forall
    intro F
    exact (cap_one (by norm_num : (0:ℝ) < 3)).mpr fun e =>
      (Force.chord_bound _).trans_lt (by norm_num)
  rw [volumeAt,h,probReal_univ]

theorem small_ball (E : Type) [Fintype E] (hr : 0 < r) :
    r^dim E ≤ (6+r)^dim E * volumeAt E r := by
  have h := doubling E hr (show 0 < 3/r by positivity)
  rw [div_mul_cancel₀ _ hr.ne',full] at h
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ r^dim E by positivity)
  rw [one_mul,mul_right_comm,← mul_pow,add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne',one_mul] at he
  norm_num at he
  exact he

end ChargeLimit.Laplace
