import ChargeLimit.TonePhase

/-! A uniform phase estimate depending on the periodic distance rather than the coordinate representatives. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}

lemma half (N : ℕ+) : mesh (N*2) * 2 = mesh N := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  simp only [mesh,PNat.mul_coe,show (2:ℕ+).val = 2 by rfl,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma change (cut x y : Lattice N) (i j : Fin 4) :
    ∃ t : ℝ, |t| ≤ mesh N/2 * sep i x y ∧
      tone cut j y = phaseOf t * tone cut j x := by
  obtain ⟨z,hl,hr,hz⟩ := wrap x y i j
  let a : ℤ := 2 * ((y j).val - (x j).val : ℤ) - z
  have he : phaseOf (mesh (N*2) * (a:ℝ)) = 1 := Screening.integer _ _ hz
  refine ⟨mesh (N*2) * (z:ℝ),?_,?_⟩
  · have hw : |(z:ℝ)| ≤ sep i x y := by
      rw [abs_le]
      constructor
      · exact_mod_cast hl
      · exact_mod_cast hr
    rw [abs_mul,abs_of_pos (mesh_pos _),← half N,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ)≠0)]
    exact mul_le_mul_of_nonneg_left hw (mesh_pos _).le
  rw [tone_eq,tone_eq,← Screening.phase_add]
  have h : mesh N * ((y j).val - (cut j).val - 1) =
      (mesh (N*2) * (z:ℝ) + mesh N * ((x j).val - (cut j).val - 1)) + mesh (N*2) * (a:ℝ) := by
    simp only [a,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast,← half N]
    ring
  rw [h,Screening.phase_add,he,mul_one]

theorem travel (cut x y : Lattice N) (i j : Fin 4) :
    ‖tone cut j y - tone cut j x‖ ≤ mesh N / 2 * sep i x y := by
  obtain ⟨t,ht,e⟩ := change cut x y i j
  have hr : ‖tone cut j x‖ = 1 := by rw [tone_eq,phaseOf,Complex.norm_exp_ofReal_mul_I]
  rw [e,← sub_one_mul,norm_mul,hr,mul_one,phaseOf,mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rwa [Real.norm_eq_abs])

end ChargeLimit.GaugeWave
