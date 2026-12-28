import LocalBounds.CharacterWindow
import LocalBounds.CharacterPhase

/-!
# The physical translation law on the occupied part of the spectrum

The union of the positive integer windows need not contain every
abstract character. Strong exhaustion makes its complement invisible
to each square-integrable vector. No operator-norm continuity of the
uncut translations is imposed or used.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable (g : Generators m) (χ : motionAlgebra m →⋆ₐ[ℂ] ℂ)

theorem Compose.active_derivative (hc : Continuous χ) {n : ℕ}
    (hn : χ (windowOp m n) = 1) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => χ (moveOp m (t • Hook.e i))) (-Complex.I * (charAxis g χ i:ℂ)) 0 := by
  have hv := star_slope χ hc (f := fun t : ℝ => (cutMove m n (t • Hook.e i)).val)
    (fun _ => Subtype.property _) ((motionAlgebra m).smul_mem (momentum_member g n i) (-Complex.I))
    (cut_move_derivative g n i)
  change HasDerivAt (fun t : ℝ => χ (cutMove m n (t • Hook.e i)))
    (χ (-Complex.I • momentumOp g n i)) 0 at hv
  have h (x) : χ (cutMove m n x) = χ (moveOp m x) := by
    rw [cutMove,map_add,map_sub,map_mul,hn,map_one,mul_one,sub_add_cancel]
  simp only [h,map_smul,smul_eq_mul] at hv
  rw [axis_active g χ hn]
  exact hv

theorem Compose.active_translation (hc : Continuous χ) {n : ℕ}
    (hn : χ (windowOp m n) = 1) (x : Spacetime) :
    χ (moveOp m x) = phase (Spectral.split (-x)) (charFour g χ) := by
  refine four_character (fun y => χ (moveOp m y)) ?_ ?_ (charAxis g χ) (active_derivative g χ hc hn) x
  · have h : moveOp m 0 = 1 := Subtype.ext m.zero
    simp only [h,map_one]
  · intro u v
    have h : moveOp m (u+v) = moveOp m u * moveOp m v := Subtype.ext (m.add u v)
    simp only [h,map_mul]

theorem Compose.level_exhaust (s : Sector D) (v : H) :
    Tendsto (fun n : ℕ => s.P (level n) v) atTop (𝓝 v) := by
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,level] using
    (s.exhaust v).comp (tendsto_add_atTop_nat 1)

variable {Y : Type*} [MeasurableSpace Y] {η : Measure Y} (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 η)
    (c : Y → (motionAlgebra m →⋆ₐ[ℂ] ℂ))
    (act : ∀ (a : motionAlgebra m) v, ∀ᵐ z ∂η, W (a.val v) z = c z a * W v z)

include act in
theorem Compose.character_coverage (v : H) :
    ∀ᵐ z ∂η, (∃ n, c z (windowOp m n) = 1) ∨ W v z = 0 := by
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W.continuous.tendsto v).comp (level_exhaust s v))).exists_seq_tendsto_ae
  filter_upwards [hj,ae_all_iff.mpr (fun n => act (windowOp m n) v)] with z hz ha
  apply or_iff_not_imp_left.mpr
  intro h
  have hw (n : ℕ) : c z (windowOp m n) = 0 :=
    (window_value (c z) n).resolve_right (fun e => h ⟨n,e⟩)
  refine tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_))
  change (0:ℂ) = W ((windowOp m (j k)).val v) z
  rw [ha,hw,zero_mul]

include act in
theorem Compose.character_translation (hc : ∀ z, Continuous (c z)) (x : Spacetime) (v : H) :
    ∀ᵐ z ∂η, W (m.U x v) z = phase (Spectral.split (-x)) (charFour g (c z)) * W v z := by
  filter_upwards [character_coverage W c act v,act (moveOp m x) v] with z hz ha
  refine ha.trans ?_
  rcases hz with ⟨n,hn⟩ | h
  · rw [active_translation g _ (hc z) hn]
  · rw [h,mul_zero,mul_zero]

include act in
theorem Compose.character_form (positive : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (v w : H) (mul : ∀ᵐ z ∂η, W w z = (charFour g (c z)).1 * W v z) :
    0 ≤ (⟪v,w⟫_ℂ).re := by
  have eq (n : ℕ) : s.P (level n) w = (s.energy (s.cut.core (level_pos n).le v) : H) := by
    apply W.injective
    apply Lp.ext
    filter_upwards [act (windowOp m n) w,act (momentumOp g n 0) v,mul] with z hw hv h
    change W ((windowOp m n).val w) z = _
    rw [hw,h]
    have e : (momentumOp g n 0).val v = (s.energy (s.cut.core (level_pos n).le v) : H) := by
      change ((g.π 0).act (s.cut.core (level_pos n).le v) : H) = _
      rw [g.time]
      rfl
    rw [← e,hv,axis_window,mul_assoc]
    rfl
  have lim := (Complex.continuous_re.tendsto _).comp
    ((level_exhaust s v).inner (𝕜 := ℂ) (level_exhaust s w))
  refine ge_of_tendsto lim (Eventually.of_forall fun n => ?_)
  change 0 ≤ (⟪s.P (level n) v,s.P (level n) w⟫_ℂ).re
  rw [eq n]
  exact positive (s.cut.core (level_pos n).le v)

#print axioms XuGap.Compose.active_derivative
#print axioms XuGap.Compose.active_translation
#print axioms XuGap.Compose.level_exhaust
#print axioms XuGap.Compose.character_coverage
#print axioms XuGap.Compose.character_translation
#print axioms XuGap.Compose.character_form
end XuGap
