import LocalBounds.OddPower
import LocalBounds.LineMotion
import LocalBounds.BoostCover

/-!
# The translation averages of the existing bounded-band orbit

No independent action on a space of transfer profiles is chosen.
The group and norm laws use both inverses of the actual factors.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem Compose.orbit_action (T : Translations H) (x y : Spacetime) (A : OpH) :
    T.orbit (T.orbit A y) x = T.orbit A (x+y) := by
  simp only [Translations.orbit,T.mulL,T.mulR,mul_assoc]

def Compose.bandAction (T : Translations H) : BoostCover.Motion H where
  act := moveOperator T
  cont := by
    let L := ContinuousLinearMap.mul ℂ (OpH)
    have eq : moveOperator T = fun x => (L.flip (T.R x)).comp (L (T.L x)) := by
      funext x
      ext v
      rfl
    rw [eq]
    exact (L.flip.continuous.comp T.diffR.continuous).clm_comp
      (L.continuous.comp T.diffL.continuous)
  add := orbit_action T
  norm x A := by
    refine le_antisymm (T.bound A x) ?_
    have h := T.bound (T.orbit A x) (-x)
    rw [orbit_action,neg_add_cancel,T.origin] at h
    exact h
  vectors x u v := by
    refine ⟨ContinuousLinearMap.adjoint (T.L x) u,T.R x v,?_⟩
    intro V
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl

theorem Compose.band_low (m : Motion s) (A : OpH) (e : ℝ) (hr : r ≠ 0) :
    BoostCover.low (bandAction (m.tr e)) unitCut A r =
      operatorTest m e (UniformGradient.low r hr) A := by
  exact (UniformGradient.low_read r hr ((m.tr e).orbit A)).symm

def Compose.coneZero (T : Translations H) (A : OpH) : Prop :=
  BoostCover.weakZero (fun n => BoostCover.average (bandAction T) n A)

theorem Compose.cone_limit (T : Translations H) {U : ℕ → OpH} {A : OpH}
    (h : Tendsto U atTop (𝓝 A)) (hz : ∀ i, coneZero T (U i)) : coneZero T A := by
  intro u v
  refine BoostCover.extend_zero
    (fun X n => BoostCover.entry u v (BoostCover.average (bandAction T) n X))
    ‖BoostCover.entry u v‖ ?_ ?_
    (mem_closure_of_tendsto h (Eventually.of_forall fun i => mem_range_self i))
  · intro X Y n
    rw [← map_sub,← map_sub,dist_eq_norm]
    exact ((BoostCover.entry u v).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (BoostCover.average_bound (bandAction T) n _) (norm_nonneg _))
  · rintro _ ⟨i,rfl⟩
    exact hz i u v

theorem Compose.cone_dyadic {b Δ : ℝ} (hb : 0 < b)
    (habs : ∀ e : ℝ, ∀ he : 0 < e, ∀ U : OpH,
      ‖U‖ ≤ 2 * ‖operatorTest m e (UniformGradient.low (e*b)⁻¹
        (inv_ne_zero (mul_pos he hb).ne')) U‖)
    {A : Point s} (hΔ : 0 ≤ Δ) (hz : ∀ e, 0 < e → coneZero (m.tr e) (A.block e))
    {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ e ∈ Ioc (0:ℝ) 1, ∀ n : ℕ,
      let Y := fun j : ℕ => BoostCover.low (bandAction (m.tr e)) unitCut (A.block e)
        ((e*b)⁻¹ * 4^j)
      ‖Y n - Y (n+1)‖ ≤ (C * e^Δ) * (1/2:ℝ)^n) :
    singlePower A Δ := by
  refine ⟨4*C,hΔ,by positivity,?_⟩
  intro e he
  have h := mul_pos he.1 hb
  have ht : Tendsto (fun n : ℕ => (e*b)⁻¹ * 4^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).const_mul_atTop (inv_pos.mpr h)
  have k := (BoostCover.remove_zero (bandAction (m.tr e)) unitCut (A.block e)
    (fun n => by positivity) ht (hz _ he.1)
    (by norm_num : (1:ℝ)/2 < 1) (hs e he)).2 0
  rw [pow_zero,mul_one,band_low m _ _ (inv_ne_zero h.ne'),pow_zero,mul_one] at k
  exact (habs e he.1 _).trans ((mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

#print axioms XuGap.Compose.orbit_action
#print axioms XuGap.Compose.band_low
#print axioms XuGap.Compose.cone_limit
#print axioms XuGap.Compose.cone_dyadic
end XuGap
