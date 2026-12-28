import LocalBounds.TableSmooth
import LocalBounds.OperatorForm

/-!
# Derivative of the actual time smear on a finite energy window

The same derivative will be identified on the common domain by
injectivity of all the positive energy compressions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

def Compose.moveOperator (tr : Translations H) (x : Spacetime) : (OpH) →L[ℂ] (OpH) where
  toFun T := tr.orbit T x
  map_add' T U := by simp only [Translations.orbit,mul_add,add_mul]
  map_smul' c T := by
    simp only [Translations.orbit,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  cont := by unfold Translations.orbit; fun_prop

theorem Compose.line_translate (he : 0 < e) (x : Spacetime) :
    s.compress he.le (lineOperator g pos A f x) =
      (m.tr e).orbit (s.compress he.le (lineOperator g pos A f 0)) x := by
  rw [line_cut g pos A f he x,line_cut g pos A f he 0]
  simp only [zero_add]
  let L := moveOperator (m.tr e) x
  change _ = L _
  rw [← L.integral_comp_comm (time_block_int A f m e)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  change f t • _ = f t • (m.tr e).orbit _ x
  simp only [Translations.orbit,Translations.mulL,Translations.mulR,mul_assoc]

theorem Compose.translation_cut (he : 0 < e) (w : Spacetime) (U : Ops D) :
    s.compress he.le (translationAction (generatorField g w) U) =
      partialSum g he.le (vectorWeights w) (s.compress he.le U) := by
  change cutWord s he.le _ = _
  rw [translationAction,LinearMap.smul_apply,generatorField]
  rw [weighted_commutator (cutWord s he.le) U (fun i => g.π i)
    (fun i => (w i : ℂ)) Complex.I]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := g.bracket he i U
  rw [Generators.omega,dif_pos he] at eq
  exact congrArg (fun V : OpH => vectorWeights w i • V) eq

theorem Compose.line_derivative (he : 0 < e) (w : Spacetime) (t : ℝ) :
    HasDerivAt (fun u : ℝ => s.compress he.le (lineOperator g pos A f (u • w)))
      (s.compress he.le (translationAction (generatorField g w)
        (lineOperator g pos A f (t • w)))) t := by
  rw [translation_cut g he]
  simp_rw [fun u : ℝ => line_translate g pos A f he (u • w)]
  exact vector_orbit g he _ _ _

theorem Compose.weighted_cont (he : 0 < e) :
    Continuous fun T => s.compress he.le (weightedMap g pos f n T) := by
  let B := (weightedMap g pos f n).restrictScalars ℝ
  have h : Continuous (rawColumn s he.le B) :=
    column_cont s he.le (weighted_weak g pos f n)
  exact continuous_const.mul h

#print axioms XuGap.Compose.line_translate
#print axioms XuGap.Compose.translation_cut
#print axioms XuGap.Compose.line_derivative
#print axioms XuGap.Compose.weighted_cont
end XuGap
