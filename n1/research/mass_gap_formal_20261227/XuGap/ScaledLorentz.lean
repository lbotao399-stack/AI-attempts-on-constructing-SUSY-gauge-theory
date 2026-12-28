import XuGap.BoostPull
import XuGap.OddClock

/-!
# Change of length unit on the complete translation spectrum

Duality of the characters already forces homogeneity of the Lorentz
action on momenta. No extra action on the rescaled sector is supplied.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

theorem timePhase_injective : Function.Injective timePhase := by
  have hd (z : ℝ) : HasDerivAt (timePhase z) ((z : ℂ)*Complex.I) 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (z : ℂ)).mul_const Complex.I).cexp
    unfold timePhase
    simpa using h
  intro x y h
  have a := hd x
  rw [h] at a
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (a.unique (hd y)))

theorem translationWave_separates {p q : FourMomentum}
    (h : ∀ x, translationWave x p = translationWave x q) : p = q := by
  have k (j : Fin 4) : component j p = component j q := by
    apply timePhase_injective
    funext t
    rw [← axis_wave,← axis_wave,h]
  exact Prod.ext (by simpa only [component_zero] using k 0)
    (by ext i; simpa only [component_succ] using k i.succ)

theorem translationWave_scale (c : ℝ) (x p : FourMomentum) :
    translationWave x (c • p) = translationWave (c • x) p := by
  simp only [translationWave,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
    real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring

theorem rescaled_scalar (e : GapScale) (p : FourMomentum) :
    rescaledMomentum e p = (e:ℝ)⁻¹ • p := Prod.ext (div_eq_inv_mul _ _) rfl

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group L] [TopologicalSpace L] {S : JointSpectrum H} (A : LorentzAction S L)

theorem LorentzAction.scale (g : L) (c : ℝ) (p : FourMomentum) :
    A.momentum g (c • p) = c • A.momentum g p := by
  apply translationWave_separates
  intro x
  obtain ⟨y,hy⟩ := (A.position g).surjective (jointVector x)
  have h : splitPosition (A.position g y) = x := by rw [hy,split_jointVector]
  rw [← h,A.dual,translationWave_scale,translationWave_scale]
  have d := A.dual g (c • y) p
  rw [map_smul] at d
  exact d.symm

def LorentzAction.rescale (e : GapScale) : LorentzAction (S.rescale e) L where
  momentum := A.momentum
  position := A.position
  motion g := {
    W := (A.motion g).W
    continuous := (A.motion g).continuous
    implement := by
      intro f hf x
      change S.read (fun p => f (rescaledMomentum e p)) ((A.motion g).W x) =
        (A.motion g).W (S.read (fun p => f (A.momentum g (rescaledMomentum e p))) x)
      rw [(A.motion g).implement _ (hf.rescale e)]
      simp only [Function.comp_def,rescaled_scalar,A.scale]
  }
  continuous := A.continuous
  one := A.one
  product := A.product
  dual := A.dual
  cone := A.cone
  mass := A.mass
  unitMomentum := A.unitMomentum
  productMomentum := A.productMomentum
  rotation := A.rotation
  boost := A.boost
  bounded := A.bounded

theorem JointSpectrum.rescale_move (S : JointSpectrum H) (e : GapScale) (x : Momentum) :
    (S.rescale e).move x = S.move ((e:ℝ)⁻¹ • x) := by
  apply congrArg S.read
  funext p
  rw [rescaled_scalar,translationWave_scale]
  rfl

#print axioms XuGap.timePhase_injective
#print axioms XuGap.translationWave_separates
#print axioms XuGap.translationWave_scale
#print axioms XuGap.rescaled_scalar
#print axioms XuGap.LorentzAction.scale
#print axioms XuGap.JointSpectrum.rescale_move

end XuGap
