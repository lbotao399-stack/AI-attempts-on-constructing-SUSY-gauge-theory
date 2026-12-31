import ChargeLimit.AnomalyFlow
import ChargeLimit.AnomalyRelative

/-! The connected Gram form of the upper chiral bilinear.
Translation invariance differentiates on the full Schwartz space. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered

def corr (W : IsWightman R) : Form :=
  LinearMap.mk₂ ℝ (fun f g => ⟪fluctuation W f,fluctuation W g⟫_ℂ)
    (by intros; rw [map_add,inner_add_left])
    (by intros; rw [← Complex.coe_smul,map_smul,inner_smul_left,Complex.conj_ofReal,
          ← Complex.coe_smul]; rfl)
    (by intros; rw [map_add,inner_add_right])
    (by intros; rw [← Complex.coe_smul,map_smul,inner_smul_right,← Complex.coe_smul]; rfl)

lemma corr_apply (W : IsWightman R) (f g : Test) :
    corr W f g = ⟪fluctuation W f,fluctuation W g⟫_ℂ := rfl

lemma translation_invariant (W : IsWightman R) : Translations (corr W) := by
  intro i
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  have he (s : ℝ) : ⟪fluctuation W (forward f i s),fluctuation W (forward g i s)⟫_ℂ =
      corr W f g := by
    rw [forward,forward,fluctuation_translate,fluctuation_translate,
      LinearIsometryEquiv.inner_map_map,corr_apply]
  have hd := (forward_derivative (fluctuation W) f i).inner ℂ
    (forward_derivative (fluctuation W) g i)
  simp only [he,forward_zero,inner_neg_left,inner_neg_right,← neg_add] at hd
  rw [D,total_apply,add_comm]
  exact neg_eq_zero.mp (hd.unique (hasDerivAt_const _ _))

lemma along {U : ℝ → Test → Test} {v : EndTest} (h : Flow U v)
    (W : IsWightman R) (t : ℝ) (f g : Test) :
    HasDerivAt (fun s => corr W (U s f) (U s g))
      (corr W (U t (v f)) (U t g) + corr W (U t f) (U t (v g))) t := by
  rw [add_comm]
  exact (h.derivative (fluctuation W) f t).inner ℂ (h.derivative (fluctuation W) g t)

end ChargeLimit.Anomaly
