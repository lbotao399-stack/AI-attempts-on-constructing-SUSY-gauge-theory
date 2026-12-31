import ChargeLimit.DoubleSlice
import ChargeLimit.KernelIntegral
import ChargeLimit.FullRead

/-! Joint continuity and separate holomorphy for the split
deformation of a compact joint smearing. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap ComplexConjugate
namespace ChargeLimit.Reflection
open Ordered
variable {k : ℕ} {ε R : ℝ} {D : Data} {l : Fin k → Paper.Field}
    {f : Points k → ℂ}

lemma split_continuous (ε R : ℝ) (p : ℕ) :
    ContinuousOn (fun a : (ℂ × ℂ) × Points k => splitPath ε R p a.1.1 a.1.2 a.2)
      ((disk ×ˢ disk) ×ˢ univ) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro μ
  have ht : ContinuousOn
      (fun a : (ℂ × ℂ) × Points k => selectTime (speed ε R) p i.val a.1.1 a.1.2)
      ((disk ×ˢ disk) ×ˢ univ) := by
    by_cases h : i.val < p
    · simp only [selectTime,if_pos h]
      exact ((chart_diff _).continuousOn.comp
        (continuous_fst.fst.continuousOn) fun _ hx => hx.1.1).neg
    simp only [selectTime,if_neg h]
    exact (chart_diff _).continuousOn.comp continuous_fst.snd.continuousOn fun _ hx => hx.1.2
  have hx (j : Fin 4) : Continuous fun a : (ℂ × ℂ) × Points k => (a.2 i j : ℂ) := by fun_prop
  by_cases hm : μ = 3
  · simp only [splitPath,if_pos hm]
    exact (ht.mul (hx _).continuousOn).sub continuousOn_const
  simp only [splitPath,if_neg hm]
  exact (hx _).continuousOn

def amplitude (D : Data) (l : Fin k → Paper.Field) (f : Points k → ℂ)
    (ε R : ℝ) (p : ℕ) (v w : ℂ) : ℂ :=
  ∫ x, f x * D.extension l (splitPath ε R p v w x)

theorem amplitude_kernel (h : Ordered.Regular D) (l : Fin k → Paper.Field)
    (hf : Continuous f) (hc : HasCompactSupport f) (he : 0 < ε) (hR : Box f R) (p : ℕ) :
    AnalyticKernel (amplitude D l f ε R p) := by
  let G := fun b : ℂ × ℂ => fun x => f x * D.extension l (splitPath ε R p b.1 b.2 x)
  have hd := (h.provides l).1
  apply analytic_integral (G:=G) (μ:=volume) hc
  · exact supported_product hf hd.continuousOn (tube_open k) (split_continuous ε R p)
      fun b _ x hx => split_inside he hR.nonneg p b.1 b.2 (hR.contains x hx)
  · exact fun _ _ hx => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  intro x hx
  exact (hd.comp (split_diff ε R p x)
    (fun b _ => split_inside he hR.nonneg p b.1 b.2 (hR.contains _ hx))).const_mul _

lemma amplitude_end (D : Data) (l : Fin k → Paper.Field) (g : Fin k → Test)
    (he : 0 < ε) (hR : 0 ≤ R) (p : ℕ) :
    amplitude D l (packet g) ε R p (conj (endpoint (speed ε R))) (endpoint (speed ε R)) =
      D.smeared l g ε := by
  simp only [amplitude,split_end he hR,Data.smeared,packet]

end ChargeLimit.Reflection
