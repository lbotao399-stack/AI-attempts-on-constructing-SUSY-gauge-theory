import XuGap.MeasureOrbit
import XuGap.ShiftReading
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (G : Superalgebra S.resolution.smooth)
variable (y : Momentum)
variable {Q A : Module.End ℂ S.resolution.smooth}
def actualShiftBounded
    (hEnergy : ∀ y v, G.shiftEnergy (S.translate y v) = S.translate y (G.shiftEnergy v))
    (h : BoundedTime G.shiftEnergy A) :
    BoundedTime G.shiftEnergy (S.shiftCore y A) where
  tower k := S.shiftCore y (h.tower k)
  base := by rw [h.base]
  next k v := by
    change G.shiftEnergy (S.translate y (h.tower k (S.translate (-y) v))) =
      S.translate y (h.tower k (S.translate (-y) (G.shiftEnergy v))) +
      S.translate y (h.tower (k+1) (S.translate (-y) v))
    rw [hEnergy,h.next,hEnergy]
    exact map_add (S.moveCore y) _ _
  estimate k := by
    obtain ⟨C,hc,he⟩ := h.estimate k
    refine ⟨C,hc,fun v => ?_⟩
    change ‖S.translate y (h.tower k (S.translate (-y) v))‖ ≤ _
    rw [S.translate_norm]
    simpa only [S.translate_norm] using he (S.translate (-y) v)

omit [CompleteSpace H] in
theorem actualOrderCont (hEnergy : ∀ y v, G.shiftEnergy (S.translate y v) = S.translate y (G.shiftEnergy v)) (h : OrderOne G.shiftEnergy Q)
    (v : S.resolution.smooth) :
    Continuous (fun y => (Q (S.translate y v) : H)) := by
  obtain ⟨C,_,hc⟩ := h
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp
    ((S.move_strong (G.shiftEnergy v)).tendsto x)).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) ht
  have he := hc (S.translate y v - S.translate x v)
  rw [map_sub,map_sub,hEnergy,hEnergy] at he
  exact he


variable (g : Grading S.resolution.smooth)
variable (hMomentum : ∀ x v, G.P 0 (S.translate x v)=S.translate x (G.P 0 v))
variable (hEnergy : ∀ x v, G.shiftEnergy (S.translate x v)=S.translate x (G.shiftEnergy v))
variable (hGrade : ∀ x v, g.core (S.translate x v)=S.translate x (g.core v))
variable {r K : ℝ} (A₀ : LocalReading G g r K)
def actualReadAt (x : Momentum) :
    LocalReading G g r K where
  op := S.transport x A₀.op
  act := S.shiftCore x A₀.act
  agrees v := congrArg (S.move x) (A₀.agrees (S.translate (-x) v))
  symmetric u v := by
    have ht (y : Momentum) (a b : S.resolution.smooth) :
        ⟪S.translate y a,b⟫_ℂ = ⟪a,S.translate (-y) b⟫_ℂ := S.move_inner _ _ _
    change ⟪S.translate x (A₀.act (S.translate (-x) u)),v⟫_ℂ =
      ⟪u,S.translate x (A₀.act (S.translate (-x) v))⟫_ℂ
    rw [ht,A₀.symmetric,ht,neg_neg]
  even := by
    apply LinearMap.ext
    intro v
    change S.translate x (A₀.act (S.translate (-x) (g.core v))) =
      g.core (S.translate x (A₀.act (S.translate (-x) v)))
    rw [hGrade,← hGrade]
    exact congrArg (S.translate x) (LinearMap.congr_fun A₀.even.eq _)
  contract v := by
    change ‖S.translate x (A₀.act (S.translate (-x) v))‖ ≤ ‖v‖
    rw [S.translate_norm]
    simpa only [S.translate_norm] using A₀.contract (S.translate (-x) v)
  derivative v := by
    rw [JointSpectrum.shift_diff _ hMomentum,S.translate_norm]
    simpa only [S.translate_norm] using A₀.derivative (S.translate (-x) v)
  smooth := actualShiftBounded S G x hEnergy A₀.smooth

theorem actualVariationCont (hSpin : ∀ x z v, G.spin z (S.translate x v)=S.translate x (G.spin z v)) (z : ℂ) (v : S.resolution.smooth) :
    Continuous (fun x => (oddDiff (G.spin z) (actualReadAt S G g hMomentum hEnergy hGrade A₀ x).act v : H)) := by
  have h := A₀.smooth.diff_order G.up (G.spin_order z) 0
  rw [A₀.smooth.base] at h
  change Continuous (fun x => (oddDiff (G.spin z) (S.shiftCore x A₀.act) v : H))
  simp_rw [JointSpectrum.shift_diff _ (fun x => hSpin x z)]
  exact S.move_cont continuous_id ((actualOrderCont S G hEnergy h v).comp continuous_neg)


#print axioms XuGap.actualShiftBounded
#print axioms XuGap.actualOrderCont
#print axioms XuGap.actualReadAt
#print axioms XuGap.actualVariationCont
end XuGap
