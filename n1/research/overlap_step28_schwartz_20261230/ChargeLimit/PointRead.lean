import ChargeLimit.BoundaryRead
import ChargeLimit.ApproximatePoint
import ChargeLimit.TubeRecover

/-! Recover the continued functions, on the whole open tube, directly
from the ordered number table. The convention outside the tube
is immaterial, including for all identities about integrals. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered

variable {k : ℕ} {T : QuantumTheory} {D E : Data}

def factor (l : Fin k → Paper.Field) := ∏ i, timeFactor (l i)

lemma factor_ne (l : Fin k → Paper.Field) : factor l ≠ 0 :=
  Input.phase_ne ⟨l,fun _ => 0,fun _ => by exact (show HasCompactSupport (fun _ : Space => (0:ℂ)) from by simp [HasCompactSupport])⟩

def Data.sample (D : Data) (l : Fin k → Paper.Field) (x : Points k) (n : ℕ) :=
  D.get l (pointTest x n) / factor l

def Data.point (D : Data) (l : Fin k → Paper.Field) (x : Points k) :=
  limUnder atTop (D.sample l x)

open Classical in
def Data.extension (D : Data) (l : Fin k → Paper.Field) (z : ComplexPoints k) :=
  if z ∈ tube k then throughTube (D.point l) z else 0

def project (l : Fin k → Paper.Field) (F : ComplexPoints k → ℂ) (f : Points k → ℂ) : ℂ :=
  ∫ x, f x * factor l * F (euclidean x)

def Provides (D : Data) (l : Fin k → Paper.Field) (F : ComplexPoints k → ℂ) : Prop :=
  DifferentiableOn ℂ F (tube k) ∧
    ∀ f : 𝓢(Points k,ℂ), TimeOrdered f → D.get l f = project l F f

variable {l : Fin k → Paper.Field} {F : ComplexPoints k → ℂ}

theorem Provides.sample_tendsto (h : Provides D l F) {x : Points k} (hx : x ∈ chamber k) :
    Tendsto (D.sample l x) atTop (𝓝 (F (euclidean x))) := by
  have hc : ContinuousOn (fun y => F (euclidean y)) (chamber k) :=
    h.1.continuousOn.comp euclidean_cont.continuousOn (fun y hy => (chamber_iff y).mp hy)
  apply (point_limit hx hc).congr'
  filter_upwards [pointTest_ordered hx] with n hn
  change (∫ y, pointTest x n y * F (euclidean y)) = D.get l (pointTest x n) / factor l
  rw [eq_div_iff (factor_ne l),h.2 _ hn,project,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)

theorem Provides.eq (h : Provides D l F) : Set.EqOn (D.extension l) F (tube k) := by
  intro z hz
  rw [Data.extension,if_pos hz]
  exact throughTube_eq h.1 (fun _ hx => (h.sample_tendsto hx).limUnder_eq) hz

theorem Provides.unique {G : ComplexPoints k → ℂ} (h : Provides D l F) (g : Provides D l G) :
    Set.EqOn F G (tube k) := h.eq.symm.trans g.eq

theorem sector_provides (W : IsWightman T) (l : Fin k → Paper.Field) :
    Provides (sector T) l (T.continued l) := ⟨W.analytic l,fun _ _ => rfl⟩

theorem Agrees.point (h : Agrees D E k) (l : Fin k → Paper.Field)
    {x : Points k} (hx : x ∈ chamber k) : D.point l x = E.point l x := by
  unfold Data.point limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [pointTest_ordered hx] with n hn
  simp only [Data.sample,h _ _ hn]

theorem Agrees.extension (h : Agrees D E k) (l : Fin k → Paper.Field) :
    D.extension l = E.extension l := by
  funext z
  unfold Data.extension
  split
  · rename_i hz
    unfold throughTube
    congr 1
    funext n
    unfold withTimes
    congr 1
    funext m
    exact h.point l (separated_dates (spaceNode_tube hz n) (line_real _ _) m)
  · rfl

end ChargeLimit.Ordered
