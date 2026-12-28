import LocalBounds.Outgoing
import LocalBounds.Kinematics

/-!
# The actual supercharges and momenta in displacement costs

The two maps below retain all scalar coefficients, including phases.
The charge uses the dotted action on even inputs. The generator on
the high-spin term may run in any of the four directions.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s}
    {T : Op H} {e A : ℝ}

def Compose.dotted (q : Continuum.Charges g φ) (he : 0 ≤ e)
    (c : Fin 2 → ℂ) (X : Op H) : Op H :=
  ∑ i, c i • (q.physical.cutBar q.cut he i * X - X * q.physical.cutBar q.cut he i)

def Compose.partialSum (g : Continuum.Generators m) (he : 0 ≤ e)
    (c : Fin 4 → ℂ) (X : Op H) : Op H :=
  ∑ i, c i • (s.right he (g.π i) * X - X * s.right he (g.π i))

theorem Compose.dotted_cost (q : Continuum.Charges g φ) (he : 0 ≤ e)
    (comm : ∀ i, Commute T (q.physical.cutQ q.cut he i) ∧
      Commute T (q.physical.cutBar q.cut he i))
    {c : Fin 2 → ℂ} (hc : 4 * (∑ i, ‖c i‖) ≤ A) (X : Op H) :
    ‖dotted q he c X‖ ≤ A * √e * ‖X‖ ∧
    ‖pair T s.Ω (dotted q he c X)‖ ≤ A * √e * ‖pair T s.Ω X‖ := by
  have adj (i : Fin 2) : star (q.physical.cutBar q.cut he i) = q.physical.cutQ q.cut he i := by
    have h : star (q.physical.cutQ q.cut he i) = q.physical.cutBar q.cut he i :=
      q.physical.cut_adjoint q.cut he i
    rw [← h,star_star]
  refine bracket_costs (q.physical.cutBar q.cut he) c X (by norm_num : (0:ℝ) ≤ 2)
    (Real.sqrt_nonneg e) (by rw [show (2:ℝ)*2 = 4 by norm_num]; exact hc)
    (fun i => (q.physical.op_norm q.cut he i).2) ?_ ?_
  · intro i
    rw [adj]
    have fix : q.cut.core he s.Ω = s.Ω := Subtype.ext (s.fix he)
    change ((q.Q i).dagger.act (q.cut.core he s.Ω) : H) = 0 ∧
      ((q.Q i).act (q.cut.core he s.Ω) : H) = 0
    rw [fix,(q.vacuum i).1,(q.vacuum i).2]
    exact ⟨rfl,rfl⟩
  · intro i
    rw [adj]
    exact (comm i).symm

theorem Compose.right_star (g : Continuum.Generators m) (he : 0 ≤ e) (i : Fin 4) :
    star (s.right he (g.π i)) = s.right he (g.π i) := by
  let R := s.right he (g.π i)
  have band (x : H) : s.P e (R x) = R x :=
    (generator_band g he i (s.cut.core he x) (s.cut.core_fixed he x)).1
  change ContinuousLinearMap.adjoint R = R
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    _ = ⟪R x,s.P e y⟫_ℂ := by rw [← s.cut.hermitian e he,band]
    _ = ⟪s.P e x,R y⟫_ℂ := by
      have h := (g.π i).pair (s.cut.core he x) (s.cut.core he y)
      rw [g.hermitian] at h
      exact h
    _ = _ := by rw [s.cut.hermitian e he,band]

theorem Compose.right_vacuum (g : Continuum.Generators m) (he : 0 ≤ e) (i : Fin 4) :
    s.right he (g.π i) s.Ω = 0 := by
  have h := (generator_band g (le_refl 0) i s.Ω (s.fix (le_refl 0))).2
  rw [zero_mul,norm_le_zero_iff] at h
  change ((g.π i).act (s.cut.core he s.Ω) : H) = 0
  rw [show s.cut.core he s.Ω = s.Ω from Subtype.ext (s.fix he),h]
  rfl

theorem Compose.partial_cost (g : Continuum.Generators m) (he : 0 < e)
    (comm : ∀ i, Commute T (s.right he.le (g.π i)))
    {c : Fin 4 → ℂ} (hc : 2 * (∑ i, ‖c i‖) ≤ A) (X : Op H) :
    ‖partialSum g he.le c X‖ ≤ A * e * ‖X‖ ∧
    ‖pair T s.Ω (partialSum g he.le c X)‖ ≤ A * e * ‖pair T s.Ω X‖ := by
  refine bracket_costs (fun i => s.right he.le (g.π i)) c X zero_le_one he.le
    (by rw [mul_one]; exact hc) (by rw [one_mul]; exact g.cone _ he) ?_ ?_
  · intro i
    rw [right_star,right_vacuum]
    exact ⟨rfl,rfl⟩
  · intro i
    rw [right_star]
    exact ⟨comm i,comm i⟩

#print axioms XuGap.Compose.dotted_cost
#print axioms XuGap.Compose.right_star
#print axioms XuGap.Compose.right_vacuum
#print axioms XuGap.Compose.partial_cost
end XuGap
