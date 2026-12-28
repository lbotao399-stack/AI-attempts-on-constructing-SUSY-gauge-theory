import LocalBounds.ActionCosts
import LocalBounds.Regularized

/-!
# The outgoing derivative follows from the actual translation orbit

The transfer multiplier is the lightlike Pauli pairing times I.
At positive energy it agrees with a bounded sum of commutators with
the four given momentum compressions.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup E] [Module ℂ E] {D : Submodule ℂ H} {s : Continuum.Sector D}
    {m : Continuum.Motion s} {e : ℝ}

def Compose.onBrackets {ι : Type*} [Fintype ι] (R : ι → Op H) (c : ι → ℂ) :
    Op H →L[ℂ] Op H where
  toFun X := ∑ i, c i • (R i * X - X * R i)
  map_add' X Y := by
    simp only [mul_add,add_mul,add_sub_add_comm,smul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [mul_smul_comm,smul_mul_assoc,← smul_sub,Finset.smul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  cont := by fun_prop

def Compose.rayWeights (z : Z) (i : Fin 4) : ℂ := (direction z i : ℂ) * Complex.I

theorem Compose.orbit_bracket (g : Continuum.Generators m) (he : 0 < e)
    (X : Op H) (i : Fin 4) (x : Spacetime) :
    HasLineDerivAt ℝ ((m.tr e).orbit X)
      (Complex.I • (s.right he.le (g.π i) * (m.tr e).orbit X x -
        (m.tr e).orbit X x * s.right he.le (g.π i))) x (Hook.e i) := by
  have h := g.direction i (fun _ => (m.tr e).orbit X x) he 0
  rw [(m.tr e).origin,g.partial_apply,Continuum.Generators.omega,dif_pos he] at h
  have eq : (fun t : ℝ => (m.tr e).orbit X (x + t • Hook.e i)) =
      (fun t : ℝ => (m.tr e).orbit ((m.tr e).orbit X x) (0 + t • Continuum.basis i)) := by
    funext t
    rw [zero_add,add_comm x]
    simp only [Translations.orbit,(m.tr e).mulL,(m.tr e).mulR,mul_assoc]
    rfl
  unfold HasLineDerivAt
  rw [eq]
  exact h

theorem Compose.ray_orbit (g : Continuum.Generators m) (he : 0 < e)
    (X : Op H) (z : Z) (x : Spacetime) :
    HasLineDerivAt ℝ ((m.tr e).orbit X)
      (partialSum g he.le (rayWeights z) ((m.tr e).orbit X x)) x (direction z) := by
  let d := fderiv ℝ ((m.tr e).orbit X) x
  have h : HasFDerivAt ((m.tr e).orbit X) d x := ((m.tr e).differentiable X x).hasFDerivAt
  have eq : d (direction z) = partialSum g he.le (rayWeights z) ((m.tr e).orbit X x) := by
    conv_lhs => rw [← spacetime_sum (direction z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (h.hasLineDerivAt _).unique (orbit_bracket g he X i x),
      ← Complex.coe_smul,smul_smul]
    rfl
  rw [← eq]
  exact h.hasLineDerivAt _

theorem Compose.ray_pairing (z : Z) (k : Momentum) :
    symbol (bar z) z k = (⟪coordinates.symm (direction z),k⟫_ℝ : ℂ) := by
  change ray z k = _
  rw [real_pairing,PiLp.inner_apply]
  apply congrArg Complex.ofReal
  refine Finset.sum_congr rfl fun i _ => ?_
  change direction z i * k i = k i * direction z i
  exact mul_comm _ _

theorem Compose.read_derivative (g : Continuum.Generators m) (he : 0 < e)
    (read : ℝ → E →ₗ[ℂ] Op H) (z : Z) (f : CompactTransfer) (v : E) :
    partialSum g he.le (rayWeights z) ((blocks m.tr read).read e f v) =
      (blocks m.tr read).read e (diff f (bar z) z) v := by
  let U := blocks m.tr read
  let L := onBrackets (fun i => s.right he.le (g.π i)) (rayWeights z)
  have h (k : Momentum) : (diff f (bar z) z).f k =
      f.f k * (Complex.I * (⟪coordinates.symm (direction z),k⟫_ℝ : ℂ)) := by
    simp only [diff,ray_pairing]
  have ha := U.raw_cont e v
  obtain ⟨b,ba⟩ := U.raw_bound e v
  have hb : Continuous (L ∘ U.raw e v) := L.continuous.comp ha
  have bb (x) : ‖(L ∘ U.raw e v) x‖ ≤ ‖L‖ * b :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ba x) (norm_nonneg _))
  have hd (x : Momentum) : HasLineDerivAt ℝ (U.raw e v) ((L ∘ U.raw e v) x) x
      (coordinates.symm (direction z)) := by
    simp only [HasLineDerivAt,Orbit.raw,Function.comp_apply,map_add,map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    exact ray_orbit g he (read e v) z (coordinates x)
  change L (U.read e f v) = U.read e (diff f (bar z) z) v
  change L (offsetRead (U.raw e v) 0 f) = offsetRead (U.raw e v) 0 (diff f (bar z) z)
  refine Eq.trans ?_ (offset_derivative f _ _ h ha hb ba bb hd)
  unfold offsetRead
  rw [← L.integral_comp_comm (offsetRead_integrable f _ 0 ha ba)]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul]
  rfl

#print axioms XuGap.Compose.orbit_bracket
#print axioms XuGap.Compose.ray_orbit
#print axioms XuGap.Compose.ray_pairing
#print axioms XuGap.Compose.read_derivative
end XuGap
