import LocalBounds.BoxInsert
import LocalBounds.SpinOdd

/-!
# Simultaneous boost of the two exterior vectors of a point read

The orbit matrix is evaluated on the actual translated core vectors.
The boost need only carry the small band into the unit band. In
particular it need not preserve the whole smooth domain.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {e : ℝ} {P : Point s} {d : Fin 3 → ℝ}
    {R : Spatial →L[ℝ] Spacetime}
local notation "OpH" => H →L[ℂ] H

def Compose.bothSides (V : OpH) : (OpH) →L[ℂ] (OpH) where
  toFun U := V.adjoint * U * V
  map_add' U W := by simp only [mul_add,add_mul]
  map_smul' c U := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  cont := by fun_prop

theorem Compose.both_sides_bound {V : OpH} (h : ‖V‖ ≤ 1) (U : OpH) :
    ‖bothSides V U‖ ≤ ‖U‖ := by
  exact block_norm V.adjoint U V (by rw [← ContinuousLinearMap.star_eq_adjoint,norm_star]; exact h) h

theorem Compose.orbit_point_matrix (m : Motion s) (P : Point s)
    (he : 0 < e) (x : Spacetime) (u v : H) :
    ⟪u,(m.tr e).orbit (P.block e) x v⟫_ℂ =
      P.form (m.move x (s.cut.core he.le u)) (m.move x (s.cut.core he.le v)) := by
  have h₁ : s.cut.core he.le (((m.tr e).L x).adjoint u) =
      m.move x (s.cut.core he.le u) := Subtype.ext (m.left e he x u)
  have h₂ : s.cut.core he.le ((m.tr e).R x v) =
      m.move x (s.cut.core he.le v) := Subtype.ext (m.right e he x v)
  rw [Translations.orbit,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,P.matrix he,h₁,h₂]

def Compose.lowBoost (s : Sector D) (V : H ≃ₗᵢ[ℂ] H) (e : ℝ) : OpH :=
  V.toContinuousLinearEquiv.toContinuousLinearMap * s.P e

theorem Compose.low_boost_bound (s : Sector D) (V : H ≃ₗᵢ[ℂ] H) (he : 0 < e) :
    ‖lowBoost s V e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖V (s.P e v)‖ ≤ _
  rw [V.norm_map,one_mul]
  exact s.cut.core_contract he.le v

def Compose.boostPlane (n : Spatial) (e : ℝ) (R : Spatial →L[ℝ] Spacetime) :
    Spatial →L[ℝ] Spacetime :=
  (spinTest (spinBoost n e)).toContinuousLinearMap.comp R

include g unit mul strong motion in
theorem Compose.boost_orbit_weight (B : Model H η) (action : ∀ x, m.U x = B.U (-x))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j P) (he : e ∈ Ioc (0:ℝ) 1)
    (x : Spacetime) :
    (m.tr e).orbit (P.block e) (spinTest (spinBoost n e) x) =
    packetWeight j e • bothSides (lowBoost s (T (spinBoost n e)) e)
      ((m.tr 1).orbit (P.block 1) x) := by
  let V := lowBoost s (T (spinBoost n e)) e
  have hv (u : H) : T (spinBoost n e)
      (m.move (spinTest (spinBoost n e) x) (s.cut.core he.1.le u)) =
        (m.move x (s.cut.core zero_le_one (V u)) : H) := by
    have hx : s.P 1 (V u) = V u :=
      boost_low_physical g (spinBoosts action T unit mul strong motion) action hn he le_rfl u
    change T (spinBoost n e) (m.U (spinTest (spinBoost n e) x) (s.P e u)) =
      m.U x (s.P 1 (V u))
    rw [hx,← motion]
    rfl
  ext v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,_⟫_ℂ = ⟪u,(packetWeight j e • (V.adjoint * _ * V)) v⟫_ℂ
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    orbit_point_matrix _ _ he.1,orbit_point_matrix _ _ zero_lt_one]
  exact wt e he _ _ _ _ (hv u) (hv v)

include g unit mul strong motion in
theorem Compose.boost_box_weight (B : Model H η) (action : ∀ x, m.U x = B.U (-x))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j P) (he : e ∈ Ioc (0:ℝ) 1)
    (R : Spatial →L[ℝ] Spacetime) (hd : ∀ i, 0 < d i) (p : Spatial) :
    boxRead m e (boostPlane n e R) (P.block e) spatialKernel d p =
      packetWeight j e • bothSides (lowBoost s (T (spinBoost n e)) e)
        (boxRead m 1 R (P.block 1) spatialKernel d p) := by
  let V := lowBoost s (T (spinBoost n e)) e
  have hi := spatial_smear_integrable (boxKernel_integrable spatialKernel hd p).1
    (spatial_word_cont m 1 R (P.block 1)) (fun y => (m.tr 1).bound (P.block 1) (R y))
  unfold boxRead
  rw [← (bothSides V).integral_comp_comm hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul,smul_comm (packetWeight j e)]
  exact congrArg (fun z => boxKernel spatialKernel d p y • z)
    (boost_orbit_weight g T unit mul strong motion B action hn wt he (R y))

include unit mul strong motion in
theorem Compose.odd_boost_box (loc : F.Local g pos t) (ha : F.parity a = true)
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (F.point a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ R, spatialAxes R →
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) → ∀ p,
      ‖boxRead m e (boostPlane n e R) ((F.point a).block e) spatialKernel d p‖ ≤
        ‖packetWeight j e‖ * (C * Real.sqrt (d 0 * d 1 * d 2)) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  obtain ⟨C,hC,b⟩ := odd_box g pos B action loc ha spatialKernel
  refine ⟨C,hC,fun e he R hR d hd p => ?_⟩
  rw [boost_box_weight g T unit mul strong motion S action hn wt he R hd p,norm_smul]
  exact mul_le_mul_of_nonneg_left ((both_sides_bound (low_boost_bound s _ he.1) _).trans
    (b R hR d hd p)) (norm_nonneg _)

#print axioms XuGap.Compose.both_sides_bound
#print axioms XuGap.Compose.orbit_point_matrix
#print axioms XuGap.Compose.low_boost_bound
#print axioms XuGap.Compose.boost_orbit_weight
#print axioms XuGap.Compose.boost_box_weight
#print axioms XuGap.Compose.odd_boost_box
end XuGap
