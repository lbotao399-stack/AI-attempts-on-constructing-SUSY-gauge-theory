import LocalBounds.Intrinsic
import LocalBounds.SpinPhysical

/-!
# The intrinsic spectral projections on the charged sector

All closed-operator identities concern the supplied bounded energy
compressions. Commutation with the physical projections is derived
from the representation and is available for every Borel set.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {g : Generators m} {e : Continuum.Grading s} {K : Set Four} {d : ℝ}

theorem Compose.physical_proj_contract (action : ∀ x, m.U x = S.U (-x))
    (hK : MeasurableSet K) : ‖physicalProj m K‖ ≤ 1 := by
  rw [physical_projection action hK]
  exact S.contract hK

theorem Compose.physical_proj_star (action : ∀ x, m.U x = S.U (-x))
    (hK : MeasurableSet K) : star (physicalProj m K) = physicalProj m K := by
  rw [physical_projection action hK,ContinuousLinearMap.star_eq_adjoint]
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,S.hermitian hK]

theorem Compose.physical_proj_translations (action : ∀ x, m.U x = S.U (-x))
    (hK : MeasurableSet K) (x : Spacetime) : Commute (physicalProj m K) (m.U x) := by
  rw [physical_projection action hK,action]
  exact ContinuousLinearMap.ext (S.comm hK _)

theorem Compose.physical_proj_cut (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hd : 0 ≤ d) :
    s.P d = physicalProj m (low d) := by
  rw [physical_cut g B action hd,physical_projection action
    (show MeasurableSet (low d) from measurableSet_le measurable_fst measurable_const)]
  rfl

theorem Compose.physical_proj_charge (q : Continuum.Charges g e) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hK : MeasurableSet K)
    (hd : 0 ≤ d) (i : Fin 2) :
    Commute (physicalProj m K) (q.physical.cutQ q.cut hd i) ∧
    Commute (physicalProj m K) (q.physical.cutBar q.cut hd i) := by
  have gen : S.Generates q.physical.P := generated_by g action
  have r := B.domainCut gen (fun _ he => chart_core g B action he)
  have core (v : H) : q.cut.core hd v = r.core hd v :=
    Subtype.ext (DFunLike.congr_fun (physical_cut g B action hd) v)
  have hQ : q.physical.cutQ q.cut hd i = q.physical.cutQ r hd i :=
    ContinuousLinearMap.ext fun v => congrArg (fun y => (q.physical.Q i y:H)) (core v)
  have hBar : q.physical.cutBar q.cut hd i = q.physical.cutBar r hd i :=
    ContinuousLinearMap.ext fun v => congrArg (fun y => (q.physical.bar i y:H)) (core v)
  rw [physical_projection action hK,hQ,hBar]
  exact B.charges q.physical (B.coordinates gen) r hd i hK

theorem Compose.physical_proj_momentum (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hK : MeasurableSet K)
    (hd : 0 ≤ d) (i : Fin 4) :
    Commute (physicalProj m K) (s.right hd (g.π i)) := by
  have gen := B.coordinates (generated_by g action)
  have cut := physical_cut g B action hd
  have value (x : H) : ∀ᵐ a ∂η, S.W (s.right hd (g.π i) x) a =
      (nullFreq (S.k a) (Hook.e i) : ℂ) * S.W (S.P d x) a := by
    have e := gen i (s.cut.core hd x)
    change ∀ᵐ a ∂η, S.W (s.right hd (g.π i) x) a =
      (nullFreq (S.k a) (Hook.e i) : ℂ) * S.W (s.P d x) a at e
    rwa [cut] at e
  rw [physical_projection action hK]
  ext v
  apply S.W.injective
  apply Lp.ext
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have hp : S.P d (S.proj K v) = S.proj K (S.P d v) := by
    have hl : MeasurableSet (low d) := measurableSet_le measurable_fst measurable_const
    rw [Model.P,S.inter hl hK,S.inter hK hl,inter_comm]
  filter_upwards [S.proj_apply hK (s.right hd (g.π i) v),value v,value (S.proj K v),
    S.proj_apply hK (S.P d v)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,hp,h₄]
  split <;> simp

#print axioms XuGap.Compose.physical_proj_contract
#print axioms XuGap.Compose.physical_proj_star
#print axioms XuGap.Compose.physical_proj_translations
#print axioms XuGap.Compose.physical_proj_cut
#print axioms XuGap.Compose.physical_proj_charge
#print axioms XuGap.Compose.physical_proj_momentum
end XuGap
