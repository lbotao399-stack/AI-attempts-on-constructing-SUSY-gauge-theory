import HeatCore

/-!
# Reduction of the closed graph by the original bounded commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open ContinuousLinearMap
variable {L : H →L[ℂ] H} {r R : ℝ}

theorem heat_comm_adj {φ : Fields m hookTests Λ}
    (comm : ∀ T ∈ φ.bounded O, Commute L T) :
    ∀ T ∈ φ.bounded O, Commute (adjoint L) T := by
  intro T ht
  have e := congrArg adjoint (comm (adjoint T) (Fields.bounded_adjoint ht)).eq
  change adjoint (L.comp (adjoint T)) = adjoint ((adjoint T).comp L) at e
  rw [adjoint_comp,adjoint_comp,adjoint_adjoint] at e
  exact e.symm

theorem heat_core_comm (loc : P.Local g q.positive hookTests)
    (h : heatAt P q O p A)
    (comm : ∀ T ∈ (P.build g q.positive hookTests loc).bounded O, Commute L T)
    (h₁ : ∀ v : D, L v ∈ D) (h₂ : ∀ v : D, adjoint L v ∈ D) :
    A.Preserves L L := by
  let Y := heatCore h₁ h₂
  have hy : heatTest P q O false Y := heat_restricted loc (fun _ => rfl) comm
  have hk : heatTest P q O false Y.dagger := by
    have e : Y.dagger.act = heatRestrict h₂ :=
      Y.pair.unique (fun x y => (adjoint_inner_right L (x:H) (y:H)).symm)
    exact heat_restricted loc (fun v => by rw [e]; rfl) (heat_comm_adj comm)
  have eq := h false Y hy hk
  rw [show gradePhase p false = 1 by simp [gradePhase],one_smul] at eq
  apply Ops.preserves_of_core
  intro u
  refine ⟨Y.act u,rfl,?_⟩
  exact congrArg (fun X : Ops D => (X.act u:H)) eq

theorem heat_graph_unit (loc : P.Local g q.positive hookTests)
    (h : heatAt P q (diamond 0 r) p A) (hr : r < R)
    (comm : ∀ T ∈ (P.build g q.positive hookTests loc).bounded (diamond 0 R), Commute L T)
    (hL : ‖L‖ ≤ 1) : A.Preserves L L := by
  let φ := P.build g q.positive hookTests loc
  have ready : ∀ᶠ n in atTop, width n < R-r :=
    (show Tendsto width atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds (sub_pos.mpr hr))
  have hc : IsClosed (A.closedGraph : Set (H × H)) := isClosed_closure
  intro z hz
  refine hc.mem_of_tendsto ((average_limit (vacuum g) L z.1).prodMk_nhds
    (average_limit (vacuum g) L z.2)) ?_
  filter_upwards [ready] with n hn
  have adj : adjoint (averageAt (vacuum g) L n) = averageAt (vacuum g) (adjoint L) n := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [adjoint_inner_right]
    exact heat_average_adj (D3.dilate (vacuum g) (width_pos n)) L u v
  apply heat_core_comm loc h (average_commutes φ g comm hn)
    (average_domain φ q hL n) _ z hz
  rw [adj]
  exact average_domain φ q (by simpa using hL : ‖adjoint L‖ ≤ 1) n

theorem heat_graph (loc : P.Local g q.positive hookTests)
    (h : heatAt P q (diamond 0 r) p A) (hr : r < R)
    (comm : ∀ T ∈ (P.build g q.positive hookTests loc).bounded (diamond 0 R), Commute L T) :
    A.Preserves L L := by
  let k : ℝ := 1 + ‖L‖
  have hk : 0 < k := by unfold k; positivity
  let c : ℂ := (k⁻¹:ℝ)
  have hne : c ≠ 0 := by unfold c; exact_mod_cast (inv_ne_zero hk.ne')
  have hu : ‖c • L‖ ≤ 1 := by
    rw [norm_smul c L,show ‖c‖ = k⁻¹ by unfold c; rw [Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hk).le]]
    exact (inv_mul_le_iff₀ hk).mpr (by unfold k; linarith)
  have e := heat_graph_unit loc h hr (L := c • L)
    (fun T ht => by change c • L * T = T * (c • L)
                    rw [smul_mul_assoc,mul_smul_comm,(comm _ ht).eq]) hu
  intro z hz
  have hm := A.closedGraph.smul_mem c⁻¹ (e z hz)
  simpa only [Prod.smul_mk,ContinuousLinearMap.smul_apply,inv_smul_smul₀ hne] using hm

#print axioms XuGap.EnergyUnits.heat_comm_adj
#print axioms XuGap.EnergyUnits.heat_core_comm
#print axioms XuGap.EnergyUnits.heat_graph_unit
#print axioms XuGap.EnergyUnits.heat_graph

end EnergyUnits
end XuGap
