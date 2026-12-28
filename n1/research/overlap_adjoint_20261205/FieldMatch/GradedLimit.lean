import GradedAxis
import EdgeFields

/-! # Uniform exchange for two odd insertions and the sharp-band spatial limit -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)
    {m : Motion s} {η : ℂ}
open Continuum (basis)

variable {K L : ℝ} {k l : ℕ} {α : Type} {p : Filter α}
    {X₁ X₂ Y₁ Y₂ : α → Ops J.resolution.smooth}
    {m₀ : Motion s} {X₀ Y₀ : ℕ → Ops J.resolution.smooth}

theorem graded_real (hη : ‖η‖ = 1) (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeInputs s p X₁ X₂ K k)
    (hy : edgeInputs s p Y₁ Y₂ L l) (hr : 0 < r)
    (h : ∀ᶠ i in p, gradedExchange m₀ η (2*r) (X₁ i) (Y₁ i) ∧
      gradedExchange m₀ η (2*r) (X₂ i) (Y₂ i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ∀ a : ℝ, |a| ≤ r → ‖gradedOrder hc hd η (X₁ i) (Y₁ i) a -
      gradedOrder hc hd η (X₂ i) (Y₂ i) a‖ ≤ ε := by
  let n := k+l+2
  have hp : 0 < (r^2)^n := by positivity
  filter_upwards [h,edge_circle hc hd hx hy hr (mul_pos hp hε)] with i hcomm hb
  intro a ha
  exact le_of_mul_le_mul_left (edge_bound n hr
    (fun _ hz => graded_local hc hd ht hG hcomm.1 (by linarith))
    (fun _ hz => graded_local hc hd ht hG hcomm.2 (by linarith))
    (fun z hz => by rw [graded_norm hc hd hη]; exact hb z hz) ha) hp

theorem graded_zero (η : ℂ) (X Y : Ops J.resolution.smooth) :
    gradedOrder hc hd η X Y 0 = cutAt s d (X * Y) := by
  rw [graded_nonneg hc hd _ _ _ (by simp),edgeOrder_zero]

theorem graded_zero_limit (hη : ‖η‖ = 1) (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeSingle s atTop X₀ X₀ K k) (hy : edgeSingle s atTop Y₀ Y₀ L l)
    (hr : 0 < r) (h : ∀ᶠ j in atTop, gradedExchange m₀ η (2*r) (X₀ j) (Y₀ j)) :
    Tendsto (fun j => gradedOrder hc hd η (X₀ j) (Y₀ j) 0) atTop
      (𝓝 (limUnder atTop (fun j => cutAt s d (X₀ j * Y₀ j)))) := by
  have hcau : CauchySeq (fun j => gradedOrder hc hd η (X₀ j) (Y₀ j) 0) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨U,hU,V,hV,hw⟩ := eventually_prod_iff.mp
      (graded_real hc hd hη ht hG (edgeSingle_prod hx) (edgeSingle_prod hy) hr (h.prod_mk h) (half_pos hε))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hU.and hV)
    refine ⟨N,fun i hi j hj => ?_⟩
    have a := hw (hN i hi).1 (hN j hj).2 0 (by simpa using hr.le)
    rw [dist_eq_norm]
    simpa only [Complex.ofReal_zero] using a.trans_lt (half_lt_self hε)
  simp_rw [graded_zero hc hd] at hcau ⊢
  exact cauchy_lim hcau

theorem graded_field_limit (hη : ‖η‖ = 1) (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeSingle s p X₁ X₀ K k) (hy : edgeSingle s p Y₁ Y₀ L l)
    (hr : 0 < r) (h : ∀ᶠ j in atTop, gradedExchange m₀ η (2*r) (X₀ j) (Y₀ j))
    (h' : ∀ᶠ i in p, gradedExchange m₀ η (2*r) (X₁ i) (Y₁ i))
    {a : α → ℝ} (ha : Tendsto a p (𝓝 0)) :
    Tendsto (fun i => gradedOrder hc hd η (X₁ i) (Y₁ i) (a i)) p
      (𝓝 (limUnder atTop (fun j => cutAt s d (X₀ j * Y₀ j)))) := by
  apply edge_joint_zero (F := fun i => gradedOrder hc hd η (X₁ i) (Y₁ i))
    (G := fun j => gradedOrder hc hd η (X₀ j) (Y₀ j)) hr
    (graded_zero_limit hc hd hη ht hG (edgeSingle_same hx) (edgeSingle_same hy) hr h) _ _ ha
  · filter_upwards [h] with j hj
    exact (graded_local hc hd ht hG hj (by simp; positivity)).continuousAt
  exact fun _ he => graded_real hc hd hη ht hG (edgeSingle_prod hx) (edgeSingle_prod hy) hr (h'.prod_mk h) he

#print axioms XuGap.EnergyUnits.graded_real
#print axioms XuGap.EnergyUnits.graded_zero
#print axioms XuGap.EnergyUnits.graded_zero_limit
#print axioms XuGap.EnergyUnits.graded_field_limit

end EnergyUnits
end XuGap
