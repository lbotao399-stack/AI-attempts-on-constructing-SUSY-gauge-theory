import EdgePositive

/-! # Norm continuity at spacelike separation for converging local smears -/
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
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

variable {K L : ℝ} {k l : ℕ}

variable {α : Type} {p : Filter α}
    {X₁ X₂ Y₁ Y₂ : α → Ops J.resolution.smooth}
    {m₀ : Motion s}

variable {X₀ Y₀ : ℕ → Ops J.resolution.smooth}

def edgeSingle (s : Sector J.resolution.smooth) (p : Filter α)
    (X : α → Ops J.resolution.smooth) (X₀ : ℕ → Ops J.resolution.smooth)
    (K : ℝ) (k : ℕ) : Prop :=
  (∀ i, cutGrowth s (X i) K k) ∧ (∀ j, cutGrowth s (X₀ j) K k) ∧
    ∀ e, 0 < e → ∃ A : Oph, Tendsto (fun i => cutAt s e (X i)) p (𝓝 A) ∧
      Tendsto (fun j => cutAt s e (X₀ j)) atTop (𝓝 A)

theorem edgeSingle_prod (h : edgeSingle s p X₁ X₀ K k) :
    edgeInputs s (p ×ˢ (atTop : Filter ℕ)) (fun i => X₁ i.1) (fun i => X₀ i.2) K k := by
  refine ⟨fun i => h.1 _,fun i => h.2.1 _,fun e he => ?_⟩
  obtain ⟨A,ha,hb⟩ := h.2.2 e he
  exact ⟨A,ha.comp tendsto_fst,hb.comp tendsto_snd⟩

theorem edgeSingle_same (h : edgeSingle s p X₁ X₀ K k) :
    edgeSingle s atTop X₀ X₀ K k := by
  refine ⟨h.2.1,h.2.1,fun e he => ?_⟩
  obtain ⟨A,_,hb⟩ := h.2.2 e he
  exact ⟨A,hb,hb⟩

theorem edge_zero_limit (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeSingle s atTop X₀ X₀ K k) (hy : edgeSingle s atTop Y₀ Y₀ L l)
    (hr : 0 < r) (h : ∀ᶠ j in atTop, edgeCommutes m₀ (2*r) (X₀ j) (Y₀ j)) :
    Tendsto (fun j => edgeProduct hc hd (X₀ j) (Y₀ j) 0) atTop
      (𝓝 (limUnder atTop (fun j => cutAt s d (X₀ j * Y₀ j)))) := by
  have hcau : CauchySeq (fun j => edgeProduct hc hd (X₀ j) (Y₀ j) 0) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨U,hU,V,hV,hw⟩ := eventually_prod_iff.mp
      (edge_real hc hd ht hG (edgeSingle_prod hx) (edgeSingle_prod hy) hr (h.prod_mk h) (half_pos hε))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hU.and hV)
    refine ⟨N,fun i hi j hj => ?_⟩
    have a := hw (hN i hi).1 (hN j hj).2 0 (by simpa using hr.le)
    rw [dist_eq_norm]
    simpa only [Complex.ofReal_zero] using a.trans_lt (half_lt_self hε)
  simp_rw [edgeOrder_zero] at hcau ⊢
  exact cauchy_lim hcau

theorem edge_field_limit (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeSingle s p X₁ X₀ K k) (hy : edgeSingle s p Y₁ Y₀ L l)
    (hr : 0 < r) (h : ∀ᶠ j in atTop, edgeCommutes m₀ (2*r) (X₀ j) (Y₀ j))
    (h' : ∀ᶠ i in p, edgeCommutes m₀ (2*r) (X₁ i) (Y₁ i))
    {a : α → ℝ} (ha : Tendsto a p (𝓝 0)) :
    Tendsto (fun i => edgeProduct hc hd (X₁ i) (Y₁ i) (a i)) p
      (𝓝 (limUnder atTop (fun j => cutAt s d (X₀ j * Y₀ j)))) := by
  apply edge_joint_zero (F := fun i => edgeProduct hc hd (X₁ i) (Y₁ i))
    (G := fun j => edgeProduct hc hd (X₀ j) (Y₀ j)) hr
    (edge_zero_limit hc hd ht hG (edgeSingle_same hx) (edgeSingle_same hy) hr h) _ _ ha
  · filter_upwards [h] with j hj
    exact (edgeProduct_local hc hd ht hG _ _ hj (by simp; positivity)).continuousAt
  exact fun _ he => edge_real hc hd ht hG (edgeSingle_prod hx) (edgeSingle_prod hy) hr (h'.prod_mk h) he

#print axioms XuGap.EnergyUnits.edgeSingle_prod
#print axioms XuGap.EnergyUnits.edgeSingle_same
#print axioms XuGap.EnergyUnits.edge_zero_limit
#print axioms XuGap.EnergyUnits.edge_field_limit

end EnergyUnits
end XuGap
