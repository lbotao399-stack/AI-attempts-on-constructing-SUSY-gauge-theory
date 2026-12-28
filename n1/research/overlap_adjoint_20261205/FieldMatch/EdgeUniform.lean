import EdgeTelescope

/-! # Uniform comparison on the closed half disk from fixed finite bands -/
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

omit [CompleteSpace H] in
theorem edgeStage_norm (J : JointSpectrum H) (d : ℝ) (A B : Oph) (hz : 0 ≤ z.re) :
    ‖edgeStage J d A B z‖ ≤ ‖A‖*‖B‖ := by
  have h := (J.cut_band d).contraction
  exact (edge_aux_mul (edge_aux_mul (edge_aux_mul (edge_aux_mul h le_rfl)
    (edgeWave_bound J hz)) le_rfl) h).trans_eq (by ring)

omit [CompleteSpace H] in
theorem edgeStage_compare (J : JointSpectrum H) (d : ℝ) (A B A' B' : Oph) (hz : 0 ≤ z.re) :
    ‖edgeStage J d A B z - edgeStage J d A' B' z‖ ≤
        ‖A-A'‖ * ‖B‖ + ‖A'‖ * ‖B-B'‖ := by
  have eq : edgeStage J d A B z - edgeStage J d A' B' z =
      edgeStage J d (A-A') B z + edgeStage J d A' (B-B') z := by
    simp only [edgeStage,mul_sub,sub_mul]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans
    (add_le_add (edgeStage_norm _ _ _ _ hz) (edgeStage_norm _ _ _ _ hz))

variable {α : Type} {p : Filter α}
    {X₁ X₂ Y₁ Y₂ : α → Ops J.resolution.smooth}

def edgeInputs (s : Sector J.resolution.smooth) (p : Filter α)
    (X₁ X₂ : α → Ops J.resolution.smooth) (K : ℝ) (k : ℕ) : Prop :=
  (∀ i, cutGrowth s (X₁ i) K k) ∧ (∀ i, cutGrowth s (X₂ i) K k) ∧
    ∀ e, 0 < e → ∃ A : Oph, Tendsto (fun i => cutAt s e (X₁ i)) p (𝓝 A) ∧
      Tendsto (fun i => cutAt s e (X₂ i)) p (𝓝 A)

theorem edgeOrder_uniform (hx : edgeInputs s p X₁ X₂ K k)
    (hy : edgeInputs s p Y₁ Y₂ L l) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ r →
    z.re^(k+l+2) * ‖edgeOrder hc hd (X₁ i) (Y₁ i) z -
      edgeOrder hc hd (X₂ i) (Y₂ i) z‖ ≤ ε := by
  let m := k+l+2
  let c := edgePrice K L (k+l)
  have h0 := (tendsto_const_nhds (x := (2*c:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,hn,h1,hnε⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
      (h0.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))))).exists
  obtain ⟨A,ha,hb⟩ := hx.2.2 n (hd.trans_le hn)
  obtain ⟨B,hu,hv⟩ := hy.2.2 n (hd.trans_le hn)
  have h := ((((ha.sub hb).norm.mul hu.norm).add (hb.norm.mul (hu.sub hv).norm)).const_mul (r^m))
  simp only [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with i hi
  intro z hz hzr
  have hL := edgeStage_error hc hd (hx.1 i) (hy.1 i) hz hn h1
  have hR := edgeStage_error hc hd (hx.2.1 i) (hy.2.1 i) hz hn h1
  have hM := mul_le_mul (pow_le_pow_left₀ hz ((Complex.re_le_norm z).trans hzr) m)
    (edgeStage_compare J d (cutAt s n (X₁ i)) (cutAt s n (Y₁ i))
      (cutAt s n (X₂ i)) (cutAt s n (Y₂ i)) hz) (norm_nonneg _) (by positivity)
  have ht := (hM.trans_lt hi).le
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (edgeStage J d (cutAt s n (X₁ i)) (cutAt s n (Y₁ i)) z) _) (by positivity :
     0 ≤ z.re^(k+l+2))).trans ?_
  rw [mul_add]
  refine (add_le_add hL (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (edgeStage J d (cutAt s n (X₂ i)) (cutAt s n (Y₂ i)) z) _) (by positivity))).trans ?_
  rw [mul_add,norm_sub_rev (edgeStage J d (cutAt s n (X₂ i)) (cutAt s n (Y₂ i)) z)]
  refine (add_le_add le_rfl (add_le_add ht hR)).trans ?_
  change 2 * c / ↑n + (ε/3 + 2 * c / ↑n) ≤ ε
  change 2*c / ↑n < ε/3 at hnε
  linarith

#print axioms XuGap.EnergyUnits.edgeStage_norm
#print axioms XuGap.EnergyUnits.edgeStage_compare
#print axioms XuGap.EnergyUnits.edgeOrder_uniform

end EnergyUnits
end XuGap
