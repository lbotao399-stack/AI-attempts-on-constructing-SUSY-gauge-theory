import EdgeUniform

/-! # Uniform comparison up to the spacelike boundary with fixed exterior energy -/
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

theorem edge_circle (hx : edgeInputs s p X₁ X₂ K k)
    (hy : edgeInputs s p Y₁ Y₂ L l) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ∀ z : ℂ, ‖z‖ = r →
    (2*r*|z.re|)^(k+l+2) * ‖edgeProduct hc hd (X₁ i) (Y₁ i) z -
      edgeProduct hc hd (X₂ i) (Y₂ i) z‖ ≤ ε := by
  let n := k+l+2
  let c := Real.exp (r*d)
  have he : 1 ≤ c := Real.one_le_exp_iff.mpr (by positivity)
  have hc' : 0 < c := Real.exp_pos _
  let δ := ε / ((2*r)^n * c^2)
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 := edgeOrder_uniform hc hd hx hy hr hδ
  have h2 := edgeOrder_uniform hc hd hy hx hr hδ
  rw [Nat.add_comm l k] at h2
  filter_upwards [h1,h2] with i ha hb
  intro z hz
  have m : (2*r)^n * c^2 * δ = ε := mul_div_cancel₀ _ (by positivity)
  change (2*r*|z.re|)^n * _ ≤ ε
  rw [mul_pow]
  unfold edgeProduct byOrder
  split_ifs with hp
  · rw [abs_of_nonneg hp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ha z hp hz.le) (by positivity :
      0 ≤ (2*r)^n)).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ he)) hδ.le).trans_eq m
  have hn : 0 ≤ (-z).re := by simpa using (le_of_not_ge hp)
  have ha' := hb (-z) hn (by rw [norm_neg,hz])
  have ht := edgeEnd_bound J hd.le hz.le
  rw [abs_of_neg (lt_of_not_ge hp), ← Complex.neg_re]
  unfold edgeReverse
  rw [← sub_mul,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (edge_aux_mul (edge_aux_mul ht le_rfl) ht)
    (by positivity : 0 ≤ (2*r)^n * (-z).re^n)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ha'
    (by positivity : 0 ≤ (2*r)^n*c^2)).trans_eq m)
  unfold n c
  ring

def edgeCommutes (m : Motion s) (r : ℝ) (X Y : Ops J.resolution.smooth) : Prop :=
  ∀ t : ℝ, |t| < r → translateOp m (t • Continuum.basis 0) X * Y =
    Y * translateOp m (t • Continuum.basis 0) X

theorem edge_real (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (hx : edgeInputs s p X₁ X₂ K k)
    (hy : edgeInputs s p Y₁ Y₂ L l) (hr : 0 < r)
    (h : ∀ᶠ i in p, edgeCommutes m₀ (2*r) (X₁ i) (Y₁ i) ∧
      edgeCommutes m₀ (2*r) (X₂ i) (Y₂ i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in p, ∀ a : ℝ, |a| ≤ r → ‖edgeProduct hc hd (X₁ i) (Y₁ i) a -
      edgeProduct hc hd (X₂ i) (Y₂ i) a‖ ≤ ε := by
  let n := k+l+2
  have hp : 0 < (r^2)^n := by positivity
  filter_upwards [h,edge_circle hc hd hx hy hr (mul_pos hp hε)] with i hcomm hb
  intro a ha
  exact le_of_mul_le_mul_left (edge_bound n hr
    (fun _ hz => edgeProduct_local hc hd ht hG _ _ hcomm.1 (by linarith))
    (fun _ hz => edgeProduct_local hc hd ht hG _ _ hcomm.2 (by linarith)) hb ha) hp

#print axioms XuGap.EnergyUnits.edge_circle
#print axioms XuGap.EnergyUnits.edge_real

end EnergyUnits
end XuGap
