import LocalBounds.DegreeLabel
/-! Scalar approximation of a weak point field on arbitrary domain
vectors. Regularity supplies a common integrable bound after rescaling. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {F : PointFamily m Λ} {q : Charges g F.grade}

theorem Compose.weak_kernel (a : Packet) {f : Spacetime → ℂ} {B : ℝ}
    (hc : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun n => ∫ x, (hookTests.val (a.probe hookTests n) x : ℂ) * f x)
      atTop (𝓝 (f 0)) := by
  have rescale (n : ℕ) :
      (∫ x, (hookTests.val (a.probe hookTests n) x : ℂ) * f x) =
      ∫ x, a.p.f x • f (a.p.radius n • x) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : Spacetime => a.p.f y • f (a.p.radius n • y)) (a.pos n).le
    have dim : Module.finrank ℝ Spacetime = 4 := by simp [Spacetime,Module.finrank_pi_fintype]
    rw [dim] at h
    simp only [smul_inv_smul₀ (a.pos n).ne'] at h
    rw [a.evaluates]
    have sm (r : ℝ) (z : ℂ) : (r:ℂ) * z = r • z := Complex.coe_smul r z
    simp only [Packet.kernel,sm,smul_assoc,
      integral_smul,h,inv_smul_smul₀ (pow_ne_zero 4 (a.pos n).ne')]
  simp_rw [rescale]
  have mass : (∫ x, a.p.f x • f 0) = f 0 := by rw [integral_smul_const,a.p.mass,one_smul]
  rw [← mass]
  refine tendsto_integral_of_dominated_convergence (fun x => a.p.f x * B)
    (fun n => (a.p.cont.smul (hc.comp (continuous_const.smul continuous_id))).aestronglyMeasurable)
    ((a.p.cont.integrable_of_hasCompactSupport a.p.supp (μ:=volume)).mul_const B) ?_ ?_
  · intro n
    filter_upwards with x
    rw [norm_smul,Real.norm_of_nonneg (a.p.pos x)]
    exact mul_le_mul_of_nonneg_left (hb _) (a.p.pos x)
  · filter_upwards with x
    have h0 : Tendsto (fun n => a.p.radius n • x) atTop (𝓝 0) := by
      simpa only [zero_smul] using a.p.shrink.smul (tendsto_const_nhds (x:=x))
    exact ((hc.tendsto 0).comp h0).const_smul (a.p.f x)

theorem Compose.weak_packet (loc : F.Local g q.positive hookTests) (a : Packet)
    (i : Λ) (u v : D) :
    Tendsto (fun n => ⟪u,(F.read g q.positive hookTests i ⟨_,a.valid hookTests n⟩).act v⟫_ℂ)
      atTop (𝓝 ((F.point i).regular.form u v)) := by
  have hp := weak_kernel a ((F.point i).regular_continuous m u v)
    ((F.point i).regular_bound m u v)
  have origin (w : D) : m.move 0 w = w := by
    apply Subtype.ext
    change m.U 0 w = (w:H)
    rw [m.zero]
    rfl
  rw [origin,origin] at hp
  refine hp.congr' (Eventually.of_forall fun n => ?_)
  exact ((F.build g q.positive hookTests loc).weak i ⟨_,a.valid hookTests n⟩ u v).symm

theorem Compose.weak_label (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (a : Packet) (i : Λ) (u v : D) :
    Tendsto (fun n => ⟪u,(F.read g q.positive hookTests i ⟨_,a.valid hookTests n⟩).act v⟫_ℂ)
      atTop (𝓝 ((F.point i).form u v)) := by
  rw [reg i u v]
  exact weak_packet (q:=q) loc a i u v

#print axioms XuGap.Compose.weak_kernel
#print axioms XuGap.Compose.weak_packet
#print axioms XuGap.Compose.weak_label
end XuGap
