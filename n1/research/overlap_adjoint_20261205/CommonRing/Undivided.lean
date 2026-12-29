import CommonRing.PeriodicFloor

/-! Compare on the undivided histories. The spectral coefficient is read only after the two original limits of a fixed field. -/
noncomputable section
open Filter Topology Set MeasureTheory
open XuGap.NativeFunctionalAQuotient947
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem restore_raw {I : Type*} [Fintype I] (Z u W : ℝ) (num : I → ℝ)
    (raw A : E →ₗ[ℂ] ℂ) (q ξ : ℂ) (x : E)
    (c δ : ℝ) (hc : 0 < c) (hd : 0 < δ)
    (hz : c ≤ Real.exp (-u)*Z)
    (h : (∑ i, Real.exp (-u)*num i) ≤
      W*((Real.exp (-u)*Z)*ξ.re + (raw x - q*A x).re) + c*δ) :
    (∑ i, num i / Z) ≤ W * (ξ + centeredRead (Real.exp (-u)*Z) raw A q x).re + δ := by
  let z := Real.exp (-u)*Z
  have hp : 0 < z := hc.trans_le hz
  have he : (centeredRead z raw A q x).re = (raw x - q*A x).re / z := by
    simp only [centeredRead,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
      ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,mul_comm z⁻¹]
  rw [Complex.add_re,he,← Finset.sum_div,← mul_div_mul_left _ _ (Real.exp_pos (-u)).ne',
    div_le_iff₀ hp,Finset.mul_sum]
  apply h.trans
  change W*(z*ξ.re + (raw x - q*A x).re) + c*δ ≤ _
  rw [add_mul,mul_assoc W,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm ξ.re]
  exact add_le_add_left (by exact (mul_le_mul_of_nonneg_right hz hd.le).trans_eq (mul_comm z δ)) _

variable {D N I : Type*} [Fintype I] {l : Filter D} {k : D → Filter N}
    (Z u : D → N → ℝ) (num : I → D → N → ℝ)
    (F : E →ₗ[ℂ] ℂ) {null : Submodule ℂ E}
    (R : PeriodicRows l k (fun p n => Real.exp (-(u p n))*Z p n) F null)
    {c : ℝ} (hc : 0 < c)
    (floor : ∀ᶠ p in l, ∀ᶠ n in k p, c ≤ Real.exp (-(u p n))*Z p n)
    (ξ : ℂ) (W : ℝ) (x : ℝ → E)
    (raw : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ᶠ p in l, ∃ᶠ n in k p,
      (∑ i, Real.exp (-(u p n))*num i p n) ≤ W*((Real.exp (-(u p n))*Z p n)*ξ.re +
        (R.raw p n (x t) - R.spectator p n * R.mean p n (x t)).re) + ε)

include hc floor raw in
omit [FiniteDimensional ℂ E] in
theorem undivided_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ᶠ p in l, ∃ᶠ n in k p,
      (∑ i, num i p n / Z p n) ≤ W * (ξ + F (x t)).re + ε := by
  filter_upwards [raw (c*(ε/2)) (mul_pos hc (half_pos he))] with t ht
  let L p n := centeredRead (Real.exp (-(u p n))*Z p n) (R.raw p n)
    (R.mean p n) (R.spectator p n) (x t)
  have hl : Tendsto (fun v : D × N => L v.1 v.2) (l.bind fun p => (k p).map (Prod.mk p))
      (𝓝 (F (x t))) := ordered_limit (a := L) (R.fixed _) (R.limit _)
  have hh : ∀ᶠ p in l, ∀ᶠ n in k p,
      W * (ξ + L p n).re < W * (ξ + F (x t)).re + ε/2 := by
    have hh : Continuous (fun y : ℂ => W * (ξ + y).re) := by fun_prop
    exact ((hh.tendsto _).comp hl).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  refine (ht.and_eventually (floor.and hh)).mono (fun p hp => ?_)
  refine (hp.1.and_eventually (hp.2.1.and hp.2.2)).mono (fun n hn => ?_)
  refine (restore_raw _ _ _ _ _ _ _ _ _ _ _ hc (half_pos he) hn.2.1 hn.1).trans ?_
  exact (add_le_add_right hn.2.2.le (ε/2)).trans_eq (by rw [add_assoc,add_halves])

#print axioms XuGap.NativeSchwartz.restore_raw
#print axioms XuGap.NativeSchwartz.undivided_upper
end XuGap.NativeSchwartz
