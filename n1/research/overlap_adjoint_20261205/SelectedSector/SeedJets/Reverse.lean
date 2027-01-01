import SeedJets.Closure

/-! A reverse exponential shift transports the unmarked bound back to the center. The shifts cost no constant in the center estimate. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory WickJets KernelJets
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B : ℝ}
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
    {f q : chart → E → ℂ} {P : chart → ℝ} {a : chart → ℂ}

theorem local_price (p : KernelJets.Variation N u D (fun _ => 1) f)
    (b : KernelJets.Variation N u L (fun _ => 1) q) (ma : Measurable a)
    (hp : ∀ z, 0 ≤ P z) (unit : ∀ z, q z u = 1)
    (h : ∀ᶠ x in 𝓝 u, ∀ z, a z * f z x ≠ 0 → ‖a z‖ ≤ P z * ‖q z x‖) :
    KernelJets.Variation N u D P (fun z x => a z * f z x) := by
  have hc (z : chart) (w : E) : ContinuousAt (fun x => P z * ‖q z x‖) w :=
    continuousAt_const.mul (b.atCenter z).1.continuous.continuousAt.norm
  refine ⟨p.rate,hp,fun w => ma.mul (p.measured w),fun z => ?_,fun δ hδ => ?_⟩
  · have c := extend (p.atCenter z) (mul_nonneg p.rate (energy_pos _).le) zero_le_one
      (mul_nonneg (hp z) (norm_nonneg _)) (hc z u) (h.mono (fun x hx => hx z))
    simpa only [unit,norm_one,mul_one] using c
  obtain ⟨A,C,ha,hs,hf⟩ := p.near (δ/2) (half_pos hδ)
  obtain ⟨_,T,_,ht,hq⟩ := b.near (δ/2) (half_pos hδ)
  refine ⟨A,T*C,ha,mul_nonneg ht hs,?_⟩
  filter_upwards [hf,hq,eventually_eventually_nhds.mpr h] with w hw hu hv z
  have eb := energy_pos z.val
  have hz := hp z
  have c := extend (hw z) (by positivity) (by positivity) (mul_nonneg hz (norm_nonneg _))
    (hc z w) (hv.mono fun x hx => hx z)
  refine c.enlarge (by positivity) le_rfl (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu z).value hz) (by positivity)).trans ?_
  have eq : Real.exp (δ*energy z.val) =
      Real.exp (δ/2*energy z.val)*Real.exp (δ/2*energy z.val) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [eq]
  exact le_of_eq (by ring)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.local_price
