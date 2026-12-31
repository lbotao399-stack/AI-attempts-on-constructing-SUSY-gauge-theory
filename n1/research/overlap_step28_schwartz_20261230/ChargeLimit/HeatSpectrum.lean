import ChargeLimit.HeatExcision

/-! A multiplier vanishing on the whole cone can touch its boundary.
Translate the argument into the interior and take a Schwartz limit.
This gives exactly the spectral multiplier test at every cut. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open Physical
variable {n : ℕ} {g : Test}

lemma continuous_offset (K : Bundle k →L[ℝ] X) (g : Test) (hφ : HasCompactSupport (⇑φ)) :
    Continuous (fun t : ℝ => multiplier K (shiftBy (-atTime t) g) φ) := by
  let G := fun y : ℝ × Bundle k => g (K y.2 + atTime y.1) * φ y.2
  have hs := ((g.smooth ⊤).comp ((K.contDiff.comp contDiff_snd).add
    (contDiff_atTime.comp contDiff_fst))).mul ((φ.smooth ⊤).comp contDiff_snd)
  refine SchwartzKernel.continuous_family G hs _ ?_ ?_
  · intro t x
    rw [mult_apply,shiftBy_apply,sub_neg_eq_add]
  · intro _
    refine ⟨tsupport φ,hφ.isCompact,Eventually.of_forall fun t x hx => ?_⟩
    rw [mult_apply,image_eq_zero_of_notMem_tsupport hx,mul_zero]

lemma open_future : IsOpen {p | strictFuture p} := by
  have hq : Continuous (fun x : X => lorentzForm x x) := by
    unfold lorentzForm
    fun_prop
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)).inter
    (isOpen_lt continuous_const hq)

lemma offset_off (hn : n ≠ 0) (hg : ∀ p ∈ allowed n, g p = 0)
    {t : ℝ} (ht : 0 < t) {p : X} (hp : p ∈ tsupport (shiftBy (-atTime t) g)) :
    p ∉ allowed n := by
  intro hc
  have he : strictFuture (p + atTime t) := by
    rw [add_comm]
    exact future_add (time_future ht) hc.2
  have hl : Continuous fun x : X => x + atTime t := continuous_id.add continuous_const
  refine (show p ∉ tsupport (shiftBy (-atTime t) g) from ?_) hp
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(hl.tendsto p).eventually (open_future.eventually_mem he)] with x hx
  rw [shiftBy_apply,sub_neg_eq_add]
  exact hg _ ⟨fun h => (hn h).elim,hx.1.le,hx.2.le⟩

theorem Boundary.restricted (hf : Boundary H F) (h : Bound H N C) : Restricted F := by
  intro n g hg φ
  by_cases hn : n = 0
  · subst n
    exact hf.total h g (hg 0 (zero_allowed 0)) φ
  let K := tailSum k n
  refine compact_induction (P:=fun ψ => F (multiplier K g ψ) = 0)
    (isClosed_eq (F.continuous.comp (multiplier _ _).continuous) continuous_const) ?_ φ
  intro ψ hc
  have ht := (F.continuous.comp (continuous_offset K g hc)).continuousWithinAt
    (x:=0) (s:=Ioi 0)
  have he : shiftBy (-atTime 0) g = g := by ext; simp [atTime]
  unfold ContinuousWithinAt at ht
  simp only [Function.comp_apply,he] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs := mult_support K (shiftBy (-atTime t) g) ψ
  exact (hf.off_cone h hn (hc.of_isClosed_subset (isClosed_tsupport _) (hs.trans inter_subset_left))
    (fun _ hx => offset_off hn hg ht (hs hx).2)).symm

end ChargeLimit.Heat
