import ChargeLimit.DiskIntegral
import ChargeLimit.Slice

/-! For a compact smearing, the simultaneous deformation stays in
the tube on the whole support. No behavior away from that support
is used when proving holomorphy. -/
noncomputable section
open Paper Complex Set MeasureTheory Filter
open scoped ContDiff SchwartzMap
namespace ChargeLimit.Ordered
variable {k : ℕ} {ε R : ℝ} {f : Points k → ℂ} {F : ComplexPoints k → ℂ}

def packet (h : Fin k → 𝓢(Space,ℂ)) (x : Points k) : ℂ := ∏ i, h i (x i)

lemma packet_smooth (h : Fin k → 𝓢(Space,ℂ)) : ContDiff ℝ ∞ (packet h) := by
  apply contDiff_prod
  exact fun i _ => ((h i).smooth ⊤).comp (show ContDiff ℝ ∞ (fun x : Points k => x i) by fun_prop)

lemma packet_compact {h : Fin k → 𝓢(Space,ℂ)} (hh : ∀ i, HasCompactSupport (⇑(h i))) :
    HasCompactSupport (packet h) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (s:=fun i => tsupport (h i)) hh)
  intro x hx i _
  apply subset_tsupport
  exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)

structure Box (f : Points k → ℂ) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  contains : ∀ x ∈ tsupport f, ‖x‖ ≤ R

theorem has_box (hc : HasCompactSupport f) : ∃ R, Box f R := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  exact ⟨max 0 r,le_max_left _ _,fun x hx => (hr x hx).trans (le_max_right _ _)⟩

lemma path_continuous (ε R : ℝ) :
    ContinuousOn (fun p : ℂ × Points k => path ε R p.1 p.2) (disk ×ˢ tsupport f) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro μ
  have hu : ContinuousOn (fun p : ℂ × Points k => chart (speed ε R) p.1)
      (disk ×ˢ tsupport f) :=
    (chart_diff _).continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hx (j : Fin 4) : Continuous (fun p : ℂ × Points k => (p.2 i j:ℂ)) := by fun_prop
  by_cases hm : μ = 3
  · simp only [path,if_pos hm]
    exact (hu.mul (hx 3).continuousOn).sub continuousOn_const
  · simp only [path,if_neg hm]
    exact (hx _).continuousOn

def deform (F : ComplexPoints k → ℂ) (f : Points k → ℂ) (ε R : ℝ) (v : ℂ) : ℂ :=
  ∫ x, f x * F (path ε R v x)

lemma deform_diff (hF : DifferentiableOn ℂ F (tube k)) (hf : Continuous f)
    (hc : HasCompactSupport f) (he : 0 < ε) (hR : Box f R) :
    DifferentiableOn ℂ (deform F f ε R) disk := by
  let G (v : ℂ) (x : Points k) := f x * F (path ε R v x)
  have hEq : deform F f ε R = fun v => ∫ x in tsupport f, G v x := by
    funext v
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  rw [hEq]
  apply compact_disk hc
  · exact (hf.comp continuous_snd).continuousOn.mul (hF.continuousOn.comp
      (path_continuous ε R) (fun p hp => path_tube he hR.nonneg _ (hR.contains p.2 hp.2)))
  intro x hx
  exact (hF.comp (path_diff ε R x) (fun v _ =>
    path_tube he hR.nonneg v (hR.contains x hx))).const_mul (f x)

theorem read_deform (hF : DifferentiableOn ℂ F (tube k)) (hf : Continuous f)
    (hc : HasCompactSupport f) (he : 0 < ε) (hR : Box f R) :
    Recovers (fun n => deform F f ε R (node n)) (endpoint (speed ε R))
      (∫ x, f x * F (shifted ε x)) := by
  have hd := disk_read (deform_diff hF hf hc he hR) (endpoint_lt (speed_pos he hR.nonneg))
  simpa only [deform,path_end he hR.nonneg] using hd

end ChargeLimit.Ordered
