import TargetReconstruction.Rotation.ConeMeasure
import TargetReconstruction.Rotation.ConeBound
import TargetReconstruction.Rotation.ConeMotion

/-! # The forward spectral measure for translations and for point words -/

namespace TargetReconstruction.Rotation
open Complex MeasureTheory Filter Paper Cone
open scoped Topology ContDiff ComplexConjugate
noncomputable section

theorem coneMeasure : ConeMeasure := by
  intro f c sm bd sy p d
  have h : Pos f := ⟨sy,p⟩
  obtain ⟨C,hC⟩ := bd
  refine represent h c ⟨C,fun a => hC _ ?_⟩ (of_smooth h sm d)
  simp; linarith [a.2]

namespace Cone

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {n : ℕ}

private lemma reflect_deriv (F B : Space → ℂ) (e : F =ᶠ[𝓝 0] (fun z => B (flip z)))
    (s : ∀ μ, ContDiffAt ℝ 2 (fun t : ℝ => B (t • axis μ)) 0) (μ : Fin 4) :
    ContDiffAt ℝ 2 (fun t : ℝ => F (t • axis μ)) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => F (t • axis μ)) 0 =
      iteratedDeriv 2 (fun t : ℝ => B (t • axis μ)) 0 := by
  have a : Tendsto (fun t : ℝ => t • axis μ) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • axis μ) by fun_prop).tendsto 0
  have f : (fun t : ℝ => F (t • axis μ)) =ᶠ[𝓝 0] (fun t : ℝ => B (flip (t • axis μ))) :=
    e.comp_tendsto a
  by_cases l : μ = 3
  · subst μ
    have b : (fun t : ℝ => F (t • axis 3)) =ᶠ[𝓝 0] (fun t : ℝ => B ((-t) • axis 3)) := by
      simpa using f
    let g (t : ℝ) := B (t • axis 3)
    have cg : ContDiffAt ℝ 2 (fun t => g (-t)) 0 :=
      ContDiffAt.comp (g := g) (f := fun t => -t) 0 (by simpa [g] using s 3) (by fun_prop)
    refine ⟨cg.congr_of_eventuallyEq b, (b.iteratedDeriv_eq 2).trans ?_⟩
    simpa [g] using iteratedDeriv_comp_neg 2 g 0
  · simp only [flip_smul,flip_space l] at f
    exact ⟨(s μ).congr_of_eventuallyEq f,f.iteratedDeriv_eq 2⟩

private lemma test_lim (h : RightAngles o G) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good 0 (w i)) {m : ℕ} (d : Fin m → ℂ) (a : Fin m → Space)
    {t : ℝ} (ht : 0 < t) (ha : ∀ i, t ≤ a i 3) (z : Space) (hz : -t ≤ z 3) :
    Tendsto (fun r => test (kernel o (eval G r) c w) d a z) (𝓝[>] 0)
      (𝓝 (test (kernel o (dots G) c w) d a z)) := by
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (pair_lim h c hw _ ?_)
  simp only [flip_time,PiLp.add_apply,PiLp.sub_apply]
  linarith [ha i,ha j]

private lemma finite_point (h : RightAngles o G) (p : EuclideanCone o G)
    (c : Fin n → ℂ) {w : Fin n → Dots V} (hw : ∀ i, Good 0 (w i)) :
    FiniteLap (kernel o (dots G) c w) := by
  intro t ht m d a ha
  have ha' (i) := ht.le.trans (ha i)
  have lim : Tendsto (fun r => lap (test (kernel o (eval G r) c w) d a) t) (𝓝[>] 0)
      (𝓝 (lap (test (kernel o (dots G) c w) d a) t)) := by
    refine tendsto_finsetSum _ fun μ _ => ?_
    have plus : -t ≤ (t • axis μ) 3 := by
      by_cases e : μ = 3
      · simp [e]; linarith
      · simp [axis,Ne.symm e,ht.le]
    have minus : -t ≤ ((-t) • axis μ) 3 := by
      by_cases e : μ = 3
      · simp [e]
      · simp [axis,Ne.symm e,ht.le]
    exact ((test_lim h c hw d a ht ha _ plus).add (test_lim h c hw d a ht ha _ minus)).sub
      (tendsto_const_nhds.mul (test_lim h c hw d a ht ha (0 • axis μ) (by simp [ht.le])))
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp lim) ?_
  filter_upwards [eventually_all.mpr fun i => good_eventually ((good_iff _).mp (hw i)),
    smooth_pair h (coeff d c) (family_good hw ha')] with r hr sr
  let F := test (kernel o (eval G r) c w) d a
  let B := pair o (eval G r) (coeff d c) (family a w)
  have e : F =ᶠ[𝓝 0] fun z => B (flip z) := by
    have l : Continuous (fun z : Space => -(z 3)) := by fun_prop
    filter_upwards [(l.tendsto 0).eventually (gt_mem_nhds (show -((0 : Space) 3) < t by simpa))]
      with z hz
    have b := flatten (smear_pos h r) c hr d a ha' (flip z) (fun i => by
      rw [flip_time]; exact hz.le.trans (ha i))
    rw [flip_flip] at b
    exact b.symm
  have q := reflect_deriv F B e sr
  refine lift_lap F (fun μ => (q μ).1) ?_ ht (double_test (smear_pos h r) c hr ht m d a ha)
  simp_rw [fun μ => (q μ).2]
  exact cone_pair p _ (family_good hr ha')

end Cone

theorem pointSpectral : PointSpectral := by
  intro V _ _ o G h p n c w hw
  have b (i) := (good_iff _).mpr (hw i)
  have pos : Pos (kernel o (dots G) c w) :=
    ⟨Cone.symm h c b,positive (point_pos h) c b⟩
  exact represent pos (kernel_continuous h c b) (diagonal h c b) (finite_point h p c b)

end
end TargetReconstruction.Rotation
