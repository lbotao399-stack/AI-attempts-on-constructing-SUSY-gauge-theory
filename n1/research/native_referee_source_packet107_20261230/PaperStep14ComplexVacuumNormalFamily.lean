import PaperStep14CommonVacuumCompact
import PaperStep13TopCauchy
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual Step14 undivided compensated complex vacuum normal family.
Each physical period has its own finite bound M. No denominator is
introduced on the complex disk; zero limits remain permitted. -/
noncomputable section
open Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace Paper.Step14ComplexVacuumNormalFamily
/-- Compact inner disk with genuine Cauchy spare R, separate physical amplitude M. -/
theorem disk_cauchy_lip (target : ℂ) (C : ℂ→ℂ) (r M R : ℝ)
    (_hr : 0≤r) (hR : 0<R)
    (hbound : ∀ z∈closedBall target (r+R), ‖C z‖≤M)
    (hhol : DifferentiableOn ℂ C (ball target (r+2*R)))
    (z w : ℂ) (hz:z∈closedBall target (r)) (hw:w∈closedBall target (r)) :
    ‖C z-C w‖≤M/R*‖z-w‖ := by
  by_cases he:z=w
  · simp [he]
  let d:=z-w
  have hd:0<‖d‖:=norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let ρ:=R/‖d‖
  have hρ:0<ρ:=div_pos hR hd
  let f:ℂ→ℂ := fun u=>C (w+u*d)
  have hseg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      ‖w+(t:ℂ)*d-target‖≤r := by
    have h1:‖w-target‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using hw
    have h2:‖z-target‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using hz
    have hdecomp : w+(t:ℂ)*d-target = (1-(t:ℂ))*(w-target)+(t:ℂ)*(z-target) := by
      dsimp [d]; ring
    rw [hdecomp]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,show (1-(t:ℂ))=((1-t:ℝ):ℂ) by push_cast; ring,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.2]),abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left h2 ht.1]
  have harg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (u:ℂ)
      (hu:‖u-(t:ℂ)‖≤ρ) :
      ‖w+u*d-target‖≤r+R := by
    have e : w+u*d-target=(w+(t:ℂ)*d-target)+(u-(t:ℂ))*d := by ring
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hm:=mul_le_mul_of_nonneg_right hu hd.le
    have hr : ρ*‖d‖=R:=by dsimp [ρ]; field_simp
    rw [hr] at hm
    linarith [hseg t ht]
  have hD (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      DiffContOnCl ℂ f (ball (t:ℂ) ρ) := by
    have hdiff : DifferentiableOn ℂ f (closedBall (t:ℂ) ρ) := by
      intro u hu
      have hu' : ‖u-(t:ℂ)‖≤ρ:=by simpa [mem_closedBall,dist_eq_norm] using hu
      have hmem : w+u*d∈ball target (r+2*R) := by
        rw [mem_ball,dist_eq_norm]
        linarith [harg t ht u hu']
      exact ((hhol.differentiableAt (isOpen_ball.mem_nhds hmem)).comp u
        ((differentiableAt_const (𝕜 := ℂ) w).add (differentiableAt_id.mul (differentiableAt_const d)))).differentiableWithinAt
    exact ⟨hdiff.mono (by intro u hu; exact mem_closedBall.mpr (mem_ball.mp hu).le),
      hdiff.continuousOn.mono (closure_ball_subset_closedBall)⟩
  have hv (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (u:ℂ) (hu:u∈sphere (t:ℂ) ρ) : ‖f u‖≤M := by
    apply hbound
    rw [mem_closedBall,dist_eq_norm]
    exact harg t ht u (by simpa [mem_sphere,dist_eq_norm] using (mem_sphere.mp hu).le)
  have hh:=Paper.Step13TopInverse.line_deriv_bound f ρ M hρ hD hv
  have h1 : f 1=C z:=by dsimp [f,d]; simp
  have h0 : f 0=C w:=by dsimp [f]; simp
  rw [h1,h0] at hh
  exact hh.trans_eq (by dsimp [ρ,d]; rw [div_div_eq_mul_div,mul_div_right_comm])

def InnerDisk (r:ℝ):=closedBall (0:ℂ) r

instance (r:ℝ) : CompactSpace (InnerDisk r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) r)

/-- Actual vacuum readout on compact inner coupling disk. -/
def onDisk (r R:ℝ) (hR:0<R) (D:ℂ→ℂ)
    (hd:DifferentiableOn ℂ D (ball 0 (r+2*R))) :
    InnerDisk r →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z=>D z.val, hd.continuousOn.comp_continuous continuous_subtype_val (by
      intro z
      rw [mem_ball]
      have h:=z.property
      change dist z.val 0≤r at h
      linarith)⟩

@[simp] theorem onDisk_apply (r R:ℝ) (hR:0<R) (D:ℂ→ℂ)
    (hd:DifferentiableOn ℂ D (ball 0 (r+2*R))) (z:InnerDisk r) :
    onDisk r R hR D hd z=D z.val := rfl

/-- Actual compensated finite cutoff vacua on the complex prescribed
coupling disk converge uniformly along ONE common cutoff subsequence
on EVERY fixed physical period. Positive vacuum lower is a separate
real selected-family assertion. -/
theorem actual_undivided_vacuum_limits (D:ℕ→ℕ→ℂ→ℂ) (M:ℕ→ℝ)
    (r R:ℝ) (hr:0≤r) (hR:0<R) (hM:∀ p,0≤M p)
    (hhol:∀ p n,DifferentiableOn ℂ (D p n) (ball 0 (r+2*R)))
    (hbound:∀ p n z, z∈closedBall (0:ℂ) (r+R) → ‖D p n z‖≤M p) :
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ Δ:ℕ→ℂ→ℂ,
      ∀ p,TendstoUniformlyOn (fun n z=>D p (φ n) z) (Δ p) atTop (closedBall 0 r) ∧
      DifferentiableOn ℂ (Δ p) (ball 0 r) := by
  classical
  let F : ℕ→ℕ→InnerDisk r →ᵇ ℂ := fun p n=>onDisk r R hR (D p n) (hhol p n)
  have hB:∀ p n (z:InnerDisk r),‖F p n z‖≤M p:=by
    intro p n z
    exact hbound p n z.val (mem_closedBall.mpr ((mem_closedBall.mp z.property).trans (by linarith)))
  have hL:∀ p n (z w:InnerDisk r),dist (F p n z) (F p n w)≤(M p/R)*dist z w:=by
    intro p n z w
    change dist (D p n z.val) (D p n w.val)≤M p/R*dist z.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    exact disk_cauchy_lip 0 (D p n) r (M p) R hr hR
      (hbound p n) (hhol p n) z.val w.val z.property w.property
  obtain ⟨φ,hφ,δ,hδ⟩:=Paper.Step14CommonVacuumCompact.common_cutoff_uniform
    (K:=fun _=>InnerDisk r) F M (fun p=>M p/R) (fun p=>div_nonneg (hM p) hR.le) hB hL
  let Δ : ℕ→ℂ→ℂ := fun p z=>if h:z∈closedBall (0:ℂ) r then δ p ⟨z,h⟩ else 0
  refine ⟨φ,hφ,Δ,?_⟩
  intro p
  have hu:TendstoUniformlyOn (fun n z=>D p (φ n) z) (Δ p) atTop (closedBall 0 r):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hδ p)) ε hε] with n hn
    intro z hz
    dsimp only [Δ]
    rw [dif_pos hz]
    exact hn (⟨z,hz⟩:InnerDisk r)
  refine ⟨hu,?_⟩
  apply (hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall fun n=>(hhol p (φ n)).mono ?_) isOpen_ball
  exact ball_subset_ball (by linarith)

end Paper.Step14ComplexVacuumNormalFamily
#print axioms Paper.Step14ComplexVacuumNormalFamily.disk_cauchy_lip
#print axioms Paper.Step14ComplexVacuumNormalFamily.actual_undivided_vacuum_limits
