import TwistCover
import CellUnfold
import CliffordRegularity

/-! # Weak kernel vectors of the twisted Dirac operator are smooth -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ContDiff Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Set MeasureTheory Filter
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.WeakRegularity

theorem slash_periodic (ε : ℝ) {f : Vec → Fiber} (h : ContDiff ℝ 2 f) (p : periodicColor f) :
    periodicColor (slashRead ε f) := by
  intro x j
  rw [slashRead,slashRead,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariant_seam ε h p i x j]
  exact gamma_fiber i _ _ _

theorem two_le : (2:WithTop ℕ∞) ≤ ∞ := by
  exact show ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top

/-- The weak equation on the cell: orthogonal to every smooth twisted image. -/
def CellWeak (ε : ℝ) (g : Vec → Fiber) : Prop := ∀ f : Vec → Fiber, ContDiff ℝ 2 f →
  periodicColor f → ∫ x in univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1, ⟪g x,slashRead ε f x⟫_ℂ = 0

theorem slash_congr (ε : ℝ) {f h : Vec → Fiber} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    {x : Vec} (q : f =ᶠ[𝓝 x] h) : slashRead ε f x = slashRead ε h x := by
  rw [slash_symbol ε hf,slash_symbol ε hh,q.fderiv_eq,q.eq_of_nhds]

/-- A small test on the cover sees the cell equation. -/
theorem small_test {ε : ℝ} {g : Vec → Fiber} (W : CellWeak ε g) {f : Vec → Fiber}
    (hf : ContDiff ℝ 2 f) {y : Vec} (s : tsupport f ⊆ Metric.ball y (1/4)) :
    ∫ x, ⟪extend g x,slashRead ε f x⟫_ℂ = 0 := by
  have t : Function.support f ⊆ Metric.ball y (1/4) := (subset_tsupport f).trans s
  have hp : ContDiff ℝ 2 (periodize f) := by
    have a := periodize_smooth t (n:=2) (by exact_mod_cast hf)
    exact_mod_cast a
  have pp := periodize_color f
  have inv (x : Vec) (i : Fin 4) : ⟪extend g (x+Pi.single i 1),
      slashRead ε (periodize f) (x+Pi.single i 1)⟫_ℂ =
      ⟪extend g x,slashRead ε (periodize f) x⟫_ℂ := by
    have a := extend_color g x i
    have b := slash_periodic ε hp pp x i
    change ⟪extend g (x+e i),slashRead ε (periodize f) (x+e i)⟫_ℂ = _
    rw [a,b]
    exact LinearIsometry.inner_map_map _ _ _
  have c := cell_integral (V:=ℂ)
    (f:=fun x => ⟪extend g x,slashRead ε (periodize f) x⟫_ℂ) inv y
  have m : MeasurableSet (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have d : ∫ x in univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1,
      ⟪extend g x,slashRead ε (periodize f) x⟫_ℂ = 0 := by
    rw [← W (periodize f) hp pp]
    exact setIntegral_congr_fun m fun x hx => by simp only [extend_cell g hx]
  rw [d] at c
  have mc : MeasurableSet (centred y) := by
    have q : centred y = univ.pi fun i => Ico (y i-1/2) (y i+1/2) := by
      ext x; simp [centred]
    rw [q]
    exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have near {x : Vec} (h : x ∈ centred y) : ‖x-y‖ ≤ 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(h i).1,(h i).2]
  have same : ∫ x in centred y, ⟪extend g x,slashRead ε f x⟫_ℂ = 0 := by
    rw [← c]
    exact setIntegral_congr_fun mc fun x hx => by
      simp only [slash_congr ε hp hf (periodize_near t (near hx))]
  rw [← same,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have o : x ∉ tsupport f := by
    intro q
    apply hx
    have r := mem_ball_iff_norm.mp (s q)
    intro i
    have a := abs_lt.mp ((norm_le_pi_norm (x-y) i).trans_lt r)
    simp only [Pi.sub_apply] at a
    constructor <;> linarith [a.1,a.2]
  rw [slash_symbol ε hf,fderiv_of_not_mem_tsupport ℝ o,image_eq_zero_of_nmem_tsupport o]
  simp

theorem scalar_smooth {φ : Vec → ℂ} (h : ContDiff ℝ ∞ φ) (w : Fiber) :
    ContDiff ℝ ∞ (fun x => φ x • w) :=
  (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ).contDiff.comp h

theorem slash_test (ε : ℝ) {φ : Vec → ℂ} (h : ContDiff ℝ ∞ φ) (w : Fiber) (x : Vec) :
    slashRead ε (fun x => φ x • w) x =
      (∑ i, fderiv ℝ φ x (e i) • gammaFiber i w) + φ x • zeroOrder ε x w := by
  have k : ContDiff ℝ ∞ (fun x => φ x • w) := scalar_smooth h w
  rw [slash_symbol ε (k.of_le two_le),map_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have d := (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ).hasFDerivAt.comp x
    ((h.differentiable (by simp)) x).hasFDerivAt
  have d' : fderiv ℝ (fun x => φ x • w) x = _ := d.fderiv
  rw [d']
  change gammaFiber i (fderiv ℝ φ x (e i) • w) = _
  rw [map_smul]

theorem gamma_clifford : Clifford gammaFiber :=
  ⟨gamma_square,fun _ _ h => gamma_anti h,gamma_inner⟩

theorem small_weak {ε : ℝ} {g : Vec → Fiber} (W : CellWeak ε g) :
    SmallWeak gammaFiber (zeroOrder ε) (extend g) := by
  intro φ w y sφ tφ
  have k : ContDiff ℝ ∞ (fun x => φ x • w) := scalar_smooth sφ w
  have t : tsupport (fun x => φ x • w) ⊆ Metric.ball y (1/4) := by
    refine (closure_mono ?_).trans tφ
    intro x hx z
    exact hx (by simp only [z,zero_smul])
  have a := small_test W (k.of_le two_le) t
  simpa only [slash_test ε sφ] using a

/-- Every square integrable weak kernel field on the cell agrees almost everywhere
with a smooth twisted field whose covariant Dirac operator vanishes. -/
theorem cell_regularity {ε : ℝ} {g : Vec → Fiber} (hg : StronglyMeasurable g)
    (l : IntegrableOn g (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1)) (W : CellWeak ε g) :
    ∃ f : Vec → Fiber, ContDiff ℝ ∞ f ∧ periodicColor f ∧ (∀ x, slashRead ε f x = 0) ∧
      ∀ᵐ x ∂volume.restrict (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1), g x = f x := by
  have m : MeasurableSet (univ.pi fun _ : Fin 4 => Ico (0:ℝ) 1) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have hm := extend_measurable hg
  have li : LocallyIntegrable (extend g) volume := by
    refine cell_integrable hm.aestronglyMeasurable (fun x i => ?_)
      (l.congr_fun (fun x hx => (extend_cell g hx).symm) m)
    have a := extend_color g x i
    change ‖extend g (x+e i)‖ = _
    rw [a,LinearIsometry.norm_map]
  obtain ⟨f,sf₀,hf,ef⟩ := clifford_regularity gamma_clifford
    (real_bridge _ _ (zero_smooth ε)) (zero_skew ε) li (small_weak W)
  have sf : ContDiff ℝ ∞ f := real_bridge _ _ sf₀
  refine ⟨f,sf,?_,?_,?_⟩
  · intro x i
    have c1 : Continuous (fun x : Vec => f (x+e i)) :=
      sf.continuous.comp (continuous_id.add continuous_const)
    have c2 : Continuous (fun x : Vec => twist (axisWinding i) x (f x)) :=
      (twist_smooth (axisWinding i) (n:=⊤) sf).continuous
    have a := (Continuous.ae_eq_iff_eq volume c1 c2).mp (by
      have s := (measurePreserving_add_right volume (e i)).quasiMeasurePreserving.ae ef
      filter_upwards [s,ef] with x h k
      rw [← h,← k]
      exact extend_color g x i)
    exact congrFun a x
  · intro x
    rw [slash_symbol ε (sf.of_le two_le),← hf x]
    congr 1
  · filter_upwards [ae_restrict_of_ae ef,ae_restrict_mem m] with x h k
    rw [← h,extend_cell g k]

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.small_test
#print axioms XuGap.MagneticKernel.small_weak
#print axioms XuGap.MagneticKernel.cell_regularity
