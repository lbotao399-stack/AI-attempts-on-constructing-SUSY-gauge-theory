import CellKernel
import SmoothKernel

/-! # The continuum mode space is the space of smooth twisted zero modes -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ContDiff Topology
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Set MeasureTheory Filter Module
open XuGap.NativePTransitions947
open XuGap.NativeGridCells947 (unitCell unitMeasure)

variable {s : Selection} {f : Vec → Fiber} {x : CellSpace}

theorem weak_cell (q : x ∈ continuumSpace s) : CellWeak s.ε x := by
  intro f h a
  have t := weak_kernel q h a
  rw [L2.inner_def] at t
  refine Eq.trans ?_ t
  change ∫ y in unitCell, ⟪x y,slashRead s.ε f y⟫_ℂ = _
  refine integral_congr_ae ?_
  filter_upwards [field_eval (dirac_smooth s.ε h).continuous] with y hy
  rw [hy,slash_physical]
  rfl

/-- Every continuum mode is a smooth twisted field in the kernel of the
covariant Dirac operator. -/
theorem kernel_smooth (q : x ∈ continuumSpace s) :
    ∃ f : Vec → Fiber, ∃ h : ContDiff ℝ ∞ f, periodicColor f ∧ harmonic s.ε f ∧
      x = physicalField h.continuous := by
  have l : IntegrableOn x unitCell volume := by
    haveI : IsProbabilityMeasure unitMeasure := XuGap.NativeGridCells947.unitMeasure_probability
    exact (Lp.memLp x).integrable (by norm_num)
  obtain ⟨f,h,p,z,a⟩ := cell_regularity (Lp.stronglyMeasurable x) l (weak_cell q)
  refine ⟨f,h,p,(slash_harmonic s.ε f).mpr z,Lp.ext ?_⟩
  have b : ∀ᵐ y ∂unitMeasure, x y = f y := a
  filter_upwards [b,field_eval h.continuous] with y u v
  rw [u,v]

/-- The weak and the smooth description of the continuum modes agree. -/
theorem kernel_identification : x ∈ continuumSpace s ↔
    ∃ f : Vec → Fiber, ∃ h : ContDiff ℝ ∞ f, periodicColor f ∧ harmonic s.ε f ∧
      x = physicalField h.continuous := by
  refine ⟨kernel_smooth,?_⟩
  rintro ⟨f,h,p,z,rfl⟩
  exact smooth_kernel s (h.of_le two_le) p z

/-- Restriction of a smooth zero mode to the cell. -/
def cellMode (ε : ℝ) : smoothKernel ε →ₗ[ℂ] CellSpace where
  toFun f := physicalField f.2.1.continuous
  map_add' f g := by
    apply Lp.ext
    filter_upwards [field_eval (f+g).2.1.continuous,field_eval f.2.1.continuous,
      field_eval g.2.1.continuous,Lp.coeFn_add (physicalField f.2.1.continuous)
        (physicalField g.2.1.continuous)] with y a b c d
    rw [a,d,Pi.add_apply,b,c]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [field_eval (c•f).2.1.continuous,field_eval f.2.1.continuous,
      Lp.coeFn_smul c (physicalField f.2.1.continuous)] with y a b d
    rw [a,RingHom.id_apply,d,Pi.smul_apply,b]
    rfl

theorem mode_injective (ε : ℝ) : Function.Injective (cellMode ε) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f h
  apply Subtype.ext
  refine cell_determines f.2.1.continuous f.2.2.1 ?_
  change ∀ᵐ y ∂unitMeasure, f.1 y = 0
  have a := Lp.coeFn_zero (E:=Fiber) (p:=2) (μ:=unitMeasure)
  rw [← h] at a
  filter_upwards [a,field_eval f.2.1.continuous] with y b c
  exact c.symm.trans b

theorem mode_range (s : Selection) : LinearMap.range (cellMode s.ε) = continuumSpace s := by
  ext x
  rw [kernel_identification]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2,rfl⟩
  · rintro ⟨f,h,p,z,rfl⟩
    exact ⟨⟨f,h,p,z⟩,rfl⟩

/-- The covariant Dirac operator has exactly four smooth twisted zero modes. -/
theorem smooth_four (s : Selection) :
    FiniteDimensional ℂ (smoothKernel s.ε) ∧ finrank ℂ (smoothKernel s.ε) = 4 := by
  let g : smoothKernel s.ε ≃ₗ[ℂ] continuumSpace s :=
    (LinearEquiv.ofInjective _ (mode_injective s.ε)).trans (LinearEquiv.ofEq _ _ (mode_range s))
  exact ⟨g.symm.finiteDimensional,g.finrank_eq.trans (continuum_four s).2⟩

/-- The limiting projection depends only on the size of the perturbation. -/
theorem limit_canonical {s t : Selection} (h : s.ε = t.ε) :
    limitingProjection s = limitingProjection t := by
  have a : continuumSpace s = continuumSpace t := by
    rw [← mode_range,← mode_range,h]
  have b (y : CellSpace) : limitingProjection t (limitingProjection s y) = limitingProjection s y := by
    have q : limitingProjection s y ∈ continuumSpace s := fixed_iff.mpr (limit_fixed s y)
    rw [a] at q
    exact fixed_iff.mp q
  have c (y : CellSpace) : limitingProjection s (limitingProjection t y) = limitingProjection t y := by
    have q : limitingProjection t y ∈ continuumSpace t := fixed_iff.mpr (limit_fixed t y)
    rw [← a] at q
    exact fixed_iff.mp q
  ext1 y
  refine ext_inner_right ℂ fun z => ?_
  rw [← b,limit_inner,limit_inner,c,← limit_inner]

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.kernel_smooth
#print axioms XuGap.MagneticKernel.kernel_identification
#print axioms XuGap.MagneticKernel.smooth_four
#print axioms XuGap.MagneticKernel.limit_canonical
