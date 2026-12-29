import KernelIdentification

/-! # The statements of MagneticRegular, reached by the second proof

The statements of `check_section` and `check_twice` are those of
`fixed_iff_section` and `smooth_improvement` in RegularKernel, written with
definitions of MagneticGrid and MagneticLimit only. -/
noncomputable section
namespace XuGap.MagneticKernel
open XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff
open Set MeasureTheory Filter
open XuGap.NativePTransitions947
open XuGap.NativeGridCells947 (unitMeasure)

variable {s : Selection} {f g : Vec → Fiber}

theorem field_determines (hf : Continuous f) (hg : Continuous g) (p : periodicColor f)
    (q : periodicColor g) (h : physicalField hf = physicalField hg) : f = g := by
  have a : ∀ᵐ x ∂unitMeasure, f x - g x = 0 := by
    have u := field_eval hf
    rw [h] at u
    filter_upwards [u,field_eval hg] with x b c
    rw [← b,c,sub_self]
  have t : periodicColor (fun x => f x - g x) := fun x i => by
    simp only [p x i,q x i,map_sub]
  have z := cell_determines (hf.sub hg) t a
  funext x
  exact sub_eq_zero.mp (congrFun z x)

theorem check_section (s : Selection) (X : CellSpace) :
    X ∈ continuumSpace s ↔
      ∃! f : Vec → Fiber, ∃ h : ContDiff ℝ ∞ f,
        periodicColor f ∧ harmonic s.ε f ∧ physicalField h.continuous = X := by
  constructor
  · intro q
    obtain ⟨f,h,p,z,e⟩ := kernel_smooth q
    refine ⟨f,⟨h,p,z,e.symm⟩,?_⟩
    rintro g ⟨h',p',_,e'⟩
    exact field_determines h'.continuous h.continuous p' p (e'.trans e)
  · rintro ⟨f,⟨h,p,z,rfl⟩,_⟩
    exact smooth_kernel s (h.of_le two_le) p z

theorem check_twice (s : Selection) (a : ContDiff ℝ 2 f)
    (p : periodicColor f) (q : harmonic s.ε f) : ContDiff ℝ ∞ f := by
  obtain ⟨g,h,p',_,e⟩ := kernel_smooth (smooth_kernel s a p q)
  rwa [field_determines a.continuous h.continuous p p' e]

end XuGap.MagneticKernel
end
#print axioms XuGap.MagneticKernel.check_section
#print axioms XuGap.MagneticKernel.check_twice
