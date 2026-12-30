import MassLift.LinkTransfer
import MassLift.Centered

/-! At the coordinate plane one may pass exactly to mean subtraction. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {i : ℕ} {μ : Fin 4} {δ : ℝ}

def readings (D : Notes tr) (i N : ℕ) (w : Word) : ℂ := wordVal D.R D.z i N w

theorem BoxControl.bound (b : BoxControl D i) {w : Word}
    (hd : 0 < δ) (hin : Inside tr i δ w) (hs : w.Pairwise (Sep δ)) :
    LateBound (fun N => wordVal D.R D.z i N w) := by
  obtain ⟨B,r,-,h⟩ := b (w.map Prod.fst) δ hd
  exact ⟨B * amount r w,h.mono fun _ hn => hn w rfl hin hs⟩

theorem BoxControl.form (b : BoxControl D i) (hd : 0 < δ) :
    BoundedForm D i μ δ (readings D i) := by
  intro w v hw hv
  obtain ⟨hin,hs⟩ := joined_half hd hw hv
  exact b.bound hd hin hs

def centerDiff (D : Notes tr) (i N : ℕ) (p : Mark) : ℂ :=
  wordVal D.R D.z i N [p]

theorem center_expanded (D : Notes tr) (i : ℕ) :
    readings D.mean i = expandedKernel (readings D i) (centerDiff D i) := by
  funext N w
  exact wordVal_expanded D.R D.z (mean D.R) i N w (centerDiff D i N)
    (fun hv p => untie D i N hv p.1 p.2)

theorem reflect_center (b : ∀ᶠ i in atTop, BoxControl D i)
    (p : ReflectionPositive D) :
    ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → Reflects D i μ δ (centerDiff D i) := by
  filter_upwards [b,mean_reflection_of_positive p] with i hi hi' μ δ hd a ha
  refine ⟨hi.bound hd ha.2.1 ha.2.2.2,?_⟩
  exact hi' a.1 (ha.1 a (List.mem_singleton_self _)) μ δ a.2 hd ha.2.1
    (ha.2.2.1 a (List.mem_singleton_self _))

/-- Exact mean values can move with the cutoff. No convergence of
those one-point values and no nonzero-denominator premise is used. -/
theorem reflection_mean (b : ∀ᶠ i in atTop, BoxControl D i) (p : ReflectionPositive D) :
    ReflectionPositive D.mean := by
  filter_upwards [p,b,reflect_center b p] with i hi bi e μ δ hd
  have h : GoodForm D i μ δ (readings D i) := hi μ δ hd
  have a := h.expansion (bi.form hd) (e μ δ hd)
  rw [← center_expanded] at a
  exact a

#print axioms MassLift.readings
#print axioms MassLift.BoxControl.bound
#print axioms MassLift.BoxControl.form
#print axioms MassLift.centerDiff
#print axioms MassLift.center_expanded
#print axioms MassLift.reflect_center
#print axioms MassLift.reflection_mean

end MassLift
end
