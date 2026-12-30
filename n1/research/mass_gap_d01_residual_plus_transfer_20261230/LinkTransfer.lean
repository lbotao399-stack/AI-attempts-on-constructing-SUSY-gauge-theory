import MassLift.BlockForm

/-! Change the subtraction at a link plane before moving the plane. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {i : ℕ} {μ : Fin 4} {δ : ℝ} {K L : ℕ → Word → ℂ}

theorem GoodForm.stable (h : GoodForm D i μ δ K)
    (e : ∀ w v, upperHalf D i μ δ w → upperHalf D i μ δ v →
      Tendsto (fun N => matrixWord D μ K N w v - matrixWord D μ L N w v) atTop (𝓝 0)) :
    GoodForm D i μ δ L := by
  intro n w hw c
  have he := form_error (A := fun N j k => matrixWord D μ K N (w j) (w k))
    (B := fun N j k => matrixWord D μ L N (w j) (w k))
    (fun j k => e _ _ (hw j) (hw k)) c
  exact (h n w hw c).stable he

def atPlane (D : Notes tr) (Z : ℕ → Word → ℂ) (μ : Fin 4) (N : ℕ) (w : Word) : ℂ :=
  Z N (w.map (shiftM (plane D μ)))

/-- The original link form may use different scalar subtractions.
On the lift, the subtracted form need only agree asymptotically on
each reflected pair with the stated ordered expansion. -/
def BeforeLink (D : Notes tr) (i : ℕ) (Z : ℕ → Word → ℂ) : Prop :=
  ∀ (μ : Fin 4) (δ : ℝ), 0 < δ →
    ∃ K e, GoodForm D i μ δ K ∧ BoundedForm D i μ δ K ∧ Reflects D i μ δ e ∧
      ∀ w v, upperHalf D i μ δ w → upperHalf D i μ δ v →
        Tendsto (fun N => matrixWord D μ (expandedKernel K e) N w v -
          matrixWord D μ (atPlane D Z μ) N w v) atTop (𝓝 0)

theorem BeforeLink.form {Z : ℕ → Word → ℂ} (h : BeforeLink D i Z) : LinkForm D i Z := by
  intro μ δ hd n w hw c
  obtain ⟨K,e,hK,b,he,g⟩ := h μ δ hd
  have hp : GoodForm D i μ δ (atPlane D Z μ) :=
    GoodForm.stable (L := atPlane D Z μ) (hK.expansion b he) g
  simpa only [form,matrixWord,atPlane] using hp n w hw c

def OriginalReflection (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, BoxControl D i ∧ ∃ Z, Lifted D i Z ∧ BeforeLink D i Z

theorem OriginalReflection.link (h : OriginalReflection D) : FixedReflection D := by
  filter_upwards [h] with i hi
  obtain ⟨b,Z,l,k⟩ := hi
  exact ⟨b,Z,l,k.form⟩

theorem OriginalReflection.positive (h : OriginalReflection D)
    (u : testLinear D.z) : ReflectionPositive D :=
  reflection_of_link h.link u

#print axioms MassLift.GoodForm.stable
#print axioms MassLift.atPlane
#print axioms MassLift.BeforeLink
#print axioms MassLift.BeforeLink.form
#print axioms MassLift.OriginalReflection
#print axioms MassLift.OriginalReflection.link
#print axioms MassLift.OriginalReflection.positive

end MassLift
end
