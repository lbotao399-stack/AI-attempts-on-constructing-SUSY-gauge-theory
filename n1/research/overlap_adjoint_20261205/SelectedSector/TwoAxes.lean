import SelectedSector.Tangent

/-! Use two integer lines, with the source multiplied by 1 and by
-i. The complex inner product is linear in its second argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

theorem integer_norm (x y : H) (n : ℤ) :
    ‖(n:ℂ) • x + y‖^2 = (n:ℝ)^2 * ‖x‖^2 + 2 * n * (⟪x,y⟫_ℂ).re + ‖y‖^2 := by
  rw [norm_add_sq (𝕜:=ℂ),inner_smul_left,norm_smul,mul_pow,Complex.norm_intCast,sq_abs]
  simp [Complex.mul_re,mul_assoc]

def Axis (μ : Measure Λ) (x : H) (u : ∀ l, K l) (y : H) (v : ∀ l, K l) : Prop :=
  ∀ n : ℤ, PositiveRead μ (fun l => ‖(n:ℂ) • u l + v l‖^2) (‖(n:ℂ) • x + y‖^2)

variable {x y : H} {u v : ∀ l, K l}

theorem Axis.real (a : Read μ x u x u) (h : Axis μ x u y v) :
    Integrable (fun l => (⟪u l,v l⟫_ℂ).re) μ ∧
      (∫ l, (⟪u l,v l⟫_ℂ).re ∂μ) = (⟪x,y⟫_ℂ).re := by
  apply tangent (B:=‖y‖^2) (b:=fun l => ‖v l‖^2) a.norm_sq.1 a.norm_sq.2
  intro n
  simpa only [integer_norm] using (h n).bound (Eventually.of_forall fun _ => sq_nonneg _)
    (sq_nonneg _)

def TwoAxes (μ : Measure Λ) (x : H) (u : ∀ l, K l) (y : H) (v : ∀ l, K l) : Prop :=
  Axis μ x u y v ∧ Axis μ x u (-Complex.I • y) (fun l => -Complex.I • v l)

theorem TwoAxes.read (a : Read μ x u x u) (h : TwoAxes μ x u y v) :
    Read μ x u y v := by
  obtain ⟨hr,her⟩ := h.1.real a
  have hi : Integrable (fun l => (⟪u l,v l⟫_ℂ).im) μ ∧
      (∫ l, (⟪u l,v l⟫_ℂ).im ∂μ) = (⟪x,y⟫_ℂ).im := by
    simpa [inner_smul_right,Complex.mul_re] using h.2.real a
  have hu : Integrable (fun l => ⟪u l,v l⟫_ℂ) μ :=
    Integrable.re_im_iff.mp ⟨hr,hi.1⟩
  refine ⟨hu,Complex.ext ?_ ?_⟩
  · exact (integral_re hu).symm.trans her
  · exact (integral_im hu).symm.trans hi.2

#print axioms XuGap.SelectedSector.integer_norm
#print axioms XuGap.SelectedSector.Axis
#print axioms XuGap.SelectedSector.Axis.real
#print axioms XuGap.SelectedSector.TwoAxes
#print axioms XuGap.SelectedSector.TwoAxes.read
end XuGap.SelectedSector
