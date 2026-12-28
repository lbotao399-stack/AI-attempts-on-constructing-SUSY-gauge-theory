import XuGap.MotionFilter
import XuGap.RayGradient

/-!
# Linearity of the moving primitive before the momentum measurement
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {O V H : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {v : ℂ} {p q : H →L[ℂ] H} {b : ℝ}

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (G : RayGradient O H Z) (F : H →L[ℂ] H)

def RayGradient.measure : RayGradient O H Z where
  x := G.x
  y := G.y
  ex := G.ex
  ey := G.ey
  read j := F.toLinearMap.comp (G.read j)

theorem RayGradient.measure_word (j : ℕ) (t : ℝ) (z : Z) :
    (G.measure F).word j t z = F (G.word j t z) := by
  rw [word_apply,word_apply,map_smul]
  rfl

def RayGradient.measuredLimit {a : ℝ → H} {z : Z}
    (d : RayLimit b (fun j t => G.word j t z) a) :
    RayLimit b (fun j t => (G.measure F).word j t z) (fun t => F (a t)) := by
  simp only [G.measure_word]
  exact d.map F

theorem RayGradient.measure_realizes (D : MotionLimit O V v p q b)
    (hp : ∀ x, F (p x) = p (F x)) (hq : ∀ x, F (q x) = q (F x))
    {z : Z} (h : G.Realizes D z) :
    (G.measure F).Realizes (D.measure F hp hq) z := by
  intro j t
  obtain ⟨a,c,e,f,r⟩ := h j t
  exact ⟨a,c,e,f,congrArg (fun B => F.toLinearMap.comp B) r⟩

variable {N : ℝ → Z → ℝ → H} {g : ℝ → RayGradient O H Z}
    (B : ℝ → Z →ₗ[ℂ] H)
    (d : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ z : Z,
      RayLimit (Real.log E⁻¹) (fun j t => (g E).word j t z) (N E z))

def RayGradient.total (B : ℝ → Z →ₗ[ℂ] H)
    (d : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ z : Z,
      RayLimit (Real.log E⁻¹) (fun j t => (g E).word j t z) (N E z)) : Z →ₗ[ℂ] ℝ → H :=
  LinearMap.pi (fun E => if h : E ∈ Ioc (0:ℝ) 1 then
    B E + (g E).integrated (N E) (Real.log_nonneg (one_le_inv₀ h.1 |>.mpr h.2))
      (d E h.1 h.2) else 0)

theorem RayGradient.total_apply {E : ℝ} (he : 0 < E) (hu : E ≤ 1) (z : Z) :
    RayGradient.total B d z E = B E z + ∫ t in (0:ℝ)..Real.log E⁻¹, N E z t := by
  rw [RayGradient.total,LinearMap.pi_apply,dif_pos (show E ∈ Ioc (0:ℝ) 1 from ⟨he,hu⟩)]
  rfl

variable [CompleteSpace H]

theorem RayGradient.measure_total {E : ℝ} (he : 0 < E) (hu : E ≤ 1) (z : Z) :
    F (RayGradient.total B d z E) =
      F (B E z) + ∫ t in (0:ℝ)..Real.log E⁻¹, F (N E z t) := by
  rw [RayGradient.total_apply B d he hu,map_add,
    ← F.intervalIntegral_comp_comm ((d E he hu z).integrable
      (Real.log_nonneg ((one_le_inv₀ he).mpr hu)))]

#print axioms XuGap.RayGradient.measure_word
#print axioms XuGap.RayGradient.measure_realizes
#print axioms XuGap.RayGradient.total_apply
#print axioms XuGap.RayGradient.measure_total

end XuGap
