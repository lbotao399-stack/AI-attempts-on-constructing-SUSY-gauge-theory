import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Integrated Gram readings for sections in possibly different Hilbert spaces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

def Read (μ : Measure Λ) (x : H) (u : ∀ l, K l) (y : H) (v : ∀ l, K l) : Prop :=
  Integrable (fun l => ⟪u l,v l⟫_ℂ) μ ∧ (∫ l, ⟪u l,v l⟫_ℂ ∂μ) = ⟪x,y⟫_ℂ

variable {x y z : H} {u v w : ∀ l, K l}

theorem Read.sub_right (h : Read μ x u y v) (k : Read μ x u z w) :
    Read μ x u (y-z) (fun l => v l - w l) := by
  simp only [Read,inner_sub_right]
  exact ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

theorem Read.sub_left (h : Read μ y v x u) (k : Read μ z w x u) :
    Read μ (y-z) (fun l => v l - w l) x u := by
  simp only [Read,inner_sub_left]
  exact ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

theorem Read.norm_sq (h : Read μ x u x u) :
    Integrable (fun l => ‖u l‖^2) μ ∧ (∫ l, ‖u l‖^2 ∂μ) = ‖x‖^2 := by
  have hh := integral_re h.1
  rw [h.2] at hh
  simpa only [inner_self_eq_norm_sq] using And.intro h.1.re hh

variable {I : Type} {b : I → H} {B : ∀ l, I → K l}

theorem Read.sum_right (h : ∀ i, Read μ x u (b i) (fun l => B l i))
    (s : Finset I) (c : I → ℂ) :
    Read μ x u (∑ i ∈ s, c i • b i) (fun l => ∑ i ∈ s, c i • B l i) := by
  simp only [Read,inner_sum,inner_smul_right]
  have hi (i : I) (_ : i ∈ s) := (h i).1.const_mul (c i)
  exact ⟨integrable_finset_sum s hi, by
    rw [integral_finset_sum _ hi]
    simp_rw [integral_const_mul,fun i => (h i).2]⟩

theorem Read.sum_left (h : ∀ i, Read μ (b i) (fun l => B l i) x u)
    (s : Finset I) (c : I → ℂ) :
    Read μ (∑ i ∈ s, c i • b i) (fun l => ∑ i ∈ s, c i • B l i) x u := by
  simp only [Read,sum_inner,inner_smul_left]
  have hi (i : I) (_ : i ∈ s) := (h i).1.const_mul (conj (c i))
  exact ⟨integrable_finset_sum s hi, by
    rw [integral_finset_sum _ hi]
    simp_rw [integral_const_mul,fun i => (h i).2]⟩

theorem Read.sum_sq (h : ∀ i j, Read μ (b i) (fun l => B l i) (b j) (fun l => B l j))
    (s : Finset I) (c : I → ℂ) :
    Integrable (fun l => ‖∑ i ∈ s, c i • B l i‖^2) μ ∧
      (∫ l, ‖∑ i ∈ s, c i • B l i‖^2 ∂μ) = ‖∑ i ∈ s, c i • b i‖^2 :=
  (Read.sum_left (b:=b) (B:=B) (fun i => Read.sum_right (b:=b) (B:=B) (h i) s c) s c).norm_sq

#print axioms XuGap.SelectedSector.Read
#print axioms XuGap.SelectedSector.Read.sub_right
#print axioms XuGap.SelectedSector.Read.sub_left
#print axioms XuGap.SelectedSector.Read.norm_sq
#print axioms XuGap.SelectedSector.Read.sum_right
#print axioms XuGap.SelectedSector.Read.sum_left
#print axioms XuGap.SelectedSector.Read.sum_sq
end XuGap.SelectedSector
