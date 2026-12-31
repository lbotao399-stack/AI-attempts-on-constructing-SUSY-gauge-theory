import ChargeLimit.EquationIBP

/-! Coefficientwise integration in a finite Grassmann algebra. This uses
no norm or topology on the exterior algebra. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

def sumHaar (f : GaugeField N → V) : V :=
  ∑ i, (∫ U, (finBasis ℂ V).coord i (f U) ∂gaugeMeasure N) • finBasis ℂ V i

theorem coeff {f : GaugeField N → V} (hf : Tame f) (φ : V →ₗ[ℂ] ℂ) :
    φ (sumHaar f) = ∫ U, φ (f U) ∂gaugeMeasure N := by
  have h (i) := (integrable_coeff hf ((finBasis ℂ V).coord i)).mul_const
    (φ (finBasis ℂ V i))
  rw [sumHaar,map_sum]
  conv_rhs => arg 2; ext U; rw [Tame.expand f φ U]
  simp only [map_smul,smul_eq_mul]
  rw [integral_finsetSum _ fun i _ => h i]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm

theorem test_ext {v w : V} (h : ∀ φ : V →ₗ[ℂ] ℂ, φ v = φ w) : v = w :=
  (finBasis ℂ V).ext_elem fun i => h ((finBasis ℂ V).coord i)

lemma map {f : GaugeField N → V} (hf : Tame f) (L : V →ₗ[ℂ] W) :
    sumHaar (fun U => L (f U)) = L (sumHaar f) := by
  refine test_ext fun φ => ?_
  rw [coeff (hf.map L)]
  exact (coeff hf (φ ∘ₗ L)).symm

lemma add {f g : GaugeField N → V} (hf : Tame f) (hg : Tame g) :
    sumHaar (fun U => f U + g U) = sumHaar f + sumHaar g := by
  refine test_ext fun φ => ?_
  rw [coeff (hf.add hg),map_add,coeff hf,coeff hg]
  simp only [map_add]
  exact integral_add (integrable_coeff hf φ) (integrable_coeff hg φ)

omit [Module.Finite ℂ V] in
lemma compose {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → V} {g : Y → X} (h : Tame f) (hg : Measurable g) :
    Tame (fun x => f (g x)) := by
  intro φ
  obtain ⟨m,C,hC⟩ := h φ
  exact ⟨m.comp hg,C,fun x => hC _⟩

end ChargeLimit.Push
