import ChargeLimit.WhitneyRange

/-! A finite rectangular grid with reflecting ends and arbitrary strictly positive reversible weights. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp

variable {I Ω : Type} [Fintype I] [Fintype Ω]

structure Grid (I Ω : Type) where
  step : I → Equiv.Perm Ω
  live : I → Ω → Prop
  commute : ∀ i j x, step i (step j x) = step j (step i x)
  transverse : ∀ {i j}, i ≠ j → ∀ x, live i (step j x) ↔ live i x

namespace Grid
variable (G : Grid I Ω) {i j : I} {x y : Ω} {f g u : Ω → ℝ}

def D (i : I) (f : Ω → ℝ) (x : Ω) :=
  if G.live i x then f (G.step i x) - f x else 0

def part (a : I → Ω → ℝ) (j : I) (f : Ω → ℝ) (x : Ω) :=
  G.D j f ((G.step j).symm x) - a j x * G.D j f x

def generator (a : I → Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f := fun x => ∑ j, G.part a j f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [part,D,Pi.add_apply]
    split_ifs <;> ring
  map_smul' s f := by
    funext x
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [part,D,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring

def Connected := ∀ f : Ω → ℝ, (∀ i x, G.D i f x = 0) → ∃ b : ℝ, ∀ x, f x = b

structure Rates (w : Ω → ℝ) (a : I → Ω → ℝ) : Prop where
  weight : ∀ x, 0 < w x
  pos : ∀ i x, 0 < a i x
  balance : ∀ {i x}, G.live i x → w x * a i x = w (G.step i x)

end Grid

end ChargeLimit.Brascamp
