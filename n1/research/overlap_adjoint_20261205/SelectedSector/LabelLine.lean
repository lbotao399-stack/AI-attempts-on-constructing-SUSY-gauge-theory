import SelectedSector.Independent
import XuGap.SpinPowers

/-! The scalar continuation determines equality of field-valued
expressions by algebraic duality, including those with unboundedly
many possible spin sectors and finite support for each input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {f g : ℂ → ℂ → V}

def PolynomialLabel (f : ℂ → ℂ → V) : Prop :=
  ∀ l : V →ₗ[ℂ] ℂ, OnLines (fun x y => l (f x y))

theorem fixed_label (v : V) : PolynomialLabel (fun _ _ => v) :=
  fun l => fixed_lines (l v)

theorem PolynomialLabel.apply (h : PolynomialLabel f) (L : V →ₗ[ℂ] U) :
    PolynomialLabel (fun x y => L (f x y)) :=
  fun l => h (l.comp L)

theorem PolynomialLabel.add (h : PolynomialLabel f) (k : PolynomialLabel g) :
    PolynomialLabel (fun x y => f x y + g x y) := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem PolynomialLabel.smul (h : PolynomialLabel f) {c : ℂ → ℂ → ℂ} (e : OnLines c) :
    PolynomialLabel (fun x y => c x y • f x y) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact e.mul (h l)

theorem PolynomialLabel.identify (h : PolynomialLabel f) (k : PolynomialLabel g)
    (e : ∀ z, f z (conj z) = g z (conj z)) (x y : ℂ) : f x y = g x y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  exact (h l).identify (k l) (fun z => congrArg l (e z)) x y

theorem finite_label {ι : Type} [Fintype ι] {a : ℂ → ℂ → ι → ℂ}
    (h : ∀ i, OnLines (fun x y => a x y i)) : PolynomialLabel a := by
  intro l
  have e : (fun x y => l (a x y)) =
      fun x y => ∑ i, a x y i * l (Pi.basisFun ℂ ι i) := by
    funext x y
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using
      (congrArg l ((Pi.basisFun ℂ ι).sum_repr (a x y))).symm
  rw [e]
  exact sum_lines (w:=fun i x y => a x y i * l (Pi.basisFun ℂ ι i)) Finset.univ
    (fun i => (h i).mul (fixed_lines _))

#print axioms XuGap.SelectedSector.PolynomialLabel
#print axioms XuGap.SelectedSector.fixed_label
#print axioms XuGap.SelectedSector.PolynomialLabel.apply
#print axioms XuGap.SelectedSector.PolynomialLabel.add
#print axioms XuGap.SelectedSector.PolynomialLabel.smul
#print axioms XuGap.SelectedSector.PolynomialLabel.identify
#print axioms XuGap.SelectedSector.finite_label
end XuGap.SelectedSector
