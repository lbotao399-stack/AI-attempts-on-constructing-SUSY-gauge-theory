import XuGap.FockForm

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Particle and hole operators on the field-dual presentation

In the coefficient chart X is right insertion on the argument,
and Y is right contraction. Both operator columns are linear in
their test rows. Their adjunction conjugates the row.
-/

abbrev Mode (I : Type) := Module.End ℂ (Ket I)
abbrev Column (I : Type) := Test I →ₗ[ℂ] Mode I

variable {I : Type}

def pull : Acting I →ₗ[ℂ] Mode I where
  toFun T := T.dualMap
  map_add' S T := by
    apply LinearMap.ext
    intro W
    apply LinearMap.ext
    intro a
    exact W.map_add (S a) (T a)
  map_smul' c T := by
    apply LinearMap.ext
    intro W
    apply LinearMap.ext
    intro a
    exact W.map_smul c (T a)

theorem pull_apply (T : Acting I) (W : Ket I) (a : Bra I) : pull T W a = W (T a) := rfl

variable {n : ℕ}

def slotX (n : ℕ) : Column (Slot n) :=
  (-Complex.I) • pull.comp (centered charge)

def slotY (n : ℕ) : Column (Slot n) :=
  Complex.I • pull.comp remove

theorem slotX_apply (f : Test (Slot n)) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    slotX n f W a = -Complex.I * W (centered charge f a) := rfl

theorem slotY_apply (f : Test (Slot n)) (W : Ket (Slot n)) (a : Bra (Slot n)) :
    slotY n f W a = Complex.I * W (remove f a) := rfl

variable [NeZero n]

theorem chart_slotX (f : Test (Slot n)) (W : Ket (Slot n)) :
    chart n (slotX n f W) = (chart n W).comp (raw f) := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply,chart_apply,chart_apply,twisted_raw auxiliary_shear,
    map_smul,smul_eq_mul,slotX_apply]

theorem chart_slotY (f : Test (Slot n)) (W : Ket (Slot n)) :
    chart n (slotY n f W) = (chart n W).comp (remove f) := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply,chart_apply,chart_apply,slotY_apply,twisted,
    LinearMap.comp_apply,LinearMap.comp_apply,auxiliary_shear.contract,tilt_remove,
    map_smul,smul_eq_mul]

theorem slotX_adjoint (f : Test (Slot n)) (F G : Ket (Slot n)) :
    fockForm (slotX n f F) G = fockForm F (slotY n (conjugated f) G) := by
  rw [fock_coefficients,fock_coefficients,chart_slotX,chart_slotY,adjoint_row physical_all]

theorem slotY_adjoint (f : Test (Slot n)) (F G : Ket (Slot n)) :
    fockForm (slotY n f F) G = fockForm F (slotX n (conjugated f) G) := by
  rw [fock_coefficients,fock_coefficients,chart_slotY,chart_slotX,reverse_adjoint physical_all]

#print axioms XuGap.OriginalMeasure.Occupied.pull_apply
#print axioms XuGap.OriginalMeasure.Occupied.slotX_apply
#print axioms XuGap.OriginalMeasure.Occupied.slotY_apply
#print axioms XuGap.OriginalMeasure.Occupied.chart_slotX
#print axioms XuGap.OriginalMeasure.Occupied.chart_slotY
#print axioms XuGap.OriginalMeasure.Occupied.slotX_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.slotY_adjoint

end XuGap.OriginalMeasure.Occupied
