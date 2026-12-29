import StressClaim
import CurrentSum
import CurlBoundary

/-!
# The sum of opposite variations detects the stress commutator
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

def action (A : Module.End ℂ T.U.smooth) :
    Module.End ℂ (Module.End ℂ T.U.smooth) where
  toFun X := X * A - A * X
  map_add' X Y := by
    simp only [add_mul, mul_add]; abel
  map_smul' c X := by simp only [smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]

def smear (T : Theory) (f : Test) : T.L →ₗ[ℂ] Module.End ℂ T.U.smooth where
  toFun V := T.field V f
  map_add' V W := by rw [map_add];rfl
  map_smul' c V := by rw [map_smul];rfl

theorem variation_density (s : Seed T) {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h)
    (m : 2*ρ + τ < r) (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    let A := action (T.field V h)
    A (T.field (T.δb b (T.J 0 a)) f) + A (T.field (T.δ a (T.Jb 0 b)) f) =
    (-2*(T.a : ℂ)) • ∑ ν, pauli ν a b • A (T.field (T.momentumDensity ν) f) := by
  let A := action (T.field V h)
  let L := A.comp (smear T f)
  have z (ν) : L (T.C3 0 ν) = 0 :=
    sub_eq_zero.mpr (curl_commutes s V d m uf ν)
  have eq := congrArg L (current_frame s a b)
  simp only [map_add, map_smul, map_sum, z, smul_zero, Finset.sum_const_zero, add_zero] at eq
  exact eq

#print axioms LocalStress.action
#print axioms LocalStress.smear
#print axioms LocalStress.variation_density
end LocalStress
