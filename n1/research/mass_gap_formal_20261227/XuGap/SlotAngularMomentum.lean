import XuGap.SpinLadder

/-!
# Spectrum of the angular momentum square within one tensor copy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {m n : ℕ} {u d a : WeylPair}

def angularSquare {V : Type} [AddCommGroup V] [Module ℂ V]
    (Z E F : Module.End ℂ V) : Module.End ℂ V :=
  Z * Z + (1/2:ℂ) • (E * F + F * E)

theorem slotRaise_lower (x : BiSpin m n) (i : Fin (m+1)) (j : Fin (n+1)) :
    slotRaise m n (slotLower m n x) (i,j) =
      ((m:ℂ)-i.val) * (i.val+1:ℂ) * x (i,j) := by
  change ((m:ℂ)-i.val) * (↑(stepHigher i).val * x (stepLower (stepHigher i),j)) = _
  by_cases h : i.val = m
  · simp [h]
  have a : (stepHigher i).val = i.val+1 := by simp [stepHigher,min_eq_left (by omega : i.val+1 ≤ m)]
  have b : stepLower (stepHigher i) = i := Fin.ext (by simp [stepLower,a])
  rw [b,a,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem slotLower_raise (x : BiSpin m n) (i : Fin (m+1)) (j : Fin (n+1)) :
    slotLower m n (slotRaise m n x) (i,j) =
      (i.val:ℂ) * ((m:ℂ)-i.val+1) * x (i,j) := by
  change (i.val:ℂ) * (((m:ℂ)-(stepLower i).val) * x (stepHigher (stepLower i),j)) = _
  by_cases h : i.val = 0
  · simp [h]
  have b : stepHigher (stepLower i) = i := Fin.ext (by
    simp only [stepHigher,stepLower]
    omega)
  rw [b,show (stepLower i).val = i.val - 1 from rfl,Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem slotAngularSquare (x : BiSpin m n) :
    angularSquare (slotCartan m n) (slotRaise m n) (slotLower m n) x =
      spinCasimir m • x := by
  ext ⟨i,j⟩
  simp only [angularSquare,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,slotRaise_lower,slotLower_raise]
  simp only [slotCartan,LinearMap.coe_mk,AddHom.coe_mk,spinLevel,spinCasimir]
  ring

#print axioms XuGap.slotRaise_lower
#print axioms XuGap.slotLower_raise
#print axioms XuGap.slotAngularSquare

end XuGap
