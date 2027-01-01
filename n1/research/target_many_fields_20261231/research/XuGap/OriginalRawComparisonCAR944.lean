import XuGap.MagneticFock947

/-! Literal RAW canonical comparison modes (original Rotation §4),
not the complementary particle/hole-centered evaluation. Actual CAR
for equal modes has unit contact; distinct full signed coordinates
may only change sign. -/
namespace XuGap.MagneticFock947
noncomputable section
variable {n:ℕ}
abbrev RawComparisonOp (n:ℕ):Type:=Fock n→ₗ[ℂ]Fock n

def originalRawComparisonLetter944 (i:Fin n) (b:Bool):RawComparisonOp n:=
  if b then createLinear i else annihilateLinear i

theorem originalRawCreateSquare944 (i:Fin n):createLinear i*createLinear i=0:=by
  apply LinearMap.ext
  intro f
  exact create_sq_zero i f

theorem originalRawEraseSquare944 (i:Fin n):annihilateLinear i*annihilateLinear i=0:=by
  apply LinearMap.ext
  intro f
  exact annihilate_sq_zero i f

theorem originalRawCreateTriple944 (i:Fin n):
    createLinear i*annihilateLinear i*createLinear i=createLinear i:=by
  have h:=mode_car_linear i i
  simp only [if_true] at h
  have h1:annihilateLinear i*createLinear i=1-createLinear i*annihilateLinear i:=eq_sub_of_add_eq h
  rw [mul_assoc,h1,mul_sub,mul_one,←mul_assoc,originalRawCreateSquare944,zero_mul,sub_zero]

theorem originalRawEraseTriple944 (i:Fin n):
    annihilateLinear i*createLinear i*annihilateLinear i=annihilateLinear i:=by
  have h:=mode_car_linear i i
  simp only [if_true] at h
  have h1:createLinear i*annihilateLinear i=1-annihilateLinear i*createLinear i:=eq_sub_of_add_eq (by rw [add_comm];exact h)
  rw [mul_assoc,h1,mul_sub,mul_one,←mul_assoc,originalRawEraseSquare944,zero_mul,sub_zero]

theorem originalRawComparisonDistinct944 (i j:Fin n) (h:i≠j) (a b:Bool):
    originalRawComparisonLetter944 i a*originalRawComparisonLetter944 j b=
      -(originalRawComparisonLetter944 j b*originalRawComparisonLetter944 i a):=by
  cases a <;> cases b <;> simp only [originalRawComparisonLetter944,Bool.false_eq_true,if_false,if_true]
  all_goals apply LinearMap.ext; intro f
  · exact distinct_annihilate_car i j h f
  · change annihilate i (create j f) = -create j (annihilate i f)
    rw [distinct_mixed_car j i h.symm f,neg_neg]
  · exact distinct_mixed_car i j h f
  · exact distinct_create_car i j h f

#print axioms originalRawCreateSquare944
#print axioms originalRawEraseSquare944
#print axioms originalRawCreateTriple944
#print axioms originalRawEraseTriple944
#print axioms originalRawComparisonDistinct944
end
end XuGap.MagneticFock947
