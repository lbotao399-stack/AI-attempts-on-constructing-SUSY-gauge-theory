import TargetReconstruction.Current.TensorVar

/-!
# The two halves of the variation tensor after a right angle
-/

namespace TargetReconstruction.Current.Tensor
open Matrix Complex Paper Cone Cone.Turn Rotation.Split
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open Words Variation
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
    {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y : ℂ}

variable (F : Basis)

/-- Rotating the weighted current leaves only the normal sign outside the spin sum. -/
lemma currentRot (t : TargetLabels o o' j) (z y : ℂ) (i : Fin 4) (α : Fin 2) :
    o.rot F.g (wt (F.π i) • J j z y α (F.π i)) =
    (F.s i : ℂ) • ∑ a, (F.g.1⁻¹).val α a • (wt i • J j z y a i) := by
  have h := congrArg (fun v : V => (F.s i : ℂ) • v) (normal F t z y α i)
  rcases F.signs i with e|e <;>
    simpa only [e,ofReal_neg,ofReal_one,one_mul,neg_one_mul,neg_smul,one_smul,neg_neg,
      map_smul,Finset.smul_sum,smul_smul,mul_comm] using h.symm

lemma conjugateWeight (i : Fin 4) (v : V) :
    o.star (wt i • (v : V)) = (-(timeSign i : ℂ)) • (wt i • o.star v) := by
  simp only [map_smulₛₗ,smul_smul]
  unfold timeSign wt
  split_ifs <;> simp

/-- Time reflection and conjugation cancel in the weighted adjoint current. -/
lemma currentStar (E : RightAngles o G) (t : TargetLabels o o' j) (z y : ℂ)
    (i : Fin 4) (α : Fin 2) :
    Same G (o.rot F.g (wt (F.π i) • o.star (J j z y α (F.π i))))
      ((F.s i : ℂ) • ∑ b, (F.g.2⁻¹).val α b • (wt i • o.star (J j z y b i))) := by
  have h := starRot F E (wt (F.π i) • J j z y α (F.π i))
  have r := currentRot (reflected F) t z y i α
  change o.rot (reflected F).g (wt (F.π i) • J j z y α (F.π i)) =
    ((reflected F).s i : ℂ) • ∑ b, ((bar F.g.2)⁻¹).val α b • (wt i • J j z y b i) at r
  rw [conjugateWeight,map_smul,r,map_smulₛₗ o.star,map_sum] at h
  have e (b : Fin 2) : o.star (((bar F.g.2)⁻¹).val α b • (wt i • J j z y b i)) =
      (-(timeSign i : ℂ)) • ((F.g.2⁻¹).val α b • (wt i • o.star (J j z y b i))) := by
    rw [map_smulₛₗ,barInv,conjugateWeight,smul_comm]
  simp only [e,← Finset.smul_sum,conj_ofReal] at h
  have sign (a : Fin 4) : (-(timeSign a : ℂ)) * (-(timeSign a : ℂ)) = 1 := by
    unfold timeSign
    split <;> simp
  have coeff : (-(timeSign (F.π i) : ℂ)) * (((reflected F).s i : ℂ) * (-(timeSign i : ℂ))) =
      (F.s i : ℂ) := by
    change _ * ((↑(timeSign i * F.s i * timeSign (F.π i)) : ℂ) * _) = _
    rw [ofReal_mul,ofReal_mul]
    linear_combination (F.s i : ℂ) * (timeSign i : ℂ)^2 * sign (F.π i) + (F.s i : ℂ) * sign i
  have hs := scale h (-(timeSign (F.π i) : ℂ))
  rw [smul_smul,sign,one_smul,smul_smul ((reflected F).s i : ℂ),smul_smul,coeff] at hs
  exact hs

lemma addSame {a b c e : V} (h : Same G a b) (k : Same G c e) :
    Same G (a + c) (b + e) := by
  apply same_iff.mpr
  intro n i u x hx
  rw [MultilinearMap.map_update_add,MultilinearMap.map_update_add,eqSlot h hx,eqSlot k hx]

def pair (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → Module.End ℂ V)
    (z y : ℂ) (i : Fin 4) (a b : Fin 2) :=
  o.adjointVariation (δ b) (wt i • J j z y a i) +
    δ a (wt i • o.star (J j z y b i))

/-- Both halves of the variation acquire the same two spin matrices. -/
lemma pairRot (E : RightAngles o G) (t : TargetLabels o o' j) (hd : Derives G d)
    (f : ∀ α, Flows o G d (J j z y α) (δ α)) (i : Fin 4) (α β : Fin 2) :
    Same G (o.rot F.g (pair o j δ z y (F.π i) α β))
      ((F.s i : ℂ) • ∑ a, ∑ b, ((F.g.1⁻¹).val α a * (F.g.2⁻¹).val β b) • pair o j δ z y i a b) := by
  have h := adjVariation F E t hd f β (wt (F.π i) • J j z y α (F.π i))
  rw [currentRot F t] at h
  simp only [map_smul,map_sum,Finset.smul_sum] at h
  rw [Finset.sum_comm] at h
  have l := variation F E t f α (wt (F.π i) • o.star (J j z y β (F.π i)))
  have r := l.trans (sumSame fun a => scale ((currentStar F E t z y i β).var
    (varNode V o G d _ _ E hd (f a)).1) _)
  unfold pair
  rw [map_add]
  simpa only [map_smul,map_sum,Finset.smul_sum,smul_add,Finset.sum_add_distrib,
    smul_smul,mul_assoc,mul_comm,mul_left_comm] using addSame h r

end
end TargetReconstruction.Current.Tensor
