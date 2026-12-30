import OrderedMass.Family

/-! The complete uncontracted source polynomial, including its permutation signs. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
variable {Ω : Type*}

theorem family_div {f : ℝ → Ω → ℂ} (h : family f) (a : ℂ) :
    family fun t x => f t x / a := by
  simpa only [div_eq_mul_inv] using family_mul h (family_const fun _ => a⁻¹)

theorem ordered {N k : ℕ} (A : ℝ → Ω → Matrix (Fin N) (Fin N) ℂ)
    (row : Fin k → Fin N → ℂ)
    (h : ∀ i j, family fun t x => A t x i j) :
    family fun t x => orderedWord N k (A t x) row := by
  classical
  by_cases hN : N = 0
  · simp only [orderedWord, dif_pos hN]
    exact family_const _
  by_cases hk : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord, dif_neg hN, if_pos hk]
    apply family_div
    apply family_sum
    intro π _
    apply family_mul (family_const _)
    apply family_prod
    exact fun i _ => h _ _
  · simp only [orderedWord, dif_neg hN, if_neg hk]
    exact family_const _

variable {n : ℕ} [NeZero n]

theorem mass_entry (b : ℝ) (i j : Slot n) :
    family fun t (U : Config n) => massive U (t*b) i j := by
  simp only [massive, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
    show ∀ u v : ℂ, u-v=u+(-1)*v from fun u v => by ring]
  apply family_add
  · exact family_mul (family_mul family_coord (family_const _)) (family_const _)
  · exact family_mul (family_add (family_const _)
      (family_mul (family_const _) (family_mul family_coord (family_const _)))) (family_const _)

theorem kinetic (b : ℝ) (i j : Slot n) :
    family fun t (U : Config n) => majoranaMatrix U (t*b) i j := by
  simp only [majoranaMatrix, Matrix.mul_apply]
  apply family_sum
  intro l _
  exact family_mul (family_const _) (mass_entry b l j)

theorem field (b : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) :
    family fun t (U : Config n) => fieldWord U (t*b) k f :=
  ordered (fun t U => orderedMatrix (majoranaMatrix U (t*b)))
    (fun j i => f j ((slotOrder n).symm i)) fun _ _ => kinetic _ _ _

#print axioms OrderedMass.family_div
#print axioms OrderedMass.ordered
#print axioms OrderedMass.mass_entry
#print axioms OrderedMass.kinetic
#print axioms OrderedMass.field

end OrderedMass
end
