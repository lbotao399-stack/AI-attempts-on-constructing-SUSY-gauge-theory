import XuGap.PlusCompression

/-!
# An actual orthonormal basis of the four zero modes

The basis need not have a prescribed quaternionic ordering.
Only the orthogonal projection will enter the final expression.
-/

noncomputable section
open Matrix Module
open scoped InnerProductSpace
namespace XuGap

abbrev FourModes := Fin 2 ⊕ Fin 2

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

structure modeFrame (D : CBlock (FullSlot n)) (E : Matrix (FullSlot n) FourModes ℂ) : Prop where
  gram : Eᴴ * E = 1
  modes : ∀ j, D *ᵥ (fun i => E i j) = 0
  span : ∀ v, D *ᵥ v = 0 → ∃ w, E *ᵥ w = v

theorem modeFrame_exists (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) :
    ∃ E, modeFrame D E := by
  let e := (EuclideanSpace.equiv (FullSlot n) ℂ).toLinearEquiv
  let V := (LinearMap.ker D.mulVecLin).map e.symm.toLinearMap
  have hv : finrank ℂ V = 4 := (e.symm.finrank_map_eq _).trans hd
  have he : Fintype.card (Fin (finrank ℂ V)) = Fintype.card FourModes := by
    simp [hv,FourModes]
  let o := (stdOrthonormalBasis ℂ V).reindex (Fintype.equivOfCardEq he)
  let E : Matrix (FullSlot n) FourModes ℂ := Matrix.of (fun i j => (o j).val i)
  refine ⟨E,?_,?_,?_⟩
  · ext i j
    have h := (orthonormal_iff_ite.mp o.orthonormal) i j
    change ⟪(o i).val,(o j).val⟫_ℂ = _ at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [Matrix.one_apply, mul_apply]
    exact h
  · intro j
    obtain ⟨v,hv',he'⟩ := (o j).property
    have ha : v = e (o j).val := by rw [← he']; exact (e.apply_symm_apply v).symm
    change D *ᵥ (e (o j).val) = 0
    rw [← ha]
    exact hv'
  · intro v h
    let z : V := ⟨e.symm v, ⟨v,h,rfl⟩⟩
    refine ⟨fun j => o.repr z j, ?_⟩
    have hu := congrArg (fun w : V => e w.val) (o.sum_repr z)
    change e (↑(∑ j, o.repr z j • o j)) = e (e.symm v) at hu
    rw [Submodule.coe_sum, map_sum,e.apply_symm_apply] at hu
    refine Eq.trans ?_ hu
    funext i
    simp only [mulVec,dotProduct,Finset.sum_apply,Submodule.coe_smul_of_tower,
      map_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end XuGap

#print axioms XuGap.modeFrame_exists
