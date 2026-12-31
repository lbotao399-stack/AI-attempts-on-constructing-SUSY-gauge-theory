import SectorGap.JetRows

/-!
# The two spacetime actions as signed relabelings

Their different product rules do not enter the single-letter test.
Both spin rotation and the signs count the axes of the original
derivative string.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry Recon.Quarter
open XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.LocalOrder.Jets

def axis (e : Axes) (μ : Fin 4) (M : SpinMatrix) : Factor → Raw
  | (.curv ds ρ σ,a) => sign μ (ρ :: σ :: ds) • letter (.curv (ds.map e) (e ρ) (e σ),a)
  | (.gluino ds α,a) => sign μ ds • spinLine M (ds.map e) α a

theorem axis_extent (e : Axes) (μ : Fin 4) (M : SpinMatrix) (p : Factor) :
    axis e μ M p ∈ extent [rename e p] := by
  rcases p with ⟨⟨ds,i,j⟩|⟨ds,i⟩,a⟩ <;> rw [axis] <;> apply Submodule.smul_mem
  · exact extent_atom (by simp [mark,rename,derivatives,Letter.weight])
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename,derivatives,Letter.weight]))

theorem axis_rows (e : Axes) (μ : Fin 4) {M : SpinMatrix} (h : Orthonormal M)
    (p q : Factor) : pairing (axis e μ M p) (axis e μ M q) = if p = q then 1 else 0 := by
  have inj (l u : List (Fin 4)) : l.map e = u.map e ↔ l = u :=
    (List.map_injective_iff.mpr e.injective).eq_iff
  rcases p with ⟨⟨d,i,j⟩|⟨d,i⟩,a⟩ <;> rcases q with ⟨⟨f,k,l⟩|⟨f,k⟩,b⟩ <;>
    simp only [axis,map_smulₛₗ pairing,LinearMap.smul_apply,map_smul,atom_pair,
      spin_rows h,(spin_mixed _ _ _ _ _ _ _ _).1,(spin_mixed _ _ _ _ _ _ _ _).2,
      Prod.mk.injEq,Letter.gluino.injEq,Letter.curv.injEq,inj,Equiv.apply_eq_iff_eq,
      starRingEnd_apply,sign_star,smul_eq_mul,mul_zero,mul_ite,mul_one,and_assoc,
      reduceCtorEq,iff_false,false_and,if_false]
  all_goals split <;> simp_all only [and_true,if_true,if_false,sign_sq]

theorem refl_axis (μ : Fin 4) (p : Factor) :
    refl μ (FreeAlgebra.ι ℂ p) = axis (Equiv.refl _) μ (chargeSpin * gammaSpin μ) p := by
  rw [refl_ι]
  rcases p with ⟨(_|_),_⟩ <;> simp [reflFactor,axis,phase,spinLine,letter]

theorem quarter_axis (ρ σ : Fin 4) (p : Factor) :
    quarter ρ σ (FreeAlgebra.ι ℂ p) = axis (Equiv.swap ρ σ) σ (spinT ρ σ) p := by
  rw [quarter_ι]
  rcases p with ⟨(_|_),_⟩ <;> rfl

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.axis_extent
#print axioms SectorGap.LocalOrder.Jets.axis_rows
#print axioms SectorGap.LocalOrder.Jets.refl_axis
#print axioms SectorGap.LocalOrder.Jets.quarter_axis
