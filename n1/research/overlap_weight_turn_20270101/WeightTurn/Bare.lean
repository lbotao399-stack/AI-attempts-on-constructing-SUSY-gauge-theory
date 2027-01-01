import WeightTurn.Lift
import WeightTurn.Bound
import OrderedIndex.Smear

/-! A faithful bare choice, simultaneously on every trajectory. This proves the polynomial and charge conditions independently of moment or Ward estimates. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

def insertion (J : Label →ₗ[ℂ] Raw) : Label →ₗ[ℂ] List (Fin 4) →₀ Raw :=
  (Finsupp.lsingle []).comp J

theorem insertion_apply (J : Label →ₗ[ℂ] Raw) (V : Label) (γ : List (Fin 4)) :
    insertion J V γ = if γ = [] then J V else 0 := by
  change Finsupp.single [] (J V) γ = _
  simp [Finsupp.single_apply,eq_comm]

variable {J : Label →ₗ[ℂ] Raw}

def bare (tr : Trajectory) (h : Lift J) : Renormalization tr where
  ren _ _ := insertion J
  ren_dim _ _ n V v γ := by
    rw [insertion_apply]
    split
    · next e => simpa [e] using h.filtered n V v
    · exact zero_mem _
  ren_bound n V v γ l ε he := by
    by_cases t : γ = []
    · subst γ
      simpa only [insertion_apply,if_pos rfl,List.length_nil,Nat.cast_zero,mul_zero,sub_zero,
        forall_const] using price tr (h.filtered n V v) l he
    · refine ⟨0,fun _ _ => ?_⟩
      change ‖coeffL l (insertion J V γ)‖ ≤ _
      simp only [insertion_apply,if_neg t,map_zero,norm_zero,zero_mul,le_refl]

theorem bare_apply (tr : Trajectory) (h : Lift J) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (bare tr h).ren i N V γ = if γ = [] then J V else 0 := insertion_apply _ _ _

theorem bare_aligned (tr : Trajectory) (h : Lift J) : Aligned (bare tr h) := by
  intro i N V γ
  rw [bare_apply,bare_apply,h.phase]
  split <;> simp

theorem bare_covariant (tr : Trajectory) (h : Lift J) : Covariant (bare tr h) := by
  constructor
  · intro μ V
    funext i N
    ext1 γ
    rw [frefl_apply]
    change (bare tr h).ren i N (lrefl μ V) γ =
      Symmetry.sign μ γ • Symmetry.refl μ ((bare tr h).ren i N V γ)
    rw [bare_apply,bare_apply,h.reflection]
    split
    · next e => simp [e,Symmetry.sign]
    · simp
  · intro V
    funext i N
    ext1 γ
    rw [fpar_apply]
    change (bare tr h).ren i N (lpar V) γ = par ((bare tr h).ren i N V γ)
    rw [bare_apply,bare_apply,h.parity]
    split <;> simp

end WeightTurn

#print axioms WeightTurn.insertion_apply
#print axioms WeightTurn.bare_apply
#print axioms WeightTurn.bare_aligned
#print axioms WeightTurn.bare_covariant
