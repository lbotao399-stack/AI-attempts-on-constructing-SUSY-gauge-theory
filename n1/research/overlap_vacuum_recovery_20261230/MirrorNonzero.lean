import VacuumAdjoint
import MirrorClaim

/-!
# Transfer the chiral nonvanishing premise to the mirror
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

open LocalStress

theorem adj_scalar (d : AdjointData T) (c : ℂ)
    (h : T.star T.φ = c • T.φb) (f : Test) :
    IsAdj (T.field T.φ f) (T.field (c • T.φb) (cj f)) := by
  rw [← h]
  exact d.field_star _ _ _ (fun _ => rfl)

theorem mirror : MirrorClaim := by
  intro T s d nonzero zero
  obtain ⟨c,h⟩ := d.φ_star
  apply nonzero
  apply s.field_injective
  intro f _
  have p : T.par T.φ = T.φ := (s.φ_scalar _).1
  have q : T.par (c • T.φb) = c • T.φb := by
    rw [map_smul, show T.par T.φb = T.φb from (s.φ_scalar _).2]
  have m := even_adj s 1 _ _ f (cj f) p q (adj_scalar d c h f)
  have e := odd_adj s 0 _ _ f (cj f)
    (by rw [odd_delta s, p]) (by rw [odd_bar s, q]) m
  have z : T.δb 0 (T.δb 1 T.φb) = 0 := by
    unfold Fb lamb at zero
    exact (smul_eq_zero.mp zero).resolve_left (by norm_num)
  rw [map_smul, map_smul, z, smul_zero, map_zero, LinearMap.zero_apply, neg_zero] at e
  have ez : IsAdj (T := T) 0 0 := by intro v w; simp
  have u := e.symm.unique ez
  unfold F lam
  rw [map_smul, LinearMap.smul_apply, u, smul_zero]

#print axioms VacuumBalance.adj_scalar
#print axioms VacuumBalance.mirror
end VacuumBalance
