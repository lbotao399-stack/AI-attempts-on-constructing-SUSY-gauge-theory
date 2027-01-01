import ExactContacts.Normal
import ExactContacts.Plus

/-! # Two constant classical gluinos read the alternating coefficient -/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder.Jets
namespace ExactContacts

def basisRow (α : Fin 4) (i : Fin 3) : Factor := (.gluino [] α,i)

def alternatingPair (p q : Factor) : Raw := word [p,q] - word [q,p]

def twoRows (p q : Factor) : Smooth where
  A _ _ _ := 0
  A_smooth _ := contDiff_const
  size := 2
  ψ k α _ i := if basisRow α i = p then (Pi.single 0 1 : Fin 2 → ℂ) k
    else if basisRow α i = q then (Pi.single 1 1 : Fin 2 → ℂ) k else 0
  ψ_smooth _ _ := contDiff_const

def blade : Smooth.Grassmann 2 :=
  ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) * ExteriorAlgebra.ι ℂ (Pi.single 1 1 : Fin 2 → ℂ)

theorem twoRows_free (p q : Factor) : (twoRows p q).Free where
  radial x i := by simp [twoRows]
  maxwell μ x := by simp [twoRows,partialD]
  dirac k α x := by simp [twoRows,partialD]

theorem twoRows_curv (p q : Factor) (ds : List (Fin 4)) (μ ν : Fin 4) (i : Fin 3) :
    (twoRows p q).value (FreeAlgebra.ι ℂ ((.curv ds μ ν,i) : Factor)) = 0 := by
  have h : (twoRows p q).covs ds ((twoRows p q).curvature μ ν) = 0 := by
    induction ds with
    | nil =>
      have z (ν : Fin 4) : (twoRows p q).pot ν = 0 := by
        ext x j; simp [Smooth.pot,twoRows]
      ext x j
      fin_cases j <;> simp [Smooth.covs,Smooth.curvature,z,partialD,cross]
    | cons σ ds ih =>
      change (twoRows p q).cov σ ((twoRows p q).covs ds ((twoRows p q).curvature μ ν)) = 0
      rw [ih]
      ext x j
      fin_cases j <;> simp [Smooth.cov,partialD,cross]
  rw [Smooth.value,FreeAlgebra.lift_ι_apply,Smooth.factor,h]
  simp

theorem twoRows_gluino (p q : Factor) (α : Fin 4) (i : Fin 3) :
    (twoRows p q).value (FreeAlgebra.ι ℂ (basisRow α i)) =
      if basisRow α i = p then ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ)
      else if basisRow α i = q then ExteriorAlgebra.ι ℂ (Pi.single 1 1 : Fin 2 → ℂ) else 0 := by
  rw [Smooth.value,FreeAlgebra.lift_ι_apply]
  change ExteriorAlgebra.ι ℂ (fun k : Fin 2 => if basisRow α i = p then
    (Pi.single 0 1 : Fin 2 → ℂ) k else if basisRow α i = q then
      (Pi.single 1 1 : Fin 2 → ℂ) k else 0) = _
  split_ifs <;> first | rfl | exact map_zero _

theorem alternate_reading (p q : Factor) (l : List Factor) :
    pairing (alternatingPair p q) (word l) =
      (if [p,q] = l then 1 else 0) - (if [q,p] = l then 1 else 0) := by
  rw [alternatingPair,map_sub,LinearMap.sub_apply,pair_words,pair_words]

theorem twoRows_pair {p q : Factor} (e : p ≠ q) (α β : Fin 4) (i j : Fin 3) :
    (twoRows p q).value (word [basisRow α i,basisRow β j]) =
      pairing (alternatingPair p q) (word [basisRow α i,basisRow β j]) • blade := by
  have b : ExteriorAlgebra.ι ℂ (Pi.single 1 1 : Fin 2 → ℂ) *
      ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 2 → ℂ) = -blade :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  rw [alternate_reading]
  simp only [word_cons,word_nil,mul_one,map_mul,twoRows_gluino,List.cons.injEq,and_true]
  simp only [eq_comm (a := p) (b := basisRow α i),eq_comm (a := q) (b := basisRow β j),
    eq_comm (a := q) (b := basisRow α i),eq_comm (a := p) (b := basisRow β j)]
  by_cases u : basisRow α i = p <;> by_cases v : basisRow α i = q <;>
    by_cases w : basisRow β j = p <;> by_cases z : basisRow β j = q <;>
    simp_all [ExteriorAlgebra.ι_sq_zero,blade]

end ExactContacts
