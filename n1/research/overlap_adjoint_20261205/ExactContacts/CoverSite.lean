import ExactContacts.CoverKernel

/-! # Ordered evaluation on the small torus, after descent -/

noncomputable section
open scoped Matrix
open LatticeGap LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def pair (U : Config (2*n)) (x : Site (2*n)) : Factor → Factor → ℂ
  | (.gluino d α,i),(.gluino f β,j) => kernel U d f (x,α,i) (x,β,j)
  | _,_ => 0

theorem supported (U : Config (2*n)) (x : Site (2*n)) : Supported fermion (pair U x) := by
  constructor
  · rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ h <;> first | rfl | contradiction
  · rintro ⟨(_|_),_⟩ h
    · funext q; rcases q with ⟨(_|_),_⟩ <;> rfl
    contradiction

def pulled (U : Config (2*n)) (x : Site (2*n)) : Factor → Slot (2*n) → ℂ
  | (.gluino d α,i) => contract pairing (Magnetic.coverDiffs U d (x,α,i)) id
  | _ => 0

theorem pulled_pair (U : Config (2*n)) (x : Site (2*n)) (p : Factor)
    (f : List (Fin 4)) (β : Fin 4) (j : Fin 3) :
    pair U x p (.gluino f β,j) = ∑ k, Magnetic.coverDiffs U f (x,β,j) k * pulled U x p k := by
  rcases p with ⟨(⟨d,μ,ν⟩|⟨d,α⟩),i⟩
  · simp [pair,pulled]
  simp only [pair,kernel,pulled,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    contract_apply,id_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem substitute (U : Config (2*n)) (x : Site (2*n)) :
    Substitution fermion (fun _ => true) (pair U x) pairing
      (FreeAlgebra.lift ℂ (Magnetic.coverFactor U x)) (pulled U x) := by
  constructor
  · rintro ⟨(⟨d,μ,ν⟩|⟨d,α⟩),i⟩ P
    · simp only [FreeAlgebra.lift_ι_apply,Magnetic.coverFactor,factorAt,
        Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,pulled,cut_zero,sub_zero]
    rw [FreeAlgebra.lift_ι_apply]
    exact wick_form _ _ (Magnetic.coverDiffs U d (x,α,i)) id _
  · rintro p ⟨(⟨d,μ,ν⟩|⟨f,β⟩),j⟩ P
    · rcases p with ⟨(_|_),_⟩ <;> simp [FreeAlgebra.lift_ι_apply,Magnetic.coverFactor,factorAt,
        Algebra.algebraMap_eq_smul_one,smul_mul_assoc,pass,fermion,pair]
    rw [FreeAlgebra.lift_ι_apply,pulled_pair]
    exact cut_form _ _ (Magnetic.coverDiffs U f (x,β,j)) id _ (fun _ => rfl) _

def site (U : Config n) (x : Site (2*n)) : Raw →ₐ[ℂ] Obs n :=
  Magnetic.down.comp (FreeAlgebra.lift ℂ (Magnetic.coverFactor (Magnetic.lift U) x))

theorem units (a : ℝ) (U : Config n) (x : Site (2*n)) (P : Raw) :
    Magnetic.polyAt a U x P = site U x (Wick.scaleBy a (-1) P) := by
  suffices h : Magnetic.polyAt a U x = (site U x).comp (Wick.scaleBy a (-1)) by rw [h]; rfl
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Magnetic.polyAt,site,Function.comp_apply,AlgHom.comp_apply,Wick.scaleBy_letter,
    FreeAlgebra.lift_ι_apply,map_smul]
  simp [Wick.unit]

theorem formula (U : Config n) (x : Site (2*n)) (P : Raw) :
    order (site U x P) = site U x (wick fermion (pair (Magnetic.lift U) x) P) := by
  rw [site,AlgHom.comp_apply,descent,(substitute _ _).wick_map,AlgHom.comp_apply]

end ExactContacts.Cover
