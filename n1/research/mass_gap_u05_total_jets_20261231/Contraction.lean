import TotalJets.Projection
import TotalJets.Homotopy

/-! # Exactness in the positive gluino degrees -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}

section
open LatticeDag
open LatticeGap.Smooth
variable {ds : List (Fin 4)} {a : Fin 3} {α : Fin 4} {m k : ℕ}
variable {Φ : Smooth} {x y : R4} {w v : R4 → Fin 3 → ℂ}
variable {V W : Label}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {f : Module.End ℂ A} {z : A} {r : ℕ}

/-! An elementary polynomial projection, valid without any diagonalization hypothesis. -/

def sift (f : Module.End ℂ A) : ℕ → Module.End ℂ A
  | 0 => LinearMap.id
  | k+1 => sift f k - ((k:ℂ)+1)⁻¹ • ((sift f k) ∘ₗ f)

theorem sift_step (f : Module.End ℂ A) (k : ℕ) (z : A) :
    sift f (k+1) z = sift f k z - ((k:ℂ)+1)⁻¹ • sift f k (f z) := by
  rw [sift]
  rfl

theorem sift_fixed (h : f z = 0) (k : ℕ) : sift f k z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sift_step,h,map_zero,smul_zero,sub_zero,ih]

theorem sift_eigen (h : f z = (m:ℂ) • z) (hm : 0 < m) (hr : m ≤ r) : sift f r z = 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    cases m with
    | zero => omega
    | succ m =>
      have ne : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [sift_step,h,map_smul,Nat.cast_succ,inv_smul_smul₀ ne,sub_self]
  | succ r _ ih => rw [sift_step,h,map_smul,ih,smul_zero,smul_zero,sub_zero]

theorem sift_preserves {B : Submodule ℂ A} (h : ∀ x ∈ B, f x ∈ B)
    (hz : z ∈ B) (r : ℕ) : sift f r z ∈ B := by
  induction r generalizing z with
  | zero => exact hz
  | succ r ih =>
    rw [sift_step]
    exact sub_mem (ih hz) (Submodule.smul_mem _ _ (ih (h _ hz)))

theorem sift_mod {B : Submodule ℂ A} (h : ∀ x ∈ B, f x ∈ B)
    (hz : f z ∈ B) (r : ℕ) : z - sift f r z ∈ B := by
  induction r with
  | zero => rw [show sift f 0 z = z from rfl,sub_self]; exact zero_mem _
  | succ r ih =>
    rw [sift_step,← sub_add]
    exact add_mem ih (Submodule.smul_mem _ _ (sift_preserves h hz r))

end

section
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! The spectral projection is exactly the zero-gluino specialization on each label space. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem sift_raw (h : P ∈ rawDim n) : sift number n P = bosons P := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,-,hw,rfl⟩ := h
    rw [bosons_word]
    split
    · rename_i e
      exact sift_fixed (by rw [number_word,e,Nat.cast_zero,zero_smul]) n
    rename_i e
    exact sift_eigen (number_word l) (Nat.pos_of_ne_zero e) (by have := species_price l; omega)
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul c _ _ a => rw [map_smul,map_smul,a]

theorem sift_rep (h : P ∈ polyDim n) (e : V.1 = classicalZero.mkQ P) (r : ℕ) :
    (sift charge r V).1 = classicalZero.mkQ (sift number r P) := by
  induction r generalizing V P with
  | zero => exact e
  | succ r ih =>
    rw [sift_step, sift_step,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      ih h e,ih (number_poly h) (charge_rep h e),map_sub,map_smul]

theorem sift_level (h : V ∈ Label.dim n) : sift charge n V = Z V := by
  obtain ⟨P,hP,hV⟩ := h
  have e : V.1 = classicalZero.mkQ P := hV.symm
  apply Subtype.ext
  rw [sift_rep hP e,sift_raw hP.1,Z_rep e]

theorem sift_each (r : ℕ) (U : Current) (μ : Fin 4) :
    sift (each charge) r U μ = sift charge r (U μ) := by
  induction r generalizing U with
  | zero => rfl
  | succ r ih =>
    rw [sift_step,sift_step,Pi.sub_apply,Pi.smul_apply,ih,ih,each_apply]

theorem sift_current (h : U ∈ vec n) :
    sift (each charge) n U = each Z U := by
  funext μ
  rw [sift_each,sift_level (mem_vec.mp h μ)]
  rfl

/-! The obstruction to lifting every first relation is entirely in the pure-curvature sector. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}
variable {p : Module.End ℂ Label}
variable {B : Label →ₗ[ℂ] Fam}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
variable {r : ℕ}


theorem charge_zero_part (U : Current) : each Z (each charge U) = 0 :=
  funext fun μ => Z_charge (U μ)

theorem remove_power (h : U ∈ vec n) (r : ℕ)
    (g : (each charge)^[r] U ∈ generated n) : each charge U ∈ generated n := by
  induction r generalizing U with
  | zero => exact charge_gen g
  | succ r ih =>
    rw [Function.iterate_succ_apply] at g
    have hu := each_charge h
    have f := ih hu g
    have e := sift_mod (fun _ hm => charge_gen (n := n) hm) f n
    rwa [sift_current hu,charge_zero_part,sub_zero] at e

theorem charge_boundary (h : U ∈ relations n) : each charge U ∈ generated n :=
  remove_power h.1 n (nilpotent h)

theorem remove_gluinos (h : U ∈ relations n) : U - each Z U ∈ generated n := by
  have e := sift_mod (fun _ hm => charge_gen (n := n) hm) (charge_boundary h) n
  rwa [sift_current h.1] at e

theorem pure_relation (h : U ∈ relations n) : each Z U ∈ relations n := by
  have e := sub_mem h (generated_le n (remove_gluinos h))
  rwa [sub_sub_cancel] at e

theorem positive_exact (h : U ∈ relations n) (hp : ∀ μ, Z (U μ) = 0) :
    U ∈ generated n := by
  have e := remove_gluinos h
  have z : each Z U = 0 := funext hp
  rwa [z,sub_zero] at e

def GaugeRelations : Prop :=
  ∀ n, ∀ U ∈ relations n, (∀ μ, Z (U μ) = U μ) → U ∈ generated n

theorem reduce_to_gauge : Syzygies ↔ GaugeRelations := by
  constructor
  · exact fun s n _ h _ => s n h
  intro s n U h
  have e := s n _ (pure_relation h) (fun μ => Z_idem _)
  have g := add_mem (remove_gluinos h) e
  rwa [sub_add_cancel] at g

end

#print axioms TotalJets.sift
#print axioms TotalJets.sift_step
#print axioms TotalJets.sift_fixed
#print axioms TotalJets.sift_eigen
#print axioms TotalJets.sift_preserves
#print axioms TotalJets.sift_mod
#print axioms TotalJets.sift_raw
#print axioms TotalJets.sift_rep
#print axioms TotalJets.sift_level
#print axioms TotalJets.sift_each
#print axioms TotalJets.sift_current
#print axioms TotalJets.charge_zero_part
#print axioms TotalJets.remove_power
#print axioms TotalJets.charge_boundary
#print axioms TotalJets.remove_gluinos
#print axioms TotalJets.pure_relation
#print axioms TotalJets.positive_exact
#print axioms TotalJets.GaugeRelations
#print axioms TotalJets.reduce_to_gauge

end TotalJets
end
