import SlaterList

/-!
# Single determinant in a prescribed finite ordered frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def slaterTest (R : V →ₗ[ℂ] Fields n) (g : State n) (m : ℕ) :
    AlternatingMap ℂ V ℂ (Fin m) where
  toFun v := ⟪g,filled (List.ofFn fun i => R (v i))⟫_ℂ
  map_update_add' := by
    intro inst v i x y
    obtain ⟨l,r,e⟩ := split_update v i R
    rw [e,e,e,map_add,filled_add,inner_add_right]
  map_update_smul' := by
    intro inst v i c x
    obtain ⟨l,r,e⟩ := split_update v i R
    rw [e,e,map_smul,filled_scale,inner_smul_right,smul_eq_mul]
  map_eq_zero_of_eq' := by
    intro v i j e ne
    have a : ¬(List.ofFn (fun k => R (v k))).Nodup :=
      fun h => ne (List.nodup_ofFn.mp h (congrArg R e))
    rw [filled_nodup _ a,inner_zero_right]

def columns (R : (Fin m → ℂ) →ₗ[ℂ] Fields n) :=
  List.ofFn (fun i : Fin m => R (Pi.single i 1))

theorem column_det (D : Matrix (Fin m) (Fin m) ℂ) :
    (Pi.basisFun ℂ (Fin m)).det (fun j i => D i j) = D.det := by
  rw [Basis.det_apply]
  congr 1

theorem slater_det (R : (Fin m → ℂ) →ₗ[ℂ] Fields n) (D : Matrix (Fin m) (Fin m) ℂ) :
    filled (List.ofFn (fun j => R (fun i => D i j))) = D.det • filled (columns R) := by
  apply ext_inner_left ℂ
  intro g
  have h := congrArg (fun a : AlternatingMap ℂ (Fin m → ℂ) ℂ (Fin m) =>
    a (fun j i => D i j))
    (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℂ (Fin m)) (slaterTest R g m))
  change _ = slaterTest R g m (Pi.basisFun ℂ (Fin m)) •
    ((Pi.basisFun ℂ (Fin m)).det (fun j i => D i j)) at h
  rw [column_det,smul_eq_mul,mul_comm] at h
  have b : (Pi.basisFun ℂ (Fin m) : Fin m → Fin m → ℂ) = fun i => Pi.single i 1 :=
    funext (Pi.basisFun_apply ℂ (Fin m))
  rw [b] at h
  rw [inner_smul_right]
  exact h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.column_det
#print axioms XuGap.MagneticGrid.slater_det
