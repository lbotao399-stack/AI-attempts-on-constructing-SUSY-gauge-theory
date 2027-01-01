import Step05ActualNativeBlochClosed432
import Mathlib.Tactic

/-! Finite-cell Bloch extension with the literal centered relative
coordinate carried by its quotient and residue. The quotient is
not discarded at physical seams. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
abbrev RawTopBlochCell432(L:ℕ):=Fin 4→Fin L

def rawTopBlochCellEmbed432 {L:ℕ}(r:RawTopBlochCell432 L):RawTopBlochCoord432:=fun i=>((r i).val:ℤ)

def rawTopBlochCellResidue432(L:ℕ)(hL:0<L)(x:RawTopBlochCoord432):RawTopBlochCell432 L:=
  fun i=>⟨(x i%(L:ℤ)).toNat,by
    have hm:=Int.emod_lt_of_pos (x i) (by exact_mod_cast hL:(0:ℤ)<L)
    have h0:=Int.emod_nonneg (x i) (by exact_mod_cast hL.ne':(L:ℤ)≠0)
    rw [←Int.toNat_of_nonneg h0] at hm
    exact_mod_cast hm⟩

def rawTopBlochCellPhase432(L:ℕ)(u:Fin 4→ℂ)(x:RawTopBlochCoord432):ℂ:=
  ∏i:Fin 4,u i^(x i/(L:ℤ))

def rawTopBlochExtend432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(f:RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432):ℂ:=
  rawTopBlochCellPhase432 L u x*f (rawTopBlochCellResidue432 L hL x)

theorem rawTopBlochCellResidueEmbed432(L:ℕ)(hL:0<L)(r:RawTopBlochCell432 L):
    rawTopBlochCellResidue432 L hL (rawTopBlochCellEmbed432 r)=r:=by
  funext i
  apply Fin.ext
  unfold rawTopBlochCellResidue432 rawTopBlochCellEmbed432
  simp only
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r i).isLt)]
  simp

theorem rawTopBlochCellPhaseEmbed432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(r:RawTopBlochCell432 L):
    rawTopBlochCellPhase432 L u (rawTopBlochCellEmbed432 r)=1:=by
  unfold rawTopBlochCellPhase432 rawTopBlochCellEmbed432
  apply Finset.prod_eq_one
  intro i _
  rw [Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (r i).isLt),zpow_zero]

theorem rawTopBlochCellExtendEmbed432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(f:RawTopBlochCell432 L→ℂ)(r:RawTopBlochCell432 L):
    rawTopBlochExtend432 L hL u f (rawTopBlochCellEmbed432 r)=f r:=by
  rw [rawTopBlochExtend432,rawTopBlochCellPhaseEmbed432 L hL,rawTopBlochCellResidueEmbed432,one_mul]

theorem rawTopBlochCellResidueShift432(L:ℕ)(hL:0<L)(x:RawTopBlochCoord432)(j:Fin 4):
    rawTopBlochCellResidue432 L hL (rawTopBlochShift432 x j L)=rawTopBlochCellResidue432 L hL x:=by
  funext i
  apply Fin.ext
  unfold rawTopBlochCellResidue432 rawTopBlochShift432
  by_cases h:i=j <;> simp [h,Int.add_emod_right]

theorem rawTopBlochCellPhaseShift432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)(x:RawTopBlochCoord432)(j:Fin 4):
    rawTopBlochCellPhase432 L u (rawTopBlochShift432 x j L)=u j*rawTopBlochCellPhase432 L u x:=by
  unfold rawTopBlochCellPhase432 rawTopBlochShift432
  have hd (i:Fin 4):(x i+(if i=j then (L:ℤ) else 0))/(L:ℤ)=x i/(L:ℤ)+(if i=j then 1 else 0):=by
    by_cases h:i=j
    · simp only [h,if_true]
      rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by exact_mod_cast hL.ne')]
    · simp [h]
  simp_rw [hd,zpow_add₀ (hu _),Finset.prod_mul_distrib]
  have h:∏i:Fin 4,u i^(if i=j then (1:ℤ) else 0)=u j:=by
    classical
    simp [apply_ite (fun k:ℤ=>u _^k),Finset.prod_ite_eq']
  rw [h,mul_comm]

theorem rawTopBlochCellExtendShift432(L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (f:RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432)(j:Fin 4):
    rawTopBlochExtend432 L hL u f (rawTopBlochShift432 x j L)=u j*rawTopBlochExtend432 L hL u f x:=by
  unfold rawTopBlochExtend432
  rw [rawTopBlochCellPhaseShift432 L hL u hu,rawTopBlochCellResidueShift432]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochCellExtendEmbed432
#print axioms Step17Source.Occupied.Marked.rawTopBlochCellExtendShift432
