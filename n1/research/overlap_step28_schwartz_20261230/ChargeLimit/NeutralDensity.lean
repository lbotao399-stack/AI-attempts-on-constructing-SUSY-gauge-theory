import ChargeLimit.NeutralChiral

/-! A local functional including the Wilson weight and the fixed
orientation, with division only by the reference Berezin mass. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

def density (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) : Grassmann N →ₗ[ℂ] ℂ where
  toFun X := weighted β κ (fun _ => X) U / massIntegral N
  map_add' X Y := by simp [weighted,mul_add,add_div]
  map_smul' z X := by
    simp only [weighted,mul_smul_comm,map_smul,smul_eq_mul,RingHom.id_apply,
      mul_left_comm (wilsonWeight β κ U : ℂ) z,mul_div_assoc]

lemma density_term (β : ℝ) (hc : IsCutoff κ) (j : ℕ) (U : GaugeField (N*2)) :
    density β κ U (moment N j) = term β κ j U :=
  (ScalarMass.term_eq β hc j U).symm

lemma supports (h : density β κ U X ≠ 0) :
    wilsonWeight β κ U ≠ 0 ∧ Contact.reading (opposite N) (fermionLinks U) X ≠ 0 := by
  change ((wilsonWeight β κ U : ℂ) * Contact.reading (opposite N) (fermionLinks U) X) /
    massIntegral N ≠ 0 at h
  exact ⟨fun he => h (by rw [he,Complex.ofReal_zero,zero_mul,zero_div]),
    fun he => h (by rw [he,mul_zero,zero_div])⟩

theorem degree_zero (hw : IndexWindow N κ) (hd : Degree 2 X)
    (hi : index U ≠ 0) : density β κ U X = 0 := by
  by_contra h
  obtain ⟨hr,m,hm⟩ := hw β U (supports h).1
  obtain ⟨q,hq,hq'⟩ := hd.index_bound _ _ hr (supports h).2
  have h' : q = 4*m := by exact_mod_cast hq.symm.trans hm
  rw [abs_le] at hq'
  have : q = 0 := by omega
  rw [index,hq,this,Int.cast_zero] at hi
  exact hi rfl

end ChargeLimit.Neutral
