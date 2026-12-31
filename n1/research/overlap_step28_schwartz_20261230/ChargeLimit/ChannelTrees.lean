import ChargeLimit.ChannelIdentify

/-! The two equation readings in original generator and curvature units. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def fermion : Read := pack 0 0 1 0 1
def gauge : Read := pack 0 0 0 0 1

lemma zero_current (c : Bool) : Current c 0 := (space c).zero_mem

theorem fermion_jet (c : Bool) : matchesJet c 0 (classical c) 0 fermion := by
  have h : productRule fermion = 0 := by
    change (0:ℂ) - 1 + 1 = 0
    ring
  rw [matchesJet,h,zero_smul]
  refine ⟨(combine_neutral c _ _).mpr ⟨rfl,rfl⟩,?_,fun _ _ _ => rfl⟩
  change combine c 1 0 = _
  simp [combine]

theorem gauge_jet (c : Bool) : matchesJet c 0 0 (force c) gauge := by
  have h : productRule gauge = 1 := by
    change (0:ℂ) - 0 + 1 = 1
    ring
  rw [matchesJet,h,one_smul]
  exact ⟨(combine_neutral c _ _).mpr ⟨rfl,rfl⟩,
    (combine_neutral c _ _).mpr ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩

theorem fermion_read (c : Bool) {t : ℂ} (ht : t ≠ 0) :
    HasReadings c 0 (classical c) 0 t fermion :=
  (hasReadings_iff ht (zero_current c) (classical_current c)
    (weak_of_current (zero_current c)) _).mpr (fermion_jet c)

theorem gauge_read (c : Bool) {t : ℂ} (ht : t ≠ 0) :
    HasReadings c 0 0 (force c) t gauge :=
  (hasReadings_iff ht (zero_current c) (zero_current c)
    (weak_of_current (force_current c)) _).mpr (gauge_jet c)

end ChargeLimit.Channel
