import ChargeLimit.IntrinsicSectorRead

/-! Fix w to be positive in each individual sector. The sector
may depend on the probability parameter. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

open GNS

def Six.regular (a : Six) := a.good ∧ a.det ≠ 0 ∧ 0 < a.w ∧ a.z ≠ 0

theorem normalize_six {a : Six} {A : Supersymmetry R}
    (h : System a A.z A.y A.w) (ha : a.good) :
    a.regular ∧ ∃ C : Supersymmetry R, C.z = a.z ∧ C.y = a.y ∧ C.w = (a.w : ℂ) := by
  have hz : a.z ≠ 0 := by
    rw [h.decode_z ha]
    exact mul_ne_zero (left_ne_zero_of_mul ((phase_conj h.nonzero).trans_ne one_ne_zero))
      (h.leading ha)
  refine ⟨⟨ha,h.invertible ha,h.pos ha,hz⟩,
    rotate A _ (phase_conj A.w_ne),(h.decode_z ha).symm,(h.decode_y ha).symm,?_⟩
  exact (phase_mul A.w_ne).trans (congrArg Complex.ofReal (h.norm ha).symm)

theorem sector_fit (W : IsWightman R) (hi : Interacting R)
    (A : Supersymmetry R) (B : TestFamily) :
    let a := canonical B (sector R)
    a.regular ∧ ∃ C : Supersymmetry R, C.z = a.z ∧ C.y = a.y ∧ C.w = (a.w : ℂ) := by
  have he := sector_good W hi A B
  unfold canonical selected pick
  rw [dif_pos he]
  exact normalize_six (A:=A) (sector_system W hi A _) he.choose_spec

theorem fit (h : ValidSector R) (ha : ∀ k, Agrees D (sector R) k)
    (B : TestFamily) :
    let a := canonical B D
    a.regular ∧ Ward.Tests D.moment a.z a.y (a.w:ℂ) := by
  obtain ⟨W,hi,⟨A⟩⟩ := h
  rw [canonical_congr B (ha 2) (ha 3)]
  obtain ⟨hr,hc⟩ := sector_fit W hi A B
  exact ⟨hr,((charged_iff D).mpr ⟨R,W,hc,ha⟩).2⟩

end ChargeLimit.Intrinsic
