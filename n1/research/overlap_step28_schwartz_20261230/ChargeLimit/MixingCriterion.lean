import ChargeLimit.MixingMinor

/-! A finite determinant test equivalent to existence of a common nonzero conserved current. No limit of the mixing multipliers enters the criterion. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

variable {S T : Table B}

def Minors (S T : Table B) :=
  ∀ p q, Tendsto (fun n => S p n * T q n - S q n * T p n) atTop (𝓝 0)

theorem Columns.minors (h : Columns D S T) :
    Minors S T ↔ RankAtMostOne B D := by
  unfold Minors RankAtMostOne
  refine forall_congr' fun p => forall_congr' fun q => ?_
  have ht := ((h.first p).mul (h.second q)).sub ((h.first q).mul (h.second p))
  constructor
  · intro he
    exact sub_eq_zero.mp (tendsto_nhds_unique ht he)
  intro he
  rw [he,sub_self] at ht
  exact ht

theorem Columns.exists (h : Columns L.table S T) (hb : BoundedLimit L) :
    Minors S T ↔ ∃ z y : ℂ, (z ≠ 0 ∨ y ≠ 0) ∧ Quiet B L z y :=
  h.minors.trans (minor_criterion hb)

lemma growing : Tendsto (fun n : ℕ => size n) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  simp [size]

theorem Columns.projective (h : Columns D S T) :
    Minors S T ↔ ∃ r, Passes S T r := by
  rw [h.minors]
  constructor
  · intro hm
    by_cases ha : Active B D
    · exact ⟨_,(h.test tendsto_const_nhds).mpr (hm.active ha)⟩
    exact ⟨fun n => n,h.escape (silent_iff.mp ha) growing⟩
  rintro ⟨r,hr⟩
  by_cases ha : Active B D
  · exact Silent.rank ((h.active ha).mp hr).2 (Or.inl one_ne_zero)
  exact Silent.rank (silent_iff.mp ha) (Or.inr one_ne_zero)

end ChargeLimit.Mixing
