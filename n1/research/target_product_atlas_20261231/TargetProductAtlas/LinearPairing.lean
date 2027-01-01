import TargetProductAtlas.PairingValue

/-! Linearity follows from uniqueness of each limit on a common eventually valid set of periods. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {k : ℕ} {A : ArrayForm (Sites k)} {g : ℕ → ℕ} {f b : TestSpace (Sites k)}

theorem pairing_add (hg : StrictMono g) (hf : HasPairing A g f) (hb : HasPairing A g b) :
    pairingValue A g (f+b) = pairingValue A g f + pairingValue A g b := by
  apply Tendsto.limUnder_eq
  apply ((hf.outer hg).add (hb.outer hg)).congr'
  filter_upwards [hg.tendsto_atTop.eventually hf.inner,hg.tendsto_atTop.eventually hb.inner]
    with m hm hn
  have he := hm.add hn
  apply Eq.symm
  unfold innerValue capLimit
  simp only [map_add]
  exact he.limUnder_eq

theorem pairing_smul (hg : StrictMono g) (z : ℂ) (hf : HasPairing A g f) :
    pairingValue A g (z • f) = z • pairingValue A g f := by
  rw [smul_eq_mul]
  apply Tendsto.limUnder_eq
  apply ((hf.outer hg).const_mul z).congr'
  filter_upwards [hg.tendsto_atTop.eventually hf.inner] with m hm
  apply Eq.symm
  unfold innerValue capLimit
  simp only [map_smul,smul_eq_mul]
  exact (hm.const_mul z).limUnder_eq

end
end TargetReconstruction.UniformOrder
