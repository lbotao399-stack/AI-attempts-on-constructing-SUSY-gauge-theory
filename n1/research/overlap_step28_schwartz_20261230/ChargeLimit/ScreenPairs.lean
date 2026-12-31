import ChargeLimit.ScreenLaw
import ChargeLimit.MixingOriginal
import ChargeLimit.IntrinsicFixed

/-! Separate the two-point direction test from the clock, single and algebra equations. The canonical decoding automatically satisfies every divergence row at rank at most one. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

open Intrinsic (sample canonical Six)
open Tubes
open Mixing (RankAtMostOne Pairs)

lemma decode_minor (h : RankAtMostOne B D) (i : Intrinsic.Index B) :
    Intrinsic.SilentPairs B D (sample D i).z (sample D i).y := by
  intro p
  rw [p.linear,Six.z,Six.y]
  let a := sample D i
  change i.1.read D 0 1 * (a.w:ℂ) * a.weight / a.det * p.read D 1 0 +
    -i.1.read D 1 0 * (a.w:ℂ) * a.weight / a.det * p.read D 0 1 = 0
  linear_combination ((a.w:ℂ) * a.weight / a.det) * h p i.1

theorem decode_rank (h : RankAtMostOne B D) :
    Intrinsic.SilentPairs B D (canonical B D).z (canonical B D).y := by
  unfold canonical
  cases Intrinsic.selected B D with
  | some i => exact decode_minor h i
  | none =>
    intro p
    rw [p.linear]
    simp [Six.z,Six.y]

def TwoStage (B : TestFamily) (L : Regulators) (hc : IsCutoff L.c) :=
  let a := canonical B L.table
  Pairs B L hc ∧ Surface B L.table.moment a.z a.y (a.w:ℂ)

theorem pair_rank (hb : BoundedLimit L) :
    Pairs B L hb.converges.cutoff ↔ RankAtMostOne B L.table :=
  Mixing.pair_criterion hb |>.trans (Mixing.minor_criterion hb).symm

theorem TwoStage.ward (hb : BoundedLimit L) (h : TwoStage B L hb.converges.cutoff) :
    let a := canonical B L.table
    WardLimit B L a.z a.y (a.w:ℂ) :=
  (scalar_iff hb).mpr ⟨decode_rank ((pair_rank hb).mp h.1),h.2⟩

lemma of_law (B : TestFamily) (hb : BoundedLimit L) (ha : ChargedLaw L z y w Interacting) :
    TwoStage B L hb.converges.cutoff := by
  obtain ⟨_,_,_,hz,hw⟩ := Intrinsic.fixed_of_law ha B
  obtain ⟨hs,he⟩ := (scalar_iff hb).mp hw
  exact ⟨(pair_rank hb).mpr (Mixing.Silent.rank hs (.inl hz)),he⟩

theorem pair_iff (hb : BoundedLimit L) {g : Test} (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    TwoStage B L hb.converges.cutoff ↔ ∃ z y w, WardLimit B L z y w := by
  refine ⟨fun h => ⟨_,_,_,TwoStage.ward hb h⟩,?_⟩
  rintro ⟨_,_,_,h⟩
  exact of_law B hb (h.separated hg hi he)

end ChargeLimit.Screen
