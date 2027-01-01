import ExactContacts.Joint
import ExactContacts.Model

/-!
# Two choices of the ordered coefficients

The mass-zero representative is made chiral before changing order.
A positive residual mass can require different lower-dimensional
subtractions. No chiral condition is imposed at that mass.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.OneMap
open Recon.Quarter OrderedIndex LatticeCharacter
namespace ExactContacts

structure Seed (tr : Trajectory) where
  small : Box tr
  zero : Renormalization tr
  field : Renormalization tr
  zero_symm : Covariant zero
  zero_planes : QuarterCovariant zero
  field_symm : Covariant field
  field_planes : QuarterCovariant field
  Z : ℕ → ℕ → ℝ
  Z_pos : ∀ i N, 0 < Z i N
  plus : ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Label, V.val = c • classicalZero.mkQ plusRaw ∧
    ∀ i N, zero.ren i N V = Finsupp.single [] ((Z i N : ℂ) • plusRaw)

namespace Seed
variable {tr : Trajectory} (s : Seed tr)

def bare (b : Box tr) : Seed tr where
  small := b
  zero := canonical tr
  field := canonical tr
  zero_symm := canonical_covariant tr
  zero_planes := canonical_quarter tr
  field_symm := canonical_covariant tr
  field_planes := canonical_quarter tr
  Z := fun _ _ => 1
  Z_pos := fun _ _ => one_pos
  plus := ⟨1,one_ne_zero,LatticeDag.NameList.plusLabel,by rw [one_smul]; rfl,
    fun i N => by rw [canonical_plus,Complex.ofReal_one,one_smul]⟩

def source0 := halfTurnMean s.zero

open scoped Classical in
def source := if ∀ i N, tr.m i N = 0 then s.source0 else s.field

def ordered0 := s.small.rows s.source0

def ordered := s.small.rows s.source

theorem equal_at_zero (e : ∀ i N, tr.m i N = 0) : s.ordered = s.ordered0 := by
  rw [ordered,source,if_pos e]
  rfl

theorem aligned : Aligned s.ordered0 := s.small.rows_turn s.zero_symm

theorem covariant0 : Covariant s.ordered0 :=
  screened_covariant _ (prepared_covariant s.zero_symm)

theorem quarter0 : QuarterCovariant s.ordered0 :=
  screened_quarter _ (prepared_quarter s.zero_planes)

theorem covariant : Covariant s.ordered := by
  refine screened_covariant _ (chosen_covariant _ ?_)
  unfold source
  split
  · exact mean_covariant s.zero_symm
  exact s.field_symm

theorem quarter : QuarterCovariant s.ordered := by
  refine screened_quarter _ (chosen_quarter ?_)
  unfold source
  split
  · exact half_plane s.zero_planes
  exact s.field_planes

theorem plus_plain :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ V : Label, V.val = c • classicalZero.mkQ plusRaw ∧
      ∀ i N, (ordinary s.ordered0).ren i N V = Finsupp.single [] ((s.Z i N : ℂ) • plusRaw) := by
  obtain ⟨c,d,V,v,t⟩ := s.plus
  exact ⟨c,d,V,v,fun i N => ordinary_plus _ _ _ _ _ (s.small.rows_plus v i N _ (t i N))⟩

theorem local0 (i N : ℕ) (V : Label) : LocalAgreement s.ordered0 i N V :=
  s.small.rows_ordinary _ i N V

theorem local_field (i N : ℕ) (V : Label) : LocalAgreement s.ordered i N V :=
  s.small.rows_ordinary _ i N V

theorem periodic0 (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    screen (s.small.lattice N).n (s.ordered0.ren i N V γ) = s.ordered0.ren i N V γ :=
  s.small.rows_periodic _ i N V γ

end Seed
end ExactContacts
