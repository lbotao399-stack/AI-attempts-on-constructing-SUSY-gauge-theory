import ExactContacts.JetFamily

/-!
# Derivative-compatible fields of the two branches

No equality of massive and massless initial data is needed.
At zero mass only the chirally aligned columns are used.
The ordinary fields have the same derivative operator, including
at points where the winding restriction changes the output.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.OneMap
open LatticeCharacter Recon.Quarter OrderedIndex TotalJets
open LatticeDag.Construct
namespace ExactContacts.Seed
open Jet

variable {tr : Trajectory} (s : Seed tr)

def derived : Seed tr where
  small := s.small
  zero := family (fun _ => halfTurnMean s.zero) (fun _ => mean_covariant s.zero_symm)
  field := family (fun _ => s.field) (fun _ => s.field_symm)
  zero_symm := family_cov _ _
  zero_planes := family_plane _ _ (fun _ => half_plane s.zero_planes)
  field_symm := family_cov _ _
  field_planes := family_plane _ _ (fun _ => s.field_planes)
  Z := s.Z
  Z_pos := s.Z_pos
  plus := by
    obtain ⟨c,a,V,v,h⟩ := s.plus
    have d : V ∈ Label.dim 6 :=
      Submodule.mem_map.mpr ⟨_,Submodule.smul_mem _ c NameList.plusRaw_dim,
        (map_smul _ _ _).trans v.symm⟩
    refine ⟨c,a,V,v,fun i N => family_six _ _ d i N ?_⟩
    exact half_plus _ _ _ _ (phase_plus v) (h i N)

theorem derived_aligned : Aligned s.derived.zero :=
  family_phase (fun _ => halfTurnMean s.zero) (fun _ => mean_covariant s.zero_symm)
    (fun _ => (aligned_iff _).mpr (mean_quarter s.zero_symm))

theorem zero_regular : Regular s.derived.ordered0 := by
  unfold ordered0 source0
  rw [half_fixed s.derived_aligned]
  exact (family_reg _ _).rows _

theorem field_regular : Regular s.derived.ordered := by
  unfold ordered source
  split
  · exact s.zero_regular
  exact (family_reg _ _).rows _

theorem both_regular :
    Regular (ordinary s.derived.ordered) ∧ Regular (ordinary s.derived.ordered0) :=
  ⟨s.field_regular.ordinary,s.zero_regular.ordinary⟩

variable (l : Selection (ordinary s.derived.ordered) → Mixture)
  (o : Selection (s.derived.programme l).R → Moves) (r : ℕ)

theorem derivatives :
    ∀ G, LatticeOpen.Words (s.derived.programme l)
      (Jet.physical (s.derived.programme l) o) (s.derived.fields l r) G →
        FieldNodes.Derivatives (s.derived.programme l)
          ⟨opsOf (Jet.physical (s.derived.programme l) o),G⟩ :=
  Regular.goal (Y := s.derived.fields l r) o s.field_regular

end ExactContacts.Seed
