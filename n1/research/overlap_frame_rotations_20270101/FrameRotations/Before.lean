import FrameRotations.Early

/-! Exact matching implies both tests at once. The comparison also follows from any moving rotation family before the shell, sizes and variations are known. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open LatticeGap.Xi
namespace FrameRotations

variable {P : Programme} {T : Theory}

theorem of_equivalence (l : LabelRotations T) (d : ChargeSquare.RotationData T) :
    ∀ N, Approx l N := by
  intro N ε h
  obtain ⟨e,a⟩ := d N
  have t (k : K) : MatchesAt l N e k ε := by
    intro j
    let x := Module.finBasis ℂ (freeM.X N) j
    have b := a k.1 (e.symm x) (action l N k.1 (e.symm x)) rfl
    rw [e.apply_symm_apply] at b
    change ‖e (action l N k.1 (e.symm x)) - freeM.rot N k.1 x‖ ≤ ε
    rw [b,sub_self,norm_zero]
    exact h.le
  exact ⟨e,t first,t second⟩

theorem euclidean_iff (P : Programme) : Euclidean P ↔ ChargeSquare.RotationComparison P :=
  ⟨before_square,fun r s e l => of_equivalence l (r s e l)⟩

theorem from_moving
    (m : ∀ s : Selection P.R, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T →
      ∃ F : Frame freeM (P.limit s).T, Limit F) :
    ChargeSquare.RotationComparison P := by
  intro s e l
  obtain ⟨F,f⟩ := m s e l
  exact same l f

end FrameRotations

#print axioms FrameRotations.of_equivalence
#print axioms FrameRotations.euclidean_iff
#print axioms FrameRotations.from_moving
