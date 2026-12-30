import SelectedSector.RawHistory

/-! Start from the common microscopic input. On descent, first
establish the next equation of the shorter box, then use it at the
following step. Equality of the corrections for arbitrary trial
vectors is not required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03UniformFit948 ActualU03TrajectoryResponse948

variable {X U : Type*} {M : Plateaus} {i n K l : ℕ} {κ : ℝ}
variable {H : RawHistory X U} {P : OriginalFit n} {Q : OriginalFit (n+K)}

theorem RawHistory.descend (hl : M.L₁ = 3^l)
    (hP : H.computes M κ (i+l*K) P) (hQ : H.computes M κ i Q)
    {b : Trial (n+K)} (hb : b ∈ box Q.c Q.R) (hr : conjugate b = b)
    (ha : restrictFit n K b ∈ box P.c P.R) (hf : consecutive Q b) :
    consecutive P (restrictFit n K b) := by
  obtain ⟨Y,hY,sY⟩ := hP _ ha (restrict_real hr)
  obtain ⟨Z,hZ,sZ⟩ := hQ _ hb hr
  have step (s : Fin (n+1)) : Y s = Z (sharedLevel K s) ∧
      ∀ j : Fin n, s.val ≤ j.val →
        restrictFit n K b j.castSucc = predicted P (restrictFit n K b) j := by
    induction s using Fin.reverseInduction with
    | last =>
      rw [shared_last,hY,hZ,M.sites_shift hl,Nat.add_comm K n,restrictFit,shared_last]
      exact ⟨rfl,fun j hj => False.elim ((Nat.not_le_of_lt j.isLt) hj)⟩
    | cast j ih =>
      have hp := sY j (fun k hk => ih.2 k hk)
      have hq := sZ (sharedStep K j) (fun k _ => hf k)
      rw [shared_succ,shared_cast] at hq
      rw [M.atStep_shift hl,ih.1] at hp
      have he := PairedStep.unique _ hp hq
      refine ⟨he.1,?_⟩
      intro k hk
      rw [Fin.coe_castSucc] at hk
      rcases hk.eq_or_lt with e|e
      · have eq : j = k := Fin.ext e
        subst k
        exact (hf (sharedStep K j)).trans he.2.symm
      · exact ih.2 k e
  exact fun j => (step 0).2 j (Nat.zero_le _)

#print axioms XuGap.SelectedSector.RawHistory.descend
end XuGap.SelectedSector
