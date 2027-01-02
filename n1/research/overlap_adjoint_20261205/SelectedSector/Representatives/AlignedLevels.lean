import SelectedSector.RayTangent
import SelectedSector.FitResponse

/-! Suffix comparison, Division periods §§1–2. Shared levels are
indexed from the same fine end. K extra steps occur at the coarse end. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
open ActualU03FitReality948
variable {n K : ℕ} {P : OriginalFit n} {Q : OriginalFit (n+K)}

def sharedLevel (K : ℕ) (s : Fin (n+1)) : Fin (n+K+1) :=
  ⟨K+s.val,by omega⟩

def restrictFit (n K : ℕ) (b : Trial (n+K)) : Trial n :=
  fun s => b (sharedLevel K s)

/-- Common stationary increments and common correction law on overlapping
real trial boxes. These hypotheses concern inputs, before solving. -/
structure AlignedLevels (P : OriginalFit n) (Q : OriginalFit (n+K)) : Prop where
  base : P.x = Q.x
  stationary : ∀ j < n, P.m j = Q.m (K+j)
  widths : ∀ s ≤ n, Q.r (K+s) ≤ 2 * P.r s
  delay : ‖∑ j ∈ Finset.range K, Q.m j‖ ≤ P.r 0/2
  common : ∀ b ∈ box Q.c Q.R, conjugate b = b →
    restrictFit n K b ∈ box P.c P.R → ∀ j < n,
    P.delta (restrictFit n K b) j = Q.delta b (K+j)

theorem AlignedLevels.center (h : AlignedLevels P Q) (s : Fin (n+1)) :
    Q.c (sharedLevel K s) = P.c s - ∑ j ∈ Finset.range K, Q.m j := by
  have e : ∑ j ∈ Finset.range s.val, P.m j = ∑ j ∈ Finset.range s.val, Q.m (K+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h.stationary j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ s.isLt))
  simp only [OriginalFit.c,centers,sharedLevel,Finset.sum_range_add,h.base,e]
  abel

theorem AlignedLevels.inside (h : AlignedLevels P Q) {z : ℂ} (hz : ‖z‖ ≤ Q.r 0/8) :
    restrictFit n K (solved Q z) ∈ box P.c P.R := by
  obtain ⟨hb,he⟩ := solved_spec Q z hz
  intro s
  have hu := fit_slack Q hb hz (sharedLevel K s)
  rw [he,h.center] at hu
  have hw := h.widths s.val (Nat.le_of_lt_succ s.isLt)
  have hm := P.mono 0 s.val (Nat.zero_le _)
  let M := ∑ j ∈ Finset.range K, Q.m j
  have eq : restrictFit n K (solved Q z) s - P.c s =
      solved Q z (sharedLevel K s) - (P.c s - M) - M := by
    unfold restrictFit
    abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  change _ ≤ P.r s.val
  refine (add_le_add hu h.delay).trans ?_
  change Q.r 0/8 + (Q.r (K+s.val)-Q.r 0)/4 + P.r 0/2 ≤ P.r s.val
  linarith only [Q.pos 0,hw,hm]

theorem AlignedLevels.restrict (h : AlignedLevels P Q) {y z : ℂ}
    (hy : ‖y‖ ≤ P.r 0/8) (hz : ‖z‖ ≤ Q.r 0/8)
    (hr : conjugate (solved Q z) = solved Q z)
    (h₀ : solved Q z (sharedLevel K (0 : Fin (n+1))) = P.x + y) :
    restrictFit n K (solved Q z) = solved P y := by
  obtain ⟨hb,he⟩ := solved_spec Q z hz
  have hd := h.common _ hb hr (h.inside hz)
  refine (actual_fit P y hy).unique ⟨h.inside hz,?_⟩ (solved_spec P y hy)
  funext s
  have e : ∑ j ∈ Finset.range s.val, P.delta (restrictFit n K (solved Q z)) j =
      ∑ j ∈ Finset.range s.val, Q.delta (solved Q z) (K+j) := by
    exact Finset.sum_congr rfl fun j hj =>
      hd j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ s.isLt))
  have e₀ := (congrFun he (sharedLevel K (0 : Fin (n+1)))).trans h₀
  rw [phi,h.center] at e₀
  simp only [sharedLevel,Fin.val_zero,add_zero] at e₀
  have ec : P.c 0 = P.x := by simp [OriginalFit.c,centers]
  rw [ec,h.base] at e₀
  have es := congrFun he (sharedLevel K s)
  rw [phi,h.center] at es
  change P.c s - _ + z + ∑ j ∈ Finset.range (K+s.val), Q.delta (solved Q z) j = _ at es
  rw [Finset.sum_range_add] at es
  rw [phi,e,restrictFit,← es]
  linear_combination -e₀

#print axioms XuGap.SelectedSector.sharedLevel
#print axioms XuGap.SelectedSector.restrictFit
#print axioms XuGap.SelectedSector.AlignedLevels
#print axioms XuGap.SelectedSector.AlignedLevels.center
#print axioms XuGap.SelectedSector.AlignedLevels.inside
#print axioms XuGap.SelectedSector.AlignedLevels.restrict
end XuGap.SelectedSector
