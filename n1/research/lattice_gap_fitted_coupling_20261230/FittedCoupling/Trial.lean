import FittedCoupling.OnBox
import FittedCoupling.Scales
import XuGap.ActualStationaryTrialHistory948

/-!
# Supply the correction of the merged U03 TrialSource

The reset identity below is local and simultaneous. Its array and
scalar are both projections of the same reset result. The state at each
level retains the full walk from the microscopic starting point.
-/

noncomputable section

open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitReality948
open XuGap.ActualU03CauchyLine948 XuGap.ActualU03Ray948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948 XuGap.ActualU03SuperlogDelay948

namespace FittedCoupling

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [StarAddMonoid E] {c : Trial n} {r : Fin (n+1) → ℝ} {d : ℕ → ℝ}

/-- A canonical source when the lists themselves specify the reset.
Other implementations may differ outside their local domains. -/
def LocalArrays.source (B : LocalArrays E c r) : TrialSource n E where
  startup := B.start.labels.value
  reset j β v := ⟨(B.update j).labels.value (β, v), (B.read j).delta (β, v)⟩

/-- These are equations for one input of one step. They precede
iteration, the choice of a target and any fitted trajectory. -/
structure Presents (B : LocalArrays E c r) (T : TrialSource n E) : Prop where
  init : EqOn T.startup B.start.labels.value (slot c r (Fin.last n))
  step : ∀ j : Fin n, ∀ p ∈ input c r B.room j,
    T.reset j p.1 p.2 = ⟨(B.update j).labels.value p, (B.read j).delta p⟩

theorem canonical (B : LocalArrays E c r) : Presents B B.source :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Change only the indexing convention, from elapsed time to level. -/
def states {V : Type*} (T : TrialSource n V) (b : Trial n) (s : Fin (n+1)) :=
  T.array b (n - s.val)

variable {T : TrialSource n E}

/-- Comparison with the existing reverse-time recursion, including the
endpoint j = n-1 and the empty walk when n = 0. -/
theorem presents_follows (S : Schedule E c r d) (h : Presents S.toLocalArrays T) :
    Follows S (states T) T.delta where
  top b hb := by
    rw [states, Fin.val_last, Nat.sub_self]
    exact h.init hb
  edge j b hb := by
    have he := h.step j (incoming (states T) j b) hb
    have index : states T b j.succ = T.array b (n - 1 - j.val) := by
      unfold states
      rw [Fin.val_succ, show n - (j.val+1) = n - 1 - j.val by omega]
    have src : T.reset j (b j.succ) (T.array b (n - 1 - j.val)) =
        ⟨(S.update j).labels.value (incoming (states T) j b),
          (S.read j).delta (incoming (states T) j b)⟩ := by
      rw [← index]
      exact he
    constructor
    · change T.array b (n - j.val) = _
      rw [actual_array_step, src]
    · rw [actual_delta_step, src]

variable [CompleteSpace E] [NormedStarGroup E]

theorem correction_point (S : Schedule E c r d) (h : Presents S.toLocalArrays T)
    (j : ℕ) (hj : j < n) (b : Trial n) (hb : b ∈ tailBox j c r) :
    ‖T.delta b j‖ ≤ d j ∧ T.delta (conjugate b) j = star (T.delta b j) :=
  delta_point (presents_follows S h) ⟨j, hj⟩ hb

theorem correction_line (S : Schedule E c r d) (h : Presents S.toLocalArrays T)
    (j : ℕ) (hj : j < n) (b b' : Trial n) :
    DifferentiableOn ℂ (fun z => T.delta (ray b b' z) j)
      {z | ray b b' z ∈ tailBox j c r} :=
  delta_line (presents_follows S h) ⟨j, hj⟩ b b'

/-- One allowance C/S at each scale. Keep u, x and ℓ fixed when
applying this at different depths and periods. -/
theorem uniform_price (B : LocalArrays E c r) (h : Presents B T)
    (u : Costs) {x ℓ : ℝ} (hx : 0 < x) (hl : 0 < ℓ)
    (ha : ∀ j : Fin n, AtScale u (B.read j) (x + j.val * ℓ) ℓ)
    (j : ℕ) (hj : j < n) (b : Trial n) (hb : b ∈ tailBox j c r) :
    ‖T.delta b j‖ ≤ correction u.C (x + j * ℓ) :=
  (correction_point (fromLocalCosts B u hx hl ha) h j hj b hb).1

/-- Given a compatible fitted packet, the state remains admissible and
holomorphic on the whole open disk, and every pair is the physical
U03 step of T, even if the packet was extended by zero elsewhere. -/
theorem physical_states (P : OriginalFit n) (S : Schedule E P.c P.R P.d)
    (h : Presents S.toLocalArrays T) (m : Matches P T.delta)
    (hd : DifferentiableOn ℂ (solved P) (targetDisk P)) :
    (∀ s : Fin (n+1),
      Tracks (targetDisk P) (S.room s).domain (fun z => states T (solved P z) s)
        (fun z => states T (conjugate (solved P z)) s)) ∧
    ∀ z : ℂ, ‖z‖ ≤ P.r 0 / 8 → ∀ j : Fin n,
      T.physicalStep P.m j (solved P z j.succ, T.array (solved P z) (n - 1 - j.val)) =
        (solved P z j.castSucc, T.array (solved P z) (n - j.val)) := by
  refine ⟨fitted_states P (presents_follows S h) hd, ?_⟩
  intro z hz j
  have hfix := ((same_solution P m z hz (solved P z)).mpr rfl).2
  exact actual_physical_step T P.m P.x z (solved P z) hfix j

end FittedCoupling

#print axioms FittedCoupling.canonical
#print axioms FittedCoupling.presents_follows
#print axioms FittedCoupling.correction_point
#print axioms FittedCoupling.correction_line
#print axioms FittedCoupling.uniform_price
#print axioms FittedCoupling.physical_states
