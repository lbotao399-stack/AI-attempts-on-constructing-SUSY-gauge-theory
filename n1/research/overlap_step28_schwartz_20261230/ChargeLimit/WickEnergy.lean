import ChargeLimit.WickSquare
import ChargeLimit.ActiveTile

/-! Positive four-point witness. The two smearings do not depend on
the theory, on the current coefficients, or on which of the two
components excites the vacuum. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Wick
open Cells FromTarget
variable {T : QuantumTheory}

def signal (V : Kinematics T) (z y : ℂ) (β : Fin 2) : ℝ :=
  let B := currents V z y β
  ∑ α : Fin 2, let A := currents V z y α
    (excess (expectation V) (A.right (standard 11)) (A.left (standard 11))
      (B.left (tile standard)) (B.right (tile standard))).re +
    (excess (expectation V) (A.left (standard 11)) (A.right (standard 11))
      (B.left (tile standard)) (B.right (tile standard))).re

lemma signal_component (V : Kinematics T) (a : Supersymmetry T) (α : Fin 2)
    {A A' B B' : Op T} (ha : Adj A A') (hb : Adj B B')
    (h₁ : a.Q α (B (vacuum V)) = ((A*B+B*A) (vacuum V):T.H))
    (h₂ : a.Qstar α (B (vacuum V)) = ((A'*B+B*A') (vacuum V):T.H)) :
    (excess (expectation V) A' A B B').re + (excess (expectation V) A A' B B').re =
      ‖a.Qstar α (B (vacuum V))‖^2 + ‖a.Q α (B (vacuum V))‖^2 := by
  obtain ⟨hq,hs⟩ := a.vacuum α (vacuum V) rfl
  have he : expectation V (A*B+B*A) = 0 := by
    change ⟪(vacuum V:T.H),((A*B+B*A) (vacuum V):T.H)⟫_ℂ = 0
    rw [← h₁,← a.adjoint,hs,inner_zero_left]
  have he' : expectation V (A'*B+B*A') = 0 := by
    change ⟪(vacuum V:T.H),((A'*B+B*A') (vacuum V):T.H)⟫_ℂ = 0
    rw [← h₂,← inner_conj_symm,a.adjoint,hq,inner_zero_right,map_zero]
  rw [square V ha.symm hb he',square V ha hb he,h₁,h₂]

lemma signal_limits (V : SectorBase T) (a : Supersymmetry T) (α : Fin 2) (A B : Paired T)
    (L R : Current T) (hl : L.S 3 = A.left) (hr : R.S 3 = A.right)
    (hq : Represents L.J (a.Q α)) (hs : Represents R.J (a.Qstar α)) :
    (excess (expectation (kinBase V)) (A.right (standard 11)) (A.left (standard 11))
      (B.left (tile standard)) (B.right (tile standard))).re +
    (excess (expectation (kinBase V)) (A.left (standard 11)) (A.right (standard 11))
      (B.left (tile standard)) (B.right (tile standard))).re =
      ‖a.Qstar α (B.left (tile standard) (vacuum (kinBase V)))‖^2 +
      ‖a.Q α (B.left (tile standard) (vacuum (kinBase V)))‖^2 := by
  obtain ⟨hu,hv⟩ := a.vacuum α (vacuum (kinBase V)) rfl
  have h₁ := weak_tile V hq hu B.odd
  have h₂ := weak_tile V hs hv B.odd
  simp only [Current.J,hl] at h₁
  simp only [Current.J,hr] at h₂
  exact signal_component (kinBase V) a α (A.adj (standard 11)) (B.adj (tile standard)) h₁ h₂

theorem signal_eq (W : IsWightman T) (a : Supersymmetry T) (β : Fin 2) :
    signal (kin W) a.z a.y β = activated a (cell a β (vacuum (kin W))) := by
  let V := kin W
  let B := currents V a.z a.y β
  have hb : cell a β = B.left (tile standard) := rfl
  rw [hb]
  apply Finset.sum_congr rfl
  intro α _
  exact signal_limits (base W) a α (currents V a.z a.y α) B
    (direct (conservation a) α) (opposite V (conservation a) α) rfl rfl
    (direct_limit a α) (opposite_limit (base W) a α)

theorem signal_energy (W : IsWightman T) (a : Supersymmetry T) (β : Fin 2) :
    signal (kin W) a.z a.y β =
      4 * (⟪(cell a β (vacuum (kin W)):T.H),T.momentum 3 (cell a β (vacuum (kin W)))⟫_ℂ).re :=
  (signal_eq W a β).trans (Paper.test_energy T a _)

theorem positive_signal (W : IsWightman T) (a : Supersymmetry T) (hi : Connected (kin W)) :
    ∃ β, 0 < signal (kin W) a.z a.y β := by
  obtain ⟨β,hβ⟩ := active_energy W a hi
  exact ⟨β,(signal_eq W a β).symm ▸ hβ⟩

lemma PairedFree.silent {V : Kinematics T}
    (h : PairedFree (expectation V) (standard 11) (tile standard)) (z y : ℂ) (β : Fin 2) :
    signal V z y β = 0 := by
  have hm : mirror (standard 11) = standard 11 := by ext x; simp [standard_eq]
  apply Finset.sum_eq_zero
  intro α _
  let A := currents V z y α
  let B := currents V z y β
  exact congrArg₂ (fun r s : ℂ => r.re + s.re)
    (h.zero hm (real_tile _) A.oddStar A.odd B.odd B.oddStar)
    (h.zero hm (real_tile _) A.odd A.oddStar B.odd B.oddStar) |>.trans (add_zero _)

theorem not_paired_free (W : IsWightman T) (a : Supersymmetry T) (hi : Connected (kin W)) :
    ¬ PairedFree (expectation (kin W)) (standard 11) (tile standard) := by
  obtain ⟨β,hβ⟩ := positive_signal W a hi
  exact fun h => hβ.ne' (h.silent a.z a.y β)

end ChargeLimit.Physical.Wick
