import ChargeLimit.Reality
import ChargeLimit.Covariance

/-! Covariance at a compact odd insertion. The comparison concerns
stable graded commutators, with no assumption on the vacuum energy. -/
noncomputable section
open Paper Filter Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {z y : ℂ} (V : Kinematics T) (a : X) (A : Spin)

lemma pull_adj {J K : Op T} (h : Adj J K) : Adj (pull V a A J) (pull V a A K) := by
  rw [pull,pull,mul_assoc]
  exact (undo_adj V a A).mul (h.mul (undo_adj V a A).symm)

lemma pull_mul (J K : Op T) : pull V a A J * pull V a A K = pull V a A (J*K) := by
  apply LinearMap.ext
  intro u
  simp only [pull,Module.End.mul_apply,act_undo]

theorem SpinLaw.odd {c : conserved T z y} (h : SpinLaw V c) (α : Fin 2)
    {G : Test → Op T} (ho : OddForm T G) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, δ (source c α n) (G f) (-1) = δ (transported V c a A α n) (G f) (-1) := by
  induction ho generalizing f with
  | zero => simp
  | field l hl => simpa only [hl,sign,if_true] using h a A α l f hf
  | add _ _ ih ik =>
    filter_upwards [ih hf,ik hf] with n hn kn
    rw [δ_add,δ_add _ _ _ (-1),hn,kn]
  | smul b _ ih =>
    filter_upwards [ih hf] with n hn
    rw [δ_scale,δ_scale _ _ (-1),hn]
  | conj _ ih =>
    apply ih
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]

theorem Frames.transport_star (z y : ℂ) (α : Fin 2) (f : Test) :
    ∑ β : Fin 2, star ((A⁻¹).val α β) • pull V a A (currentStar T z y 3 (Fin.castAdd 2 β) f) =
      ∑ μ, Frames.row A 3 μ • currentStar T z y μ (Fin.castAdd 2 α) (Frames.tilt a A f) := by
  have h₁ := Adj.sum Finset.univ fun (β : Fin 2) _ =>
    (pull_adj V a A (current_adj V z y 3 (Fin.castAdd 2 β) f)).smul ((A⁻¹).val α β)
  have h₂ := Adj.sum Finset.univ fun (μ : Fin 4) _ =>
    (current_adj V z y μ (Fin.castAdd 2 α) (Frames.tilt a A f)).smul (Frames.row A 3 μ)
  rw [Frames.transport_test] at h₁
  have hr (μ : Fin 4) : star (Frames.row A 3 μ) = Frames.row A 3 μ := by simp [Frames.row]
  simp only [hr] at h₂
  exact h₁.unique h₂

namespace Cells

lemma expectation_pull (J : Op T) : expectation V (pull V a A J) = expectation V J := by
  change ⟪(vacuum V:T.H),(undo V a A (J (act V a A (vacuum V))):T.H)⟫_ℂ = _
  rw [fixed,← undo_adj V a A _ _,fixed]
  rfl

lemma anti_pull (J K : Op T) : anti V (pull V a A J) (pull V a A K) = anti V J K := by
  rw [anti_eq,anti_eq,map_add,map_add,pull_mul,pull_mul,expectation_pull,expectation_pull]

lemma anti_linear {ι : Type*} [Fintype ι] (J : ι → Op T) (k : ι → ℂ) (K : Op T) :
    anti V (∑ i, k i • J i) K = ∑ i, k i * anti V (J i) K := by
  rw [anti_symm,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,anti_symm,smul_eq_mul]

end Cells
end ChargeLimit.Physical
