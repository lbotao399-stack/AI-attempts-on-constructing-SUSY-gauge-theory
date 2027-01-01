import XuGap.CenterSum
import XuGap.FieldShell

/-!
# Xu §6. The centered scalar from a single chiral variation

The odd orbit here is the retained component of the descendant,
of weight 3/2. No even weight-one transformation of the scalar
is used.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A : Momentum → H →L[ℂ] H} {E K τ : ℝ} {v : Momentum}

structure ScalarDirection (E K : ℝ) (v : Momentum) (A : Momentum → H →L[ℂ] H) where
  Q : H →L[ℂ] H
  B : Momentum → H →L[ℂ] H
  bound : ‖Q‖ ≤ 2*√E
  regular : RegularBand B
  deriv : ∀ x, HasLineDerivAt ℝ A (bandAct Q true (B x)) x v
  odd : OddBoost E (3/2) K B

theorem scalar_divided (a : ScalarDirection E K v A) (ha : RegularBand A)
    (he : 0 < E) (hu : E ≤ 1) (ht : 0 < τ) {R : ℝ} (hr : 0 < R)
    {g d : 𝓢(Momentum, ℂ)} (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k)
    (hs : ∀ k, d k ≠ 0 → ‖k‖ ≤ R) :
    ‖shellRead g τ A‖ ≤ 4 * oddPatchCost d K R * E^2 * √(τ/E) := by
  have h := bandAct_bound a.bound true (a.odd.bound he hu ht hr hs)
  rw [← a.regular.read_act, shell_derivative_norm ha (a.regular.act _ _) a.deriv ht hd,
    mul_assoc 4, show (3:ℝ)/2+1 = 1+1/2+1 by norm_num,even_power he ht,
    show (1:ℝ)+1 = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  apply le_of_mul_le_mul_left _ ht
  exact h.trans_eq (by ring)

variable {α : Type*} {e : α → ℝ} {σ : α → Momentum → H →L[ℂ] H}

theorem scalar_angular (he : ∀ p, 0 < e p) (hu : ∀ p, e p ≤ 1)
    (ha : ∀ p, RegularBand (σ p))
    (h : ∀ z, ∃ K : ℝ, ∀ p, Nonempty (ScalarDirection (e p) K (unitNull z) (σ p)))
    (χ : CompactTransfer) (ho : 0 ∉ tsupport χ.f) :
    ∃ C : ℝ, ∀ p, ∀ τ : ℝ, 0 < τ →
      ‖shellRead χ.test τ (σ p)‖ ≤ C * (e p)^2 * √(τ/e p) := by
  obtain ⟨r,g,S,hg,hf⟩ := angular_cover 1 1 χ ho
  have hi (i : Fin r) : ∃ C : ℝ, ∀ p, ∀ τ : ℝ, 0 < τ →
      ‖shellRead (g i).test τ (σ p)‖ ≤ C * (e p)^2 * √(τ/e p) := by
    let z := (S i).z 0
    have hv : ∀ k ∈ tsupport (g i).f, ⟪k,unitNull z⟫_ℝ ≠ 0 :=
      fun k hk => unitNull_nonzero (Set.mem_iInter.mp (hg i hk).2 0)
    obtain ⟨R,hR⟩ := (g i).patch _ hv
    obtain ⟨K,hK⟩ := h z
    obtain ⟨d,hd,hs⟩ := patch_divide (g i) _ hv
    refine ⟨4*oddPatchCost d K R,fun p τ ht => ?_⟩
    obtain ⟨u⟩ := hK p
    exact scalar_divided u (ha p) (he p) (hu p) ht hR.pos hd
      (fun k hk => hR.bdd k (hs k hk))
  choose C hC using hi
  refine ⟨∑ i, C i,fun p τ ht => ?_⟩
  rw [shellRead_pieces (ha p) τ χ g hf,Finset.sum_mul,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i p τ ht)

variable {D : Type*} [AddCommGroup D] [Module ℂ D] {T : α → VacuumTranslations H}
  {G : α → EnergyPieces D H} {F : ∀ p, PointForm (G p)}

theorem scalar_centered (he : ∀ p, 0 < e p) (hu : ∀ p, e p ≤ 1)
    (a : ∀ p, CenteredBand (T p) (F p) (σ p)) (b : ∀ p, TransferBand (e p) (σ p))
    (h : ∀ z, ∃ K : ℝ, ∀ p, Nonempty (ScalarDirection (e p) K (unitNull z) (σ p))) :
    ∃ M : ℝ, ∀ p, ‖σ p 0‖ ≤ M * (e p)^2 ∧
      Tendsto (fun i => shellRead centerTest.test (shrinkingTransfer (e p) i) (σ p))
        atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := scalar_angular he hu (fun p => (a p).regular) h centerRing centerRing_zero
  refine ⟨C / (1-(1/4:ℝ)^((1:ℝ)/2)),fun p => ?_⟩
  have hb (τ : ℝ) (ht : 0 < τ) (_ : τ ≤ e p) :
      ‖shellRead centerRing.test τ (σ p)‖ ≤ C*(e p)^2*(τ/e p)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact hC p τ ht
  obtain ⟨ht,hb'⟩ := (a p).sum (b p) (he p) (by norm_num : (0:ℝ) < 1/2) hb
  rw [div_mul_eq_mul_div]
  exact ⟨hb',ht⟩

end XuGap
