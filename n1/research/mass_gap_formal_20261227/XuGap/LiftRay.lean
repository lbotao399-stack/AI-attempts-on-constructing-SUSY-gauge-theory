import XuGap.ShortPieces

/-!
# One order on the annulus and the OPE tail

The product may be singular as the separation tends to zero.
Only the compact annulus needs a uniform polynomial bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}
variable (A : ShortExpansion S M)

variable {t K : ℝ} {U : H →L[ℂ] H}

theorem JointSpectrum.copy_growth (e : ∀ c, 0 < c → S.restore m U c = M c (-t)) :
    CoherentSlice S physicalUnit (fun c => M c (-t)) ∧
      SliceGrowth (fun c => M c (-t)) (m+m) (‖U‖*2^(m+m)) := by
  constructor
  · intro c d hc hd
    dsimp only
    rw [← e c hc,← e d (hc.trans_le hd)]
    exact S.restore_coherent m U hc hd
  refine ⟨by positivity,fun j => ?_⟩
  rw [← e _ (by positivity)]
  exact (S.restore_growth m U).poly j

theorem ShortExpansion.on_ray [CompleteSpace H] (h : AnnularCuts S M) :
    ∃ k : ℕ, A.order ≤ k ∧ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∃ D, Tendsto (S.dampedCut k (fun c => M c (-t))) atTop (𝓝 D) ∧
        (∀ c, 0 < c → S.restore k D c = M c (-t)) ∧ ‖D‖ ≤ C + ‖A.sumAt k t‖ := by
  obtain ⟨b,hb,y⟩ := A.small
  obtain ⟨m,K,w⟩ := h.bounds b hb
  let n := max m (A.order+A.order)
  let k := n+2
  have ha : A.order ≤ k := by unfold k n; omega
  refine ⟨k,ha,max (K + ∑' i, dampBill K n i) 1,fun t ht => ?_⟩
  rcases le_total t b with h₀|h₀
  · obtain ⟨p,q⟩ := w t ⟨ht,h₀⟩
    obtain ⟨D,u,r,z⟩ := (q.enlarge (le_max_left m (A.order+A.order)) le_rfl).realize p
    exact ⟨D,u,r,z.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))⟩
  obtain ⟨z,e⟩ := y t h₀
  obtain ⟨p,q⟩ := JointSpectrum.copy_growth e
  obtain ⟨D,u,r,_⟩ := (q.enlarge (le_max_right m _) le_rfl).realize p
  refine ⟨D,u,r,?_⟩
  have de : D = S.lower (k-A.order) (A.raw t) := by
    apply S.restore_ext k
    intro c hc
    rw [r _ hc,S.raise_to _ ha hc,e _ hc]
  rw [de,A.lower_raw,add_comm]
  exact (norm_add_le _ _).trans (add_le_add
    (((S.lower_cost _ _).trans z).trans (le_max_right _ _)) le_rfl)

#print axioms XuGap.JointSpectrum.copy_growth
#print axioms XuGap.ShortExpansion.on_ray

end XuGap
