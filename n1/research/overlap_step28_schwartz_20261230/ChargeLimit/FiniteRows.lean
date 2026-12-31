import ChargeLimit.FiniteReadout

/-! Finite signed tests for the invariant projection bound. Each
resolution uses the same regulator for the two Gram squares and for
all words in both of them. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.GNS
open Physical Ordered
variable {k : ℕ}

lemma entry_continuous (u v : Word) : Continuous (fun m => entry m u v) := by
  induction u generalizing v with
  | nil => exact continuous_apply v
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [entry]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ih _)

lemma gram_continuous (u v : Formal) : Continuous (fun m => gram (entry m) u v) := by
  simp only [gram,Finsupp.sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (entry_continuous i j)

lemma square_continuous (v : Formal) : Continuous (fun m => square m v) :=
  Complex.continuous_re.comp (gram_continuous v v)

lemma residual_continuous (B : TestFamily) (l : Fin k → Paper.Field) (M d : ℕ)
    (u : RowInput B k) (n j : ℕ) : Continuous (residual B l M d u n j) :=
  (square_continuous _).sub (continuous_const.mul (square_continuous _))

end ChargeLimit.GNS
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS
variable (B : TestFamily) {P : ∀ k, Patch k} {L : Regulators}

def FiniteRows (P : ∀ k, Patch k) (L : Regulators) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Paper.Field), ∃ M d : ℕ,
    ∀ (u : RowInput B k) (r : ℕ), ∃ n j : ℕ,
      Ceiling L (evaluate P (residual B l M d u n j)) (node r)

theorem finite_rows_iff (h : Sampled P L) :
    FiniteRows B P L ↔ CountedVacuum B (decoded P L) := by
  constructor
  · intro hv k l
    obtain ⟨M,d,hc⟩ := hv l
    refine ⟨M,d,fun u r => ?_⟩
    have ht : Tendsto node atTop (nhds 0) := node_tendsto.mono_right nhdsWithin_le_nhds
    obtain ⟨s,hs⟩ := (ht.eventually (gt_mem_nhds (node_pos r))).exists
    obtain ⟨n,j,hj⟩ := hc u s
    exact ⟨n,j,((h.readout (residual_continuous B l M d u n j)).upper hj).trans_lt hs⟩
  intro hv k l
  obtain ⟨M,d,hc⟩ := hv l
  refine ⟨M,d,fun u r => ?_⟩
  obtain ⟨n,j,hj⟩ := hc u r
  exact ⟨n,j,(h.readout (residual_continuous B l M d u n j)).below hj⟩

lemma FiniteRows.along {B : TestFamily} (h : FiniteRows B P L) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) : FiniteRows B P (L.along σ) := by
  intro k l
  obtain ⟨M,d,hc⟩ := h l
  refine ⟨M,d,fun u r => ?_⟩
  obtain ⟨n,j,hj⟩ := hc u r
  exact ⟨n,j,hj.along hσ⟩

end ChargeLimit.Reconstruction
