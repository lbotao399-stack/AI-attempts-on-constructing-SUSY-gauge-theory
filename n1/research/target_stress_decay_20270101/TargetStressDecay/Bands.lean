import TargetStressDecay.LowTransfer
import TargetStressDecay.Point
import TargetStressDecay.Rapid

/-! Arbitrary decay on every component from one fixed transfer order. The low energy region is chosen independently for each sector. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

theorem bands {P : ℝ → Op} {T : ι → ℝ → Op} {F : κ → ℝ → Op}
    {a b u v A e : ℝ} {k N : ℕ} (p : Cuts P) (c : ∀ i, Compress P (T i))
    (he : 0 < e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (growth : ∀ x, 0 < x → height T x ≤ A * (1+x)^(5+k))
    (lim : Tendsto (scaled (height T) 5) (𝓝[>] 0) (𝓝 0))
    (resolution : Resolution T (height F) a b e)
    (ord : 24 < N) (summ : 2*(5+k) < N)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction P (height T) (F i (E/2)) u v E L N) :
    Rapid (height T) (5+k) := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+4 := ⟨N-4,by omega⟩
  obtain ⟨C,_,t⟩ := level_growth hA growth lim
  have ne : 0 < min e 1 := lt_min he zero_lt_one
  have sm : Resolution T (height F) a b (min e 1) :=
    fun E h w => resolution E h (le_trans w (min_le_left _ _))
  have lo := split_low (resolve ha hb (fun E _ => height_nonneg F E) sm)
  have hi := of_local (e := min e 1) (F := F) p (fun x _ => height_nonneg T x) hu hv
    (fun x h w => t x h (le_trans w (min_le_right _ _))) summ
    (fun E h w => loc E h (le_trans w (min_le_left _ _)))
  exact rapid (ha.trans (le_max_left _ _)) (high_cost_nonneg (by positivity) _)
    lo (high_summed hi (by positivity) summ) (by omega)
    (fun x _ => height_nonneg T x) (height_mono p c) growth (seed_of_limit ne lim)

theorem component {T : ι → ℝ → Op} {m : ℕ} (h : Rapid (height T) m) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ 1 → ∀ i, ‖T i E‖ ≤ C * E^(5+M) := by
  obtain ⟨C,v,d⟩ := small h M
  exact ⟨C,v,fun E u w i => (le_height T i E).trans (d E u w)⟩

end
end TargetStressDecay

#print axioms TargetStressDecay.bands
#print axioms TargetStressDecay.component
