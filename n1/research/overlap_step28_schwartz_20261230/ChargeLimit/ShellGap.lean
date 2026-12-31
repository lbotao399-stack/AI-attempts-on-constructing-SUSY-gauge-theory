import ChargeLimit.ChamberCover

/-! A single physical time gap works for all pairs on a compact
part of the strict time chamber, including orders zero and one. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

def SpaceGap (K : Set (Points k)) (δ : ℝ) :=
  ∀ x ∈ K, ∀ i j, i ≠ j → δ ≤ |x i 3 - x j 3|

variable {K : Set (Points k)}

lemma positive_gap (ho : K ⊆ chamber k) {x : Points k} (hx : x ∈ K)
    {i j : Fin k} (h : i ≠ j) : 0 < |x i 3 - x j 3| := by
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  rcases lt_or_gt_of_ne h with hl|hl
  · exact (ho hx i j hl).ne'
  exact (ho hx j i hl).ne

theorem gap (hc : IsCompact K) (ho : K ⊆ chamber k) :
    ∃ δ : ℝ, 0 < δ ∧ SpaceGap K δ := by
  have he (i j : Fin k) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      i ≠ j → δ ≤ |x i 3 - x j 3| := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ _ h' => (h' h).elim
    rcases K.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne
      (f:=fun x => |x i 3 - x j 3|) (by fun_prop)
    filter_upwards [(gt_mem_nhds (positive_gap ho hx h) : Set.Iio _ ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds] with δ hd
    exact fun z hz _ => hd.le.trans (hmin hz)
  have ha := eventually_all.mpr fun i => eventually_all.mpr (he i)
  obtain ⟨δ,hd,hh⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and ha).exists
  exact ⟨δ,hd,fun x hx i j => hh i j x hx⟩

theorem box (hc : IsCompact K) :
    ∃ R : ℝ, ∀ x ∈ K, ∀ i, |x i 3| ≤ R := by
  obtain ⟨r,hr⟩ := hc.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ⟨r,fun x hx i => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (x i) 3).trans ((norm_le_pi_norm x i).trans (hr _ hx))

end ChargeLimit.Separated
