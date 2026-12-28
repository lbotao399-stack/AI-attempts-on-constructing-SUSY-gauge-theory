import XuGap.GradientSum

/-!
# The quadratic bound of Xu §7 on a single spacetime sector

A finite maximum over the four translation generators pays for every
derivative order used in the proof. The transfer order is chosen only
after obtaining the global growth order of the point fields.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


def allCosts (k : ℕ) := Finset.univ.sup' Finset.univ_nonempty (fun j => chargeCost j k)

theorem cost_le_all (j : HookIdx) (k : ℕ) : chargeCost j k ≤ allCosts k :=
  Finset.le_sup' (fun j => chargeCost j k) (Finset.mem_univ j)

theorem allCosts_nonneg (k : ℕ) : 0 ≤ allCosts k :=
  (chargeCost_nonneg 0 k).trans (cost_le_all 0 k)

theorem radius_large {e : ℝ} (he : 0 < e) (hu : e ≤ 1) {l : ℕ} (hl : 2 ≤ l) (n : ℕ) :
    1 < radius e l n := by
  rw [radius,lt_div_iff₀ he,one_mul]
  exact hu.trans_lt (one_lt_pow₀ (by norm_num) (by omega))

variable (i : TripleIndex → ι) (W : StressSystem X.fields i)
  (hi : ∀ q, X.fields.conjugate (i q) = i q)

include W hi in
theorem ContinuumSector.physical_quadratic {K : ℝ} {m : ℕ}
    (w : DyadicGrowth (X.tensorFamily i) K m) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ 1 → ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ,
      magnitude (X.tensorGrad i) (band e (n+1)) ≤
        C * 2^(4*l + 8*n) * (magnitude (X.tensorFamily i) (band e n) *
          magnitude (X.tensorFamily i) (band e n)) / e^4 +
        T * (1/2:ℝ)^(44*l + 40*n) * e^6 := by
  let k := max 56 (2*m + 1)
  have hk : 2*m < k := by unfold k; omega
  have hk' : 48 ≤ k := by unfold k; omega
  refine ⟨2*allCosts 0,4*allCosts k*K^2*4^k,mul_nonneg (by norm_num)
    (allCosts_nonneg 0),?_⟩
  intro e he hu l hl n
  have hd : 0 ≤ band e (n+1) := by linarith [(band_range he (n+1)).1]
  have hh : band e (n+1) < band e n := sub_pos.mp (by rw [band_gap]; positivity)
  have hr := radius_large he hu hl n
  have hm := magnitude_nonneg (X.tensorFamily i) (band e n)
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  rintro ⟨j,p⟩ _
  refine (X.bracket_estimate i j p W hi w hd hh (band_range he n).2 hu hr hk
    (le_magnitude (X.tensorFamily i) (band e n))).trans (add_le_add ?_ ?_)
  · rw [radius_fourth]
    refine le_trans ?_ (le_of_eq (show 2*allCosts 0 * (2^(4*l+8*n) / e^4) *
      (magnitude (X.tensorFamily i) (band e n) * magnitude (X.tensorFamily i) (band e n))
        = _ from by ring))
    gcongr
    exact cost_le_all _ _
  · refine le_trans ?_ (shrinking_tail (C := allCosts k) (K := K)
      (allCosts_nonneg k) he hk' l n)
    have hr' := zero_lt_one.trans hr
    have hh' := sub_pos.mpr hh
    have hK := w.1
    gcongr
    exact cost_le_all _ _

def ContinuumSector.smallTensor : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0 : ℝ), magnitude (X.tensorFamily i) e ≤ δ*e^5

theorem ContinuumSector.low_growth (h : X.smallTensor i) :
    ∃ K m, DyadicGrowth (X.tensorFamily i) K m := by
  apply sector_growth (fun p => X.fields.form (i p))
  intro p
  obtain ⟨e,he,hb⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.mp (h 1 zero_lt_one))
  exact ⟨e,1,he,fun d hd hd' =>
    (le_magnitude (X.tensorFamily i) d p).trans (hb ⟨hd,hd'⟩)⟩

def ContinuumSector.transferSplit (e₀ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ E, 0 < E → E ≤ e₀ → ∀ m : ℕ,
    magnitude (X.tensorFamily i) E ≤ C * (E^5 * (1/2:ℝ)^(3*m) +
      2^(2*m) * magnitude (X.tensorGrad i) E / E)

include W hi in
theorem ContinuumSector.estimates_of_split (h : X.smallTensor i) {e₀ : ℝ}
    (he₀ : 0 < e₀) (h0 : e₀ ≤ 1) (split : X.transferSplit i e₀) :
    BandEstimates S.cut (X.tensorFamily i) (X.tensorGrad i) e₀ := by
  obtain ⟨K,m,hg⟩ := X.low_growth i h
  obtain ⟨C,T,hC,hq⟩ := X.physical_quadratic i W hi hg
  obtain ⟨B,hs⟩ := split
  refine ⟨fun x _ => (S.cut_band x).contraction,
    fun p _ _ _ hxy => (physicalPoint_nested (X.fields.form (i p)) hxy 0).symm,
    ?_,max C B,T,hC.trans (le_max_left _ _),?_,?_⟩
  · intro δ hδ
    obtain ⟨e,he,hs'⟩ := ((h δ hδ).and (Ioc_mem_nhdsGT he₀)).exists
    exact ⟨e,hs'.1,hs'.2,he⟩
  · intro E he hu l
    have hG := magnitude_nonneg (X.tensorGrad i) E
    exact (hs E he hu l).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hG) he.le)))
  · intro e he hu l hl n
    have hd := magnitude_nonneg (X.tensorFamily i) (band e n)
    refine (hq e he (hu.trans h0) l hl n).trans ?_
    gcongr
    exact le_max_left _ _

include W hi in
theorem ContinuumSector.gap_of_split (h : X.smallTensor i) {e₀ : ℝ}
    (he₀ : 0 < e₀) (h0 : e₀ ≤ 1) (split : X.transferSplit i e₀) :
    ∃ d : ℝ, 0 < d ∧ S.HP d = 0 ∧
      LinearMap.range (S.cut d).toLinearMap =
        Submodule.span ℂ ({(X.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  X.gap_of_bands i hi W.inputs h0 (X.estimates_of_split i W hi h he₀ h0 split)

#print axioms XuGap.cost_le_all
#print axioms XuGap.allCosts_nonneg
#print axioms XuGap.radius_large
#print axioms XuGap.ContinuumSector.physical_quadratic
#print axioms XuGap.ContinuumSector.low_growth
#print axioms XuGap.ContinuumSector.estimates_of_split
#print axioms XuGap.ContinuumSector.gap_of_split

end XuGap
