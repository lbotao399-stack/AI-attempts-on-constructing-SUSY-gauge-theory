import XuGap.Sprint78GapPrice

/-!
# Apply the paired response to the actual BandCount graph

The estimates up to base_rank use the unshifted comparison exactly
as in BandCount. The diagonal test uses the shifted comparison.
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

def bandBounds (M : Op n) (t h : ℝ) : Prop :=
  let P := physicalPlus n
  let Z := missing M
  let A := trialPlus n
  (∀ w ∈ Pᗮ, h * ‖w‖ ≤ ‖w - onFields M w‖) ∧
  (∀ x ∈ Zᗮ, h * ‖x‖ ≤ ‖bandDirac M x‖) ∧
  occupied M ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (bandDirac M) = Z ∧
  finrank ℂ Z = 4 ∧ finrank ℂ (lost A Z) = 2 ∧
  (∀ x ∈ (lost A Z)ᗮ ⊓ A, ‖x‖^2 ≤ (1 + (6*t)^2) * ‖pr Z x‖^2)

theorem original_tests (s : Selection) (readyNow : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    let P := physicalPlus n
    let F := occupied d.F
    let t := (1+s.D*s.C)*s.ε
    finrank ℂ (trialPlus n) = 6 ∧ finrank ℂ F + 4 = finrank ℂ P ∧
    (∀ w ∈ (trialPlus n)ᗮ ⊓ P, ‖w‖ ≤ 6*(n:ℝ)*‖pr F w‖) ∧
    (∀ w ∈ (trialMinus n)ᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*(n:ℝ)*‖pr Fᗮ w‖) ∧
    (∀ b ∈ trialMinus n, (n:ℝ)*‖pr Fᗮ b‖ ≤ t*‖b‖) ∧
    (∀ p ∈ trialPlus n, (n:ℝ)*‖pr F p‖ ≤ t*‖p‖) := by
  obtain ⟨_,⟨k,side⟩,_,_,late,large,orbit⟩ := readyNow
  have e := s.shift.1
  have h : s.ε ≤ 1 := le_trans s.shift.2.1 (by norm_num)
  have even : Even n := ⟨2*k*K, by rw [side]; ring⟩
  obtain ⟨six,two,η,hη,sep,up,lo⟩ := word_trials e late even d.width
  have diff := occupied_difference d s.hD.le s.words s.hC.le s.edges ⟨e.le,h⟩ q
  obtain ⟨pos,price⟩ := settled_price s.hC.le s.hD.le e sep large
  obtain ⟨cost,half,low⟩ := trial_margins pos hη price s.shift.2.2.2.1
  obtain ⟨lp,lm⟩ := direct_trials diff up lo
  have hsum := add_nonneg pos hη
  obtain ⟨hp,hm⟩ := complement_both orbit even cost diff six two hsum low lp lm
  have rank := base_rank d six two hsum half low lp hp hm lm
  have proj : pr (occupied d.F) = onFields d.F := LinearMap.ext (band_graph d).1
  refine ⟨six,rank,?_,?_,?_,?_⟩
  · simpa only [proj] using hp
  · simpa only [pr_other,proj] using hm
  · intro b hb
    rw [pr_other,proj]
    exact (mul_le_mul_of_nonneg_left (lm _ hb) (Nat.cast_nonneg n)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right price (norm_nonneg _))
  · intro p hp'
    rw [proj]
    exact (mul_le_mul_of_nonneg_left (lp _ hp') (Nat.cast_nonneg n)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right price (norm_nonneg _))

/-- Test either diagonal at its measured weight and error, before
specializing the price. There is no gap or rank premise. -/
theorem priced_band (s : Selection) (readyNow : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (i : Fin 2) (hr : 0 < ‖reader n i‖) {δ σ g : ℝ}
    (err : (n:ℝ)*‖bandDirac d.F (initial n i) - signal n s.ε • sample n (neutralResponse i)‖ ≤ δ)
    (hs : 0 ≤ σ)
    (read : σ ≤ Real.sqrt 2 * s.ε / 2 * ‖reader n i‖ - δ - 6*((1+s.D*s.C)*s.ε)^2)
    (hg : 0 < g) (lt : g < 1/6)
    (price : g^2 * (1 + 36*((1+s.D*s.C)*s.ε)^2 - 36*g^2) ≤ σ^2) :
    bandBounds d.F ((1+s.D*s.C)*s.ε) (g/n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  obtain ⟨six,rank,hp,hm,lm,lp⟩ := original_tests s readyNow d q
  have diag := diagonal_receiver d s.shift.1 s.shift.2.2.1 hm lm lp i hr err
  have opp := priced_gap hn (trial_minus n) hm lm
    (fun b hb => (mul_le_mul_of_nonneg_right read (norm_nonneg b)).trans (diag b hb))
    hg lt hs price
  have pos : 0 < g/n := by positivity
  have cap : g/n ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨ker,four⟩ := four_zero_count pos opp rank
  rw [ker] at four
  have act := band_binding (physicalPlus n) (occupied d.F) (onFields d.F)
    (bandDirac d.F) (band_graph d).1 (band_action d.F)
  have proj : pr (occupied d.F) = onFields d.F := LinearMap.ext (band_graph d).1
  unfold bandBounds
  rw [act]
  refine ⟨?_,(overlap_full_gap pos cap opp).2,full_minus pos opp,ker,four,
    trial_plus_gram (trial_plus n) six four hp lp⟩
  simpa only [pr_other,proj] using opp

/-- The original smallShift absorbs the geometric price. -/
theorem band_from_weight (s : Selection) (readyNow : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (i : Fin 2) (hr : 0 < ‖reader n i‖) {δ a : ℝ}
    (err : (n:ℝ)*‖bandDirac d.F (initial n i) - signal n s.ε • sample n (neutralResponse i)‖ ≤ δ)
    (ha : 0 < a) (ha1 : a ≤ 1) (lt : a*s.ε < 1/6)
    (weight : (a+1/64)*s.ε ≤ Real.sqrt 2 * s.ε / 2 * ‖reader n i‖ - δ) :
    bandBounds d.F ((1+s.D*s.C)*s.ε) (a*s.ε/n) := by
  obtain ⟨he,_,ht,cap,small⟩ := s.shift
  obtain ⟨price,hs⟩ := shift_price he ht cap small ha ha1
  exact priced_band s readyNow d q i hr err hs (sub_le_sub weight le_rfl)
    (mul_pos ha he) lt price

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.bandBounds
#print axioms XuGap.Sprint78.original_tests
#print axioms XuGap.Sprint78.priced_band
#print axioms XuGap.Sprint78.band_from_weight
