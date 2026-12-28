import GridChoice

/-!
# Direct rank, reduced gap and separated readings for the single occupied graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}


theorem direct_trials {η a : ℝ} {M : Op n} {k : ℕ}
    (h : nearWord M k a)
    (up : ∀ u ∈ trialPlus n, ‖word k (seam (reference 0 n)) (asSite u)‖ ≤ η*‖u‖)
    (lo : ∀ u ∈ trialMinus n, ‖word k (seam (reference 0 n)) (asSite u)‖ ≤ η*‖u‖) :
    (∀ u ∈ trialPlus n, ‖onFields M u‖ ≤ (a+η)*‖u‖) ∧
    (∀ u ∈ trialMinus n, ‖u - onFields M u‖ ≤ (a+η)*‖u‖) := by
  have r (u : Fields n) (z : ‖word k (seam (reference 0 n)) (asSite u)‖ ≤ η*‖u‖) :
      ‖bandDirac M u‖ ≤ (a+η)*‖u‖ := by
    rw [add_mul,add_comm]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add z (h u))
  constructor
  · intro u hu
    rw [←band_plus _ _ (trial_plus n hu)]
    exact r u (up u hu)
  · intro u hu
    rw [←band_minus _ _ (trial_minus n hu)]
    exact r u (lo u hu)

theorem trial_margins {a η : ℝ} (pa : 0 ≤ a) (pe : 0 ≤ η)
    (price : (n:ℝ)*(a+η) ≤ t) (small : t ≤ 1/1024) :
    (n:ℝ)*a ≤ 1/1024 ∧ a+η ≤ 1/2 ∧ 2*(a+η) < 1/(6*(n:ℝ)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h := price.trans small
  have e := (le_mul_of_one_le_left (add_nonneg pa pe) hn).trans h
  refine ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pe)
    (Nat.cast_nonneg n)).trans h,by linarith only [e],?_⟩
  rw [lt_div_iff₀ (by positivity : 0 < 6*(n:ℝ))]
  linarith only [h]

theorem base_rank (d : Band U B)
    (six : finrank ℂ (trialPlus n) = 6) (two : finrank ℂ (trialMinus n) = 2)
    {η : ℝ} (hη : 0 ≤ η) (hs : η ≤ 1/2) (sep : 2*η < 1/(6*(n:ℝ)))
    (lp : ∀ u ∈ trialPlus n, ‖onFields d.F u‖ ≤ η*‖u‖)
    (hp : ∀ u ∈ (trialPlus n)ᗮ ⊓ physicalPlus n, ‖u‖ ≤ 6*(n:ℝ)*‖onFields d.F u‖)
    (hm : ∀ u ∈ (trialMinus n)ᗮ ⊓ (physicalPlus n)ᗮ, ‖u‖ ≤ 6*(n:ℝ)*‖u - onFields d.F u‖)
    (lm : ∀ u ∈ trialMinus n, ‖u - onFields d.F u‖ ≤ η*‖u‖) :
    finrank ℂ (occupied d.F) + 4 = finrank ℂ (physicalPlus n) := by
  have p : ∀ u, ((occupied d.F).orthogonalProjection u : Fields n) = onFields d.F u :=
    (band_graph d).1
  have a (u : Fields n) : ‖(occupied d.F).orthogonalProjection u‖ = ‖onFields d.F u‖ := by
    rw [←p]; rfl
  refine six_two_rank _ _ _ _ (trial_plus n) (trial_minus n) six two hη hs sep ?_ ?_ ?_ ?_
  · intro u hu
    rw [a]
    exact lower_rescale (hp u hu)
  · intro u hu
    rw [occupied_complement_norm _ p]
    exact lower_rescale (hm u hu)
  · intro u hu
    rw [a]
    exact lp u hu
  · intro u hu
    rw [occupied_complement_norm _ p]
    exact lm u hu

theorem band_estimates (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    finrank ℂ (occupied d.F) + 4 = finrank ℂ (physicalPlus n) ∧
    captures d.F K ∧
    (∀ u ∈ (physicalPlus n)ᗮ, s.ε/(96*(n:ℝ)) * ‖u‖ ≤ ‖u - onFields d.F u‖) := by
  obtain ⟨j,⟨k,side⟩,en,rn,late,large,orbit⟩ := g
  have e := s.shift.1
  have h : s.ε ≤ 1 := le_trans s.shift.2.1 (by norm_num)
  have even : Even n := ⟨2*k*K, by rw [side]; ring⟩
  obtain ⟨six,two,η,hη,sep,up,lo⟩ := word_trials e late even d.width
  have diff := occupied_difference d s.hD.le s.words s.hC.le s.edges ⟨e.le,h⟩ q
  obtain ⟨pos,price⟩ := settled_price s.hC.le s.hD.le e sep large
  have small := s.shift.2.2.2.1
  obtain ⟨cost,half,low⟩ := trial_margins pos hη price small
  obtain ⟨lp,lm⟩ := direct_trials diff up lo
  have hsum := add_nonneg pos hη
  obtain ⟨hp,hm⟩ := complement_both orbit even cost diff six two hsum low lp lm
  have rank := base_rank d six two hsum half low lp hp hm lm
  obtain ⟨proj,_,self,_⟩ := band_graph d
  have stay (u : Fields n) : ‖onFields d.F u - onFields d.F u‖ ≤ 0*‖u‖ := by simp
  rw [←zero_add (distancePrice B s.C s.D s.ε n + η)] at price
  refine ⟨rank,s.controls n en k K side j d.F ?_,?_⟩
  · intro u hu
    obtain ⟨hz,hu⟩ := (missing_iff _ proj u).mp hu
    exact plus_remainder stay lp price hsum small hp u hu hz
  · have res := (response_delay (2*B+s.D) s.ε e).choose_spec n rn d.F d.width
      (band_moved d s.hD.le s.words q)
    exact shifted_lower self stay lp lm price hsum s.shift hm res

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.direct_trials
#print axioms XuGap.MagneticGrid.trial_margins
#print axioms XuGap.MagneticGrid.base_rank
#print axioms XuGap.MagneticGrid.band_estimates
