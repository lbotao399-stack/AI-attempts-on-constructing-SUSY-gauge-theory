import VisibleModes.VisibleMargins

/-! Extend the compression by the identity on the high space.
Only a missed low direction makes its determinant vanish in this
argument. The inverse is taken in the extended nonnegative reals. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
local notation "R" => s.reference
local notation "a₀" => s.reference.spacing
open scoped ENNReal

def visible_det {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (E : Matrix I I ℂ) (B : Matrix J I ℂ) (G : Matrix I J ℂ) :=
  Matrix.det (1 - E + E * (G * B) * E)

theorem VisibleFamily.singular [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    {b c : ℝ} (hc : b ≤ c) (ω : Ω) (h : ω ∈ Y.hit b)
    {J : Type} [Fintype J] (B : Matrix J s.reference.slots ℂ) (hs : B.rank < n)
    (G : Matrix s.reference.slots J ℂ) :
    visible_det (visible_cut s (Y.draw.links ω) c) B G = 0 := by
  obtain ⟨_,i,_,_,a⟩ := Y.witness hr h1 b ω h
  obtain ⟨_,_,v,_,_,hx,_,hv⟩ := a B Nat.zero_lt_one hs
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
  · intro z
    exact hx (by rw [z,Matrix.mulVec_zero])
  · rw [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,(hv c hc).1,
      (hv c hc).2 G,sub_self,add_zero]

theorem visible_infinite {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {T : Set α} (ht : MeasurableSet T) (hp : 0 < ν.real T)
    (f : α → ℂ) (hf : ∀ ω ∈ T, f ω = 0) {p : ℝ} (hi : 0 < p) :
    (∫⁻ ω, (ENNReal.ofReal ‖f ω‖)^(-p) ∂ν) = ⊤ := by
  have hν : ν T ≠ 0 := by
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have l : T.indicator (fun _ => (⊤ : ℝ≥0∞)) ≤
      fun ω => (ENNReal.ofReal ‖f ω‖)^(-p) := by
    intro ω
    change T.indicator (fun _ => (⊤ : ℝ≥0∞)) ω ≤ (ENNReal.ofReal ‖f ω‖)^(-p)
    by_cases hw : ω ∈ T
    · rw [Set.indicator_of_mem hw,hf ω hw,norm_zero,ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (neg_neg_of_pos hi)]
    · rw [Set.indicator_of_not_mem hw]
      exact zero_le _
  have t := lintegral_mono (μ := ν) l
  rw [lintegral_indicator ht,lintegral_const,Measure.restrict_apply_univ,
    ENNReal.top_mul hν] at t
  exact top_unique t

theorem VisibleFamily.inverse [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    {b c : ℝ} (hc : b ≤ c) (hp : 0 < Y.seaLaw.real (Y.hit b))
    {J : Type} [Fintype J] (B : Ω → Matrix J s.reference.slots ℂ)
    (hs : ∀ ω ∈ Y.hit b, (B ω).rank < n) (G : Ω → Matrix s.reference.slots J ℂ)
    {p : ℝ} (hi : 0 < p) :
    (∫⁻ ω, (ENNReal.ofReal ‖visible_det (visible_cut s (Y.draw.links ω) c)
      (B ω) (G ω)‖)^(-p) ∂Y.seaLaw) = ⊤ :=
  visible_infinite Y.seaLaw (Y.hit_borel b) hp _
    (fun ω h => Y.singular hr h1 hc ω h (B ω) (hs ω h) (G ω)) hi

#print axioms XuGap.visible_det
#print axioms XuGap.VisibleFamily.singular
#print axioms XuGap.visible_infinite
#print axioms XuGap.VisibleFamily.inverse
end XuGap
