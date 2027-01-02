import MovingRatios.Realize

/-! The original principal matrix gives the reference covariance for the real part of the complex density. Incidence yields the required common quadratic reserve. -/
namespace XuGap.MovingRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
variable {I : Type} {O : NativeWindowRoster (Coordinate (l*m))}
    {σ α D₀ : ℝ} (loc : I ↪ Coordinate (l*m))
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
open RatioDerivatives (Small Estimate)
open KernelJets (count monomial Selection Variation Motion)
variable {H r : ℕ} {t₀ : ℝ}
    [Fintype I] [DecidableEq I] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
    {x : RatioLabel (Coordinate (l*m)) I → ℝ}
    (u : Ready N P o V h Y a O β g loc K x)
variable {c₁ : Selection Γ I N (0:Fin n → ℝ)}
    (z : Realizes loc lab N P o V h Y a O β g x c₁)
    {A : (Fin n → ℝ) → Matrix I I ℝ}
    {J : Type} [Fintype J] [DecidableEq J]
    {b : (Fin n → ℝ) → J → Fin 3 → ℝ} {S : Set (I → ℝ)}
    (links : J ↪ Link (l*m)) (order : J × Fin 3 ≃ I) (s : Finset J)
    {E₀ L C : ℝ}
    (e : MovingWindows.Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b)
    (motion : MovingWindows.Moving links order s N t g W D L C B M T E₀ β A b S V h)

open MovingWindows (restricted)
open Guarded (large)
variable {k : ℝ} (v : RatioWords.Marginal (Y V) O M k)
    {δ : ℝ} (hd : 0 < δ) (low : δ ≤ (β*(g:ℂ)^2).re)

omit [NeZero l] [NeZero m] [Fintype I] in
include v hd low in
theorem cap : ((δ⁻¹*k) • (1 : Matrix I I ℝ) - (β*(g:ℂ)^2).re⁻¹ • restricted Y O loc V).PosSemidef := by
  have p := ((v.2 loc).2.2).smul (inv_nonneg.mpr (hd.trans_le low).le)
  rw [smul_sub,smul_smul] at p
  exact RatioWords.loosen p (mul_le_mul_of_nonneg_right (inv_anti₀ hd low) v.1.le)

omit [NeZero l] [NeZero m] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype I] in
include e in
theorem at_zero : A 0 = restricted Y O loc V := by
  rw [e.1.eq_of_nhds,restricted,Function.comp_apply,OrderedLinks.center]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype I] in
include z e v hd low in
theorem reserve (rdy : Ready N P o V h Y a O β g loc (δ⁻¹*k) x)
    (old : Finset J) (event : ∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding R y i) :
    KernelJets.Support c₁ A (β*(g:ℂ)^2) (δ⁻¹*k) (1/(4*(δ⁻¹*k))) R order.toEmbedding old S := by
  have hk := v.1
  have p : 0 < δ⁻¹*k := by positivity
  refine ⟨p,?_,by positivity,by apply le_of_eq; field_simp; norm_num,?_,event⟩
  · rw [at_zero loc order e]
    exact cap loc v hd low
  intro i
  rw [z.1,z.2.1]
  simp only [Function.comp_apply,incidence]
  exact (rdy.1 lab).2.2 i

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.cap
#print axioms XuGap.MovingRatios.at_zero
#print axioms XuGap.MovingRatios.reserve
