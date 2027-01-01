import MovingRatios.Reserve

/-! Realize a joint marginal with a freely specified distinct tail event. Its threshold may differ from the displacement rate. -/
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
open Guarded (large embed)
open GroupedPaths (GaussianData)
variable {k : ℝ} (v : RatioWords.Marginal (Y V) O M k)
    {δ : ℝ} (hd : 0 < δ) (low : δ ≤ (β*(g:ℂ)^2).re)

def Data (β : ℂ) (K R : ℝ) (Q : Matrix I I ℝ) (S : Set (I → ℝ))
    (old : Finset J) (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    (f : Γ → (I → ℝ) → ℂ) :=
  GaussianData Q⁻¹ (β.re⁻¹ • Q) β K 2 (1/(4*K)) R 1 0 (embed order.toEmbedding old)
    (count ∘ (pair ∘ lab)) (x ∘ lab) f (fun _ => 1) S

omit [Fintype J] [DecidableEq J] in
include v hd low z e in
theorem data (rdy : Ready N P o V h Y a O β g loc (δ⁻¹*k) x)
    (old : Finset J) (event : ∀ y ∈ S, ∀ i ∈ old, large order.toEmbedding R y i) :
    Data lab order (β*(g:ℂ)^2) (δ⁻¹*k) R (restricted Y O loc V) S old x
      (selectedRatioMayer (Y V) O (a V) β g loc lab) := by
  have h := reserve loc lab z order e v hd low rdy old event
  have hc := h.cap
  rw [at_zero loc order e] at hc
  have m := (v.2 loc).1
  have pos := hd.trans_le low
  have eq : c₁.center = selectedRatioMayer (Y V) O (a V) β g loc lab :=
    funext fun i => funext (center loc lab z i)
  unfold Data
  rw [← z.1,← z.2.1,← eq]
  refine ⟨m.inv,pos,h.pos,?_,hc,h.tail,h.tilt,fun _ => KernelJets.count_nn _,c₁.nn,
    fun _ => KernelJets.count_row _,h.small,zero_le_one,
    fun y hy i => event y hy i.val i.property,fun i y _ => c₁.value i y,?_⟩
  · rw [smul_mul_assoc,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
    exact Matrix.nonsing_inv_mul _ m.det_pos.ne'.isUnit
  simp [GroupedPaths.scorePrice]

end
end XuGap.MovingRatios
#print axioms XuGap.MovingRatios.Data
#print axioms XuGap.MovingRatios.data
