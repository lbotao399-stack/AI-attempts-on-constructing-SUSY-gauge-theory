import MovingWindows.Copy

/-! Combine the physical mean and the principal covariance along one raw ordered chart. The neighboring extension agrees with both literal functions. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix Filter Topology
open PhysicalWindows (Coordinate cell distance radius roster)
open ActualPhysicalWindowResidual851
open ColumnWeights (project)
open WeightedWindows (windowRate shell budget)
open LocalRows (tau tau_nn)
open AxialCopies (bond)
open OrderedLinks (ordered slots Actual)
open HeldChart (speed physical_motion domain argument haar)
open SourceWeights (moment)
open scoped Matrix.Norms.Operator ContDiff
variable {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D K ρ μ M B T R g : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J]
    (links : J ↪ Link (l*m)) (loc : I ↪ Coordinate (l*m)) (order : J × Fin 3 ≃ I)
    (s : Finset J) {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
    (same : ∀ i k, loc (order (i,k)) = (links i,k))
    (bound : ∀ i, tau P o (project (loc i)) ≤ L)

def amplitude (l N P : ℕ) (ρ μ M B : ℝ) :=
  let C := moment (windowRate ρ μ M B) (P*N)
  budget N ρ μ M B (shell l ρ μ M B) C

def Frame (N : ℕ) (t D L C B M T : ℝ)
    (A : (Fin n → ℝ) → Matrix I I ℝ) (b : (Fin n → ℝ) → J → Fin 3 → ℝ) : Prop :=
  Safe N 0 (N*D*L+1) (price M (C*B)) A ∧
  0 ≤ meanRate N D L C B T ∧ ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ i,
    speed N w t (meanRate N D L C B T) (fun y => b y i)

variable (ht : 0 < t) (hl : 0 ≤ L)
    (u : Actual l m N P o t D ρ μ M B T
      (Y ∘ ordered (slots (WindowLog.normalize t h)) V t)
      (a ∘ ordered (slots (WindowLog.normalize t h)) V t))

omit [DecidableEq J] in
include bound ht hl u in
theorem family (hr : radius l ρ μ M ≤ R) :
    let O := roster l m R (by linarith [PhysicalWindows.threshold_le hr])
    let C := moment (windowRate ρ μ M B) (P*N)
    let q := ordered (slots h) V 1
    ∃ A b, A =ᶠ[𝓝 0] restricted (Y ∘ q) O loc ∧
      b =ᶠ[𝓝 0] blocks (Y ∘ q) (a ∘ q) O loc order ∧
      Frame N (n:=n) t D L C (amplitude l N P ρ μ M B) M T A b := by
  intro O C q
  obtain ⟨_,U,j,e,f,pos,p⟩ := u
  rw [RatioDerivatives.rotations ht] at e f
  have v := WeightedWindows.physical p pos hr
  have hm := p.floor.trans p.high
  have hc := SourceWeights.moment_nn v.decay (P*N)
  have weight : ∀ i : Coordinate (l*m), 0 ≤ tau P o (project i) := fun _ => tau_nn
  obtain ⟨A,m,b⟩ := covariance v loc p.geometry p.rate hm weight bound hl
  have z := mean v loc order p.rate ht weight bound hl p.constant hc
  refine ⟨A,blocks U j O loc order,m.trans ?_,?_,b,z⟩
  · filter_upwards [e] with w ew
    simp only [restricted,q,ew,O]
  filter_upwards [e,f] with w ew fw
  funext i k
  simp only [blocks,WindowJets.center,q,ew,fw]

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.amplitude
#print axioms XuGap.MovingWindows.Frame
#print axioms XuGap.MovingWindows.family
