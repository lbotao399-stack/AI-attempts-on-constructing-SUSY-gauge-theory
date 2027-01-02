import MovingWindows.Family

/-! At one physical marginal, all protected readings on the chosen links are fixed group elements simultaneously. The other Gaussian blocks do not move. -/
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

variable {S : Set (I → ℝ)} {C E₀ : ℝ}
    {A : (Fin n → ℝ) → Matrix I I ℝ} {b : (Fin n → ℝ) → J → Fin 3 → ℝ}
    (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (hg : 0 < g) (hb : 0 < β.re) (h0 : HeldChart.Control N E₀)

def velocity (N : ℕ) (E₀ W L : ℝ) := HeldChart.rate N E₀ (copyRate N W L+1)

def Moving (N : ℕ) (t g W D L C B M T E₀ : ℝ) (β : ℂ)
    (A : (Fin n → ℝ) → Matrix I I ℝ) (b : (Fin n → ℝ) → J → Fin 3 → ℝ)
    (S : Set (I → ℝ)) (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ) :=
  KernelJets.Motion N 0 A (β*(g:ℂ)^2) (argument order s 0 (copies links V h) b g (S:=S))
    (haar order s 0 (copies links V h) b g) g (N*D*L+1) (price M (C*B)) (t/g)
    (velocity N E₀ W L + meanRate N D L C B T)
    (HeldChart.density 0/2) (velocity N E₀ W L) E₀

variable (v : Frame N t D L C B M T A b) (dom : domain order s 0 b g S)

include same bound ht lt hw hl le scale hz hg hb h0 v dom in
theorem motion :
    Moving links order s N t g W D L C B M T E₀ β A b S V h ∧
    HeldChart.Copies N s 0 (copies links V h) b g (t/g) ∧
    ∀ᶠ w in 𝓝 (0:Fin n → ℝ), ∀ z ∈ S,
      HeldChart.active order s g (b 0) (HeldChart.relative 0 (copies links V h) w) z := by
  have x (i) : tau P o (bond l m (links i)).1 ≤ L := by
    have y := bound (order (i,0))
    rw [same] at y
    exact y
  have p := moving links ht lt hw hl le scale hz V x
  refine ⟨?_,⟨p.1,t,copyRate N W L+1,meanRate N D L C B T,ht.le,lt,
    add_nonneg (copy_nn N hw hl) zero_le_one,v.2.1,by rw [mul_div_cancel₀ _ hg.ne'],p.2,
    v.2.2.mono fun _ ew i _ => ew i⟩,HeldChart.simultaneous order s 0 _ b g p.1 dom⟩
  exact physical_motion order s 0 (copies links V h) b dom h0 ht.le lt
    (add_nonneg (copy_nn N hw hl) zero_le_one) v.2.1
    (show t ≤ g*(t/g) by rw [mul_div_cancel₀ _ hg.ne'])
    p.2 (v.2.2.mono fun _ ew i _ => ew i)
    v.1.1 (positive hb hg) hg (by positivity) v.1.2.1 v.1.2.2.1 v.1.2.2.2

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.velocity
#print axioms XuGap.MovingWindows.Moving
#print axioms XuGap.MovingWindows.motion
