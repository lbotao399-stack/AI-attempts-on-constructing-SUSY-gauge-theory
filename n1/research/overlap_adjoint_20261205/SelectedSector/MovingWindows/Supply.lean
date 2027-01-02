import MovingWindows.Return

/-! The original motion inputs, their exact realization on configurations and the centered score come from the same selected chart. -/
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

def Supply (N : ℕ) (t g W D L C B M T E₀ : ℝ) (V : Config m)
    (h : Fin n → Link m → Fin 3 → ℝ) (β : ℂ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (S : Set (I → ℝ)) : Prop :=
  let R := scoreRate N (Fintype.card I) s.card t g W D L C B M T E₀ β
  Fixed links loc order s g V h Y a O S ∧
  Return links loc order s g V h β Y a O S ∧
  Score links loc order s N g V h β Y a O S R ∧
  ∃ A b, Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b ∧
    Frame N t D L C B M T A b ∧
    domain order s 0 b g S ∧ HeldChart.Copies N s 0 (copies links V h) b g (t/g) ∧
    Moving links order s N t g W D L C B M T E₀ β A b S V h ∧
    (1 ≤ N → KernelJets.Variation N 0 R (fun _ => 1) (adjust links order s g V h β A b (S:=S)))

variable (u : Actual l m N P o t D ρ μ M B T
      (Y ∘ ordered (slots (WindowLog.normalize t h)) V t)
      (a ∘ ordered (slots (WindowLog.normalize t h)) V t))

include same bound ht lt hw hl le scale hz hg hb h0 u in
theorem supply (hr : radius l ρ μ M ≤ R) :
    let O := roster l m R (by linarith [PhysicalWindows.threshold_le hr])
    let C := moment (windowRate ρ μ M B) (P*N)
    domain order s V (blocks Y a O loc order) g S →
      Supply links loc order s N t g W D L C (amplitude l N P ρ μ M B) M T E₀ V h β Y a O S := by
  intro O C dom
  obtain ⟨A,b,e,f,v⟩ := family loc order bound ht hl u hr
  have z : Agreement loc order (V:=V) (Y:=Y) (a:=a) (O:=O) h A b := ⟨e,f⟩
  have b0 : b 0 = blocks Y a O loc order V := by
    rw [f.eq_of_nhds]
    funext i k
    simp only [blocks,WindowJets.center,Function.comp_apply,OrderedLinks.center,O]
  have safe : domain order s 0 b g S := by
    unfold domain
    rw [b0]
    exact dom
  obtain ⟨m,c,d⟩ := motion links loc order s same bound ht lt hw hl le scale hz hg hb h0 v safe
  exact ⟨fixed links loc order s hg z d,restore links loc order s z m,score links loc order s le z m,
    A,b,z,v,safe,c,m,variation links order s m⟩

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.Supply
#print axioms XuGap.MovingWindows.supply
