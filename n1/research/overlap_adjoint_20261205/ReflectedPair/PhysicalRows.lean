import ReflectedPair.SignedPrice
import ReflectedPair.HeatOrder
import ReflectedPair.FiniteWords

/-! Produce the PhysicalSelection input on one trajectory. Only scalar tests
on separated words and finite signed tables enter the two-field estimate. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 6400000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 1600000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ)
    {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {J : JointSpectrum H}
    {U : Type} [AddCommGroup U] [Module ℂ U] (K : OriginalU11RawFlux851 (V := U) J)
    (Z : ContinuumFields J.resolution (Bool × W))
    (M : Bool × W → OriginalU06HeatFamily851 J)
    {Q : Fin 2 → Module.End ℂ W} (q : Fin 2 → Module.End ℂ W) (c : ℂ)
    (T : ThinAction F Q (originalFZLowerBar851 q c))
    {P D : Type} (period : Filter P) (cutoff : Filter D) (s : P → D → ActualU1ResidualStage)

def reflected_single (height : ℝ) (word : S.I → H)
    (total : Dense (↑(Submodule.span ℂ (range word)) : Set H))
    (one : ∀ i x, C.field (C.word i) (C.inc x) =
      ⟪word i,(M (false,T.send (C.inc x))).matrix height Z.vacuum⟫_ℂ) : E →ₗ[ℂ] H where
  toFun x := (M (false,T.send (C.inc x))).matrix height Z.vacuum
  map_add' := by
    intro x y
    apply sub_eq_zero.mp
    apply total_detects word total
    intro i
    rw [inner_sub_right,inner_add_right,← one,← one,← one,map_add,map_add,sub_self]
  map_smul' := by
    intro a x
    apply sub_eq_zero.mp
    apply total_detects word total
    intro i
    rw [inner_sub_right,inner_smul_right,← one,← one,map_smul,map_smul,smul_eq_mul,
      RingHom.id_apply,sub_self]

local notation "sc" => (false,T.send F.φ)
local notation "vac" => (Z.vacuum : H)

/-- The stage s is shared across all rotations, separations and subtractions.
The positive height of the single insertion is independent of the pair scale. -/
structure ReflectedInputs where
  frame : Z.susy = K.physicalLower J
  ground : J.cut 0 Z.vacuum = Z.vacuum
  deriv : ∀ (j : Fin 4) (v : J.resolution.smooth),
      HasDerivAt (fun t : ℝ => J.U (t • coordinateAxis j) v)
        (Complex.I • ((if j = 0 then originalRawP851 J K j else -(originalRawP851 J K j)) v:H)) 0
  smear : ∀ i f, (Z.smear i f).act = originalU06ActualSmear851 (M i) f
  linear : ∀ p u v, ∃ l : W →ₗ[ℂ] ℂ, ∀ w, (Z.form (p,w)).read 0 u v = l w
  ward : ∀ i p w, originalU11PointHeatMatrix851 K (M (p,w)) (M (!p,c • q i w)) p
    (K.q i) (K.bar i)
  height : ℝ
  positive : 0 < height
  turn : FixedTurns S
  h : Fin turn.n → ℝ → ℝ
  d : Fin turn.n → ℝ → ℝ
  x : Fin turn.n → ℝ → Spatial
  y : Fin turn.n → ℝ → Spatial
  ordered : ∀ k, ∀ᶠ t in atTop, 0 < h k t ∧ 0 < d k t
  word : S.I → H
  total : Dense (↑(Submodule.span ℂ (range word)) : Set H)
  empty : ∀ i, C.field (C.word i) C.one = ⟪word i,vac⟫_ℂ
  single : ∀ i z, C.field (C.word i) (C.inc z) =
    ⟪word i,(M (false,T.send (C.inc z))).matrix height Z.vacuum⟫_ℂ
  pair : ∀ k i, ∀ᶠ t in atTop, C.product (turn.g k) t (C.word i) F.φ F.φ =
    ⟪word i,reflected_pair (M sc) vac (h k t) (d k t) (x k t) (y k t)⟫_ℂ
  table : Fin turn.n → ℝ → ∀ p j, ReflectedTable (s p j) (ℂ × ℂ × E)
  fixed : ∀ k, ∀ᶠ t in atTop, ∀ u v,
    let φ := reflected_pair (M sc) vac (h k t) (d k t) (x k t) (y k t)
    let f := sendWithUnit vac (reflected_single C Z M q c T height word total single)
    Tendsto (fun i : P × D => (table k t i.1 i.2).form u v) (period.curry cutoff)
      (𝓝 ⟪u.1 • φ - f u.2,v.1 • φ - f v.2⟫_ℂ)
  cost : ∀ k, ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ t in atTop,
    ∃ᶠ i in period.curry cutoff, ∃ z,
      ((table k t i.1 i.2).raw (1,z) (1,z) * conj (s i.1 i.2).Z).re ≤
        b^2 * Complex.normSq (s i.1 i.2).Z

variable {C K Z M q c T period cutoff s} (B : RawPair C)
    (R : ReflectedInputs C K Z M q c T period cutoff s)

def ReflectedInputs.physical (R : ReflectedInputs C K Z M q c T period cutoff s) (B : RawPair C) :
    PhysicalPair C K Z M q c T where
  frame := R.frame
  ground := R.ground
  deriv := R.deriv
  smear := R.smear
  linear := R.linear
  ward := R.ward
  turn := R.turn
  field := reflected_single C Z M q c T R.height R.word R.total R.single
  Φ := fun k t => reflected_pair (M sc) vac (R.h k t) (R.d k t) (R.x k t) (R.y k t)
  price := by
    refine price_from_signed_rows R.word period cutoff
      (fun k t p j => (R.table k t p j).form) R.total R.pair ?_ B R.empty R.single R.fixed
    intro k
    obtain ⟨b,hb,cost⟩ := R.cost k
    refine ⟨b,hb,?_⟩
    filter_upwards [cost] with t ht
    refine ht.mono fun i hi => ?_
    obtain ⟨z,hz⟩ := hi
    exact ⟨z,((R.table k t i.1 i.2).cost _ _).mpr hz⟩
  single := by
    intro z
    refine ⟨R.height,R.positive,translationWave 0,translationWave_bounded 0,
      translationWave_zero 0,?_⟩
    rw [show translationWave 0 = (fun _ => 1) from funext translationWave_zero,
      J.one,ContinuousLinearMap.one_apply]
    rfl
  pair := by
    intro k
    filter_upwards [R.ordered k] with t ht
    exact reflected_pair_read _ _ ht.1 ht.2 _ _

include B R in
theorem ReflectedInputs.square :
    J.cut 0 ((M sc).matrix 1 (J.cut 0 ((M sc).matrix 1 Z.vacuum))) = ξ • vac :=
  PhysicalPair.roster B (R.physical B)

#print axioms XuGap.NativeSchwartz.reflected_single
#print axioms XuGap.NativeSchwartz.ReflectedInputs
#print axioms XuGap.NativeSchwartz.ReflectedInputs.physical
#print axioms XuGap.NativeSchwartz.ReflectedInputs.square
end XuGap.NativeSchwartz
