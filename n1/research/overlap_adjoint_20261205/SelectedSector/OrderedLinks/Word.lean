import LocalRows.Motion

/-! Keep every ordered factor on each link. A list may contain repeated links or repeated directions. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau tau_nn tau_one linkCost)
open HeldChart (link logarithm left speed)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N P : ℕ} [NeZero m] {t D W : ℝ}
    {x : Site m} {o : ActualNativeFaceSelectorBall851.Site m} {e : Link m}
    {L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))} {V : Config m}

def word (L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))) (t : ℝ) (y : E) (e : Link m) : SU2 :=
  (L.map fun A => link (t • A e y)).prod

def ordered (L : List (Link m → E →L[ℝ] (Fin 3 → ℝ))) (V : Config m) (t : ℝ) (y : E) : Config m :=
  fun e => word L t y e * V e

omit [NeZero m] in
theorem start : word L t 0 e = 1 := by
  induction L with
  | nil => rfl
  | cons A R ih => simp [word,HeldChart.link_zero] at ih ⊢

omit [NeZero m] in
theorem center : ordered L V t 0 = V := by
  funext e
  simp only [ordered,start,one_mul]

omit [NeZero m] in
theorem continuous_word : Continuous (fun y => word L t y e) := by
  induction L with
  | nil => exact continuous_const
  | cons A R ih =>
    exact (HeldChart.continuous_link.comp (A e |>.continuous.const_smul t)).mul ih

omit [NeZero m] in
theorem continuous_ordered (e : Link m) : Continuous (fun y => ordered L V t y e) :=
  continuous_word.mul continuous_const

omit [NeZero m] in
theorem agree (ht : 0 < t) :
    ∀ᶠ y in 𝓝 (0:E), ∀ e : Link m,
    link (t • (t⁻¹ • logarithm (fundamental (word L t y e)))) = word L t y e := by
  refine eventually_all.mpr fun e => ?_
  have a := (continuous_word (L := L) (t := t) (e := e)).tendsto 0
  rw [start] at a
  filter_upwards [a.eventually HeldChart.link_log] with y hy
  rw [smul_inv_smul₀ ht.ne']
  exact hy

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.word
#print axioms XuGap.OrderedLinks.ordered
#print axioms XuGap.OrderedLinks.start
#print axioms XuGap.OrderedLinks.center
#print axioms XuGap.OrderedLinks.continuous_word
#print axioms XuGap.OrderedLinks.continuous_ordered
#print axioms XuGap.OrderedLinks.agree
