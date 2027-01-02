import ExactContacts.UniversalWindow

/-!
# An endpoint tilt of the original two-insertion law on the auxiliary magnetic torus
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

def row (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test) (U : Config (X.size N)) :=
  (density X i N f g U).re

theorem row_cont (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test) : Continuous (row X i N f g) :=
  Complex.continuous_re.comp (density_continuous X i N f g)

theorem row_nn (i N : ℕ) (v : Marked.Profiles X.d f g) (U : Config (X.size N)) :
    0 ≤ row X i N f g U := (Complex.nonneg_iff.mp (density_nonnegative i N v U)).1

open Classical in
def marked (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test) (v : Marked.Profiles X.d f g) :
    TiltLaw (X.size N) true :=
  if h : 0 < Marked.total X i N f g then
    anchored true (Q.tr.β i N) (row X i N f g) (row_cont _ _ _ _ _) (row_nn _ _ v) h
  else vacuumLaw (X.lattice N) true

theorem marked_at (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g) :
    (marked X i N f g v).W (Q.tr.β i N) = row X i N f g := by
  rw [marked,dif_pos h,anchor_eq]

theorem marked_total (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g) :
    (marked X i N f g v).Z (Q.tr.β i N) = Marked.total X i N f g := by
  rw [Z,marked_at v h];rfl

theorem marked_warm :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test}
      (v : Marked.Profiles X.d f g), f ≠ 0 → g ≠ 0 →
      ∀ i, 2*X.d ≤ Q.tr.side i → ∀ᶠ N in atTop,
        0 < Marked.total X i N f g ∧ (marked X i N f g v).warmCost (Q.tr.β i N) C := by
  obtain ⟨a,p,j⟩ := pair_floor
  refine ⟨2*upperCost/a,div_pos (mul_pos (by norm_num) upper_pos) p,?_⟩
  intro Q X f g v u w i e
  filter_upwards [j v u w,running_ceiling X i, ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).comp (volume_tends X)).eventually
      (eventually_ge_atTop (2 * ‖folded X.d f‖ * ‖folded X.d g‖))] with N y k r
  have m := Q.tr.β_nonneg i N
  have z : scale (X.size N) (Q.tr.β i N) * a^((X.size N)^4) ≤ Marked.total X i N f g := by
    rw [scale,mul_right_comm]
    exact y i e k
  have h := (mul_pos (Curvature.scale_pos (X.size N) m) (pow_pos p _)).trans_le z
  refine ⟨h,warm_of_floor _ (by norm_num) p m k ?_ ?_⟩
  · rw [marked_at v h]
    intro U
    exact (density_bare v i N e U).trans (mul_le_mul_of_nonneg_right r (bare_nonneg _ _ _))
  rw [marked_total v h]
  exact z

end TiltLaw

end ExactContacts.Curvature
