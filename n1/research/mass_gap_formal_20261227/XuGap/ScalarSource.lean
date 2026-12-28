import XuGap.CenteredFrame

/-!
# Real smears of the identity and gluino bilinear

The condensate is the mean of the same scalar whose real smears
occur in the anomaly. Use a label for the identity in the unital
field space. All equalities of point labels use detection by smears.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}

structure ScalarSource (C : MultipletChart Z F) (s l : V) : Prop where
  scalar : C.HasParity false s
  identity : C.HasParity false l
  smears : ∀ t, F.smear t false s = (F.fz t).scalar
  constant : ∀ t, ∃ c : ℂ, F.smear t false l = c • 1
  unit : ∀ x y, C.point l x y = ⟪(x : H),(y : H)⟫_ℂ
  invariant : ∀ g, C.contravariant g s s

def MultipletChart.scalarFluctuation (C : MultipletChart Z F) (s l : V) := s + (-C.mean s) • l

variable (a : ScalarSource C s l)
include a

theorem ScalarSource.one_mean : C.mean l = 1 := by
  change C.point l Z.fields.vacuum Z.fields.vacuum = _
  rw [a.unit,inner_self_eq_norm_sq_to_K,Z.fields.normalized]
  simp

theorem ScalarSource.one_cut {E : ℝ} (he : 0 < E) : C.full l E = J.cut E := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [C.full_entry _ he,a.unit]
  change ⟪J.cut E x,J.cut E y⟫_ℂ = _
  rw [(J.cut_band E).hermitian,(J.cut_band E).idem]

theorem ScalarSource.fluctuation_even : C.HasParity false (C.scalarFluctuation s l) :=
  a.scalar.add (a.identity.scale _)

theorem ScalarSource.fluctuation_mean : C.mean (C.scalarFluctuation s l) = 0 := by
  rw [MultipletChart.scalarFluctuation,map_add,map_smul,a.one_mean,smul_eq_mul,mul_one,add_neg_cancel]

theorem ScalarSource.fluctuation_center :
    C.Centered s (C.scalarFluctuation s l) (C.mean s) := by
  intro c hc
  simp only [MultipletChart.scalarFluctuation,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    a.one_cut hc]
  rw [neg_smul,add_assoc,neg_add_cancel,add_zero]

theorem ScalarSource.fluctuation_invariant (g : Λ) :
    C.contravariant g (C.scalarFluctuation s l) (C.scalarFluctuation s l) := by
  intro x y
  simp only [MultipletChart.scalarFluctuation,C.point_add,C.point_scale,a.unit,a.invariant g x y]
  rw [show ⟪(Z.action.transform g x:H),(Z.action.transform g y:H)⟫_ℂ =
    ⟪(x:H),(y:H)⟫_ℂ from (Z.action.motion g).W.inner_map_map _ _]

#print axioms XuGap.ScalarSource.one_mean
#print axioms XuGap.ScalarSource.one_cut
#print axioms XuGap.ScalarSource.fluctuation_even
#print axioms XuGap.ScalarSource.fluctuation_mean
#print axioms XuGap.ScalarSource.fluctuation_center
#print axioms XuGap.ScalarSource.fluctuation_invariant

end XuGap
