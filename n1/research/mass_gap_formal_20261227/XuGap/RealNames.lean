import XuGap.AdjointNames
import XuGap.HookNames
import XuGap.PointEvaluation
import XuGap.TestReality

/-!
# Reality as a statement about the forms on arbitrary smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

variable {C} (k : C.realTests)

include h k in
theorem MultipletChart.real_origin (p : Bool) (hv : M v = v)
    (x y : J.resolution.smooth) :
    (Z.fields.form (C.label p v)).read 0 x y =
      star ((Z.fields.form (C.label p v)).read 0 y x) := by
  refine tendsto_nhds_unique (C.part_value x y p v).bump_limit
    (((Complex.continuous_conj.tendsto _).comp (C.part_value y x p v).bump_limit).congr' ?_)
  filter_upwards with j
  simp only [Function.comp_apply,inner_conj_symm]
  have e := h.adj (C.test (spacetimeBump (shortBump zero_lt_one j))).1 p v
  rw [hv] at e
  simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,
    k _ (spacetimeBump_compact _) (fun _ => Complex.conj_ofReal _),smul_zero,add_zero]
  exact e x y

include h k in
theorem MultipletChart.real_name (p : Bool) (hv : M v = v) :
    Z.fields.realForm (C.label p v) := by
  intro a x y
  rw [← Z.read_origin _ a x y,← Z.read_origin _ a y x]
  exact MultipletChart.real_origin h k p hv _ _

include h ht hl k in
theorem MultipletChart.real_hooks (κ : ℝ) (p : TripleIndex) :
    Z.fields.realForm (C.hookNames U κ l p) :=
  MultipletChart.real_name h k false (h.tensor ht hl κ p.1 p.2.1 p.2.2)

#print axioms XuGap.MultipletChart.real_origin
#print axioms XuGap.MultipletChart.real_name
#print axioms XuGap.MultipletChart.real_hooks

end XuGap
