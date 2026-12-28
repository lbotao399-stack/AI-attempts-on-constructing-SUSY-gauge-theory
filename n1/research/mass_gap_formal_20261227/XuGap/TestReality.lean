import XuGap.PointEvaluation
import XuGap.NullAdjoint

/-!
# Hermitian compatibility of the real chart

The only additional test convention is that the imaginary test for
a real compact smear acts by zero. The adjoint of the current then
follows from its original real-smear identity.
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

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

theorem OriginValue.bump_limit {g : SpaceTest → ℂ} {a : ℂ} (h : OriginValue g a) :
    Tendsto (fun j => g (spacetimeBump (shortBump zero_lt_one j))) atTop (𝓝 a) := by
  obtain ⟨k,hk,rfl,e⟩ := h
  refine (shortBump_average zero_lt_one hk).congr' ?_
  filter_upwards with j
  rw [← e _ (spacetimeBump_compact _)]
  simp_rw [← Complex.coe_smul]
  rfl

theorem OriginCompression.real_adjoint {U : H →ₗ[ℂ] J.resolution.smooth}
    {a d : SpaceTest → Module.End ℂ J.resolution.smooth} {D Y : H →L[ℂ] H}
    (h : OriginCompression U a D) (k : OriginCompression U d Y)
    (e : ∀ f : SpaceTest, HasCompactSupport ⇑f → (∀ x, conj (f x) = f x) → CoreAdjoint (a f) (d f)) :
    adjoint D = Y := by
  apply ContinuousLinearMap.ext
  intro l
  apply ext_inner_left ℂ
  intro i
  rw [adjoint_inner_right,← inner_conj_symm]
  refine tendsto_nhds_unique (((Complex.continuous_conj.tendsto _).comp
    (h l i).bump_limit).congr' ?_) (k i l).bump_limit
  filter_upwards with j
  simp only [Function.comp_apply,inner_conj_symm]
  exact e _ (spacetimeBump_compact _) (fun _ => Complex.conj_ofReal _) _ _

def MultipletChart.realTests (C : MultipletChart Z F) :=
  ∀ f : SpaceTest, HasCompactSupport ⇑f → (∀ x, conj (f x) = f x) →
    ∀ p a, F.smear (C.test f).2 p a = 0

theorem MultipletChart.realTests.piece (h : C.realTests)
    (p : Bool) {a d : V} (he : ∀ t, CoreAdjoint (F.smear t p a) (F.smear t p d)) (c : ℝ) :
    adjoint (C.part p c a) = C.part p c d := by
  apply (C.weak c p a).real_adjoint (C.weak c p d)
  intro f hf k
  simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,h f hf k,smul_zero,add_zero]
  exact he _

theorem MultipletChart.realTests.current (h : C.realTests) (i j : Fin 2) (c : ℝ) :
    adjoint (C.full (F.J i j) c) = C.full (F.J j i) c := by
  have hs (l k : Fin 2) : SingleParity F false (F.J l k) :=
    fun t => by simp [F.hJ]
  rw [C.single (hs i j),C.single (hs j i)]
  apply h.piece
  intro t
  simpa only [F.hJ,Bool.false_eq_true,if_false] using (F.fz t).reality i j

#print axioms XuGap.OriginValue.bump_limit
#print axioms XuGap.OriginCompression.real_adjoint
#print axioms XuGap.MultipletChart.realTests.piece
#print axioms XuGap.MultipletChart.realTests.current

end XuGap
