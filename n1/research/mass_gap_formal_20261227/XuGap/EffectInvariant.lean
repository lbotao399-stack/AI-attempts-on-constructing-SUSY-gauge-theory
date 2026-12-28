import XuGap.EffectApprox

/-!
# Graph reduction by the commutant and the signed parity action
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable {R W Γ : H →L[ℂ] H}

def respectsPair (R W : H →L[ℂ] H) (F : Module.End ℂ D) : Prop :=
  Set.MapsTo (R.prodMap W) (fieldGraph F : Set (H × H)) (fieldGraph F : Set (H × H))

theorem respectsPair.of_core (h : ∀ x : D, (R x,W (F x)) ∈ fieldGraph F) :
    respectsPair R W F := by
  have k : Set.MapsTo (R.prodMap W)
      (LinearMap.range (D.subtype.prod (D.subtype.comp F)) : Set (H × H))
      (fieldGraph F : Set (H × H)) := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have a := k.closure (R.prodMap W).continuous
  rwa [(fieldGraph_closed F).closure_eq] at a

def pairOperators (R W : H →L[ℂ] H) : PairedSpace H →L[ℂ] PairedSpace H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((R.prodMap W).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap)

theorem respectsPair.scaled (h : respectsPair R W F) {x : PairedSpace H}
    (hx : x ∈ scaledGraph F t) : pairOperators R W x ∈ scaledGraph F t := by
  change (R x.fst,(t:ℂ) • W x.snd) ∈ fieldGraph F
  rw [← map_smul]
  exact h (show (x.fst,(t:ℂ) • x.snd) ∈ fieldGraph F from hx)

theorem pairOperators_first (R W : H →L[ℂ] H) (x : H) :
    pairOperators R W (inFirst x) = inFirst (R x) := by
  apply (WithLp.equiv 2 (H × H)).injective
  change (R x,W 0) = (R x,0)
  rw [map_zero]

theorem pairOperators_second (R W : H →L[ℂ] H) (x : H) :
    pairOperators R W (inSecond x) = inSecond (W x) := by
  apply (WithLp.equiv 2 (H × H)).injective
  change (R 0,W x) = (0,W x)
  rw [map_zero]

variable [CompleteSpace H]

theorem pairOperators_inner (R W : H →L[ℂ] H) (x y : PairedSpace H) :
    ⟪pairOperators R W x,y⟫_ℂ = ⟪x,pairOperators (star R) (star W) y⟫_ℂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪R x.fst,y.fst⟫_ℂ + ⟪W x.snd,y.snd⟫_ℂ =
    ⟪x.fst,star R y.fst⟫_ℂ + ⟪x.snd,star W y.snd⟫_ℂ
  simp only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem graphRead_pair (h : respectsPair R W F) (k : respectsPair (star R) (star W) F)
    (t : ℝ) (x : PairedSpace H) :
    graphRead F t (pairOperators R W x) = pairOperators R W (graphRead F t x) := by
  have hm : graphRead F t x ∈ scaledGraph F t :=
    ((scaledGraph F t).orthogonalProjection x).property
  apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (h.scaled hm)
  intro y hy
  rw [← map_sub,pairOperators_inner]
  exact Submodule.orthogonalProjection_inner_eq_zero _ _ (k.scaled hy)

theorem graphEffect_pair (h : respectsPair R W F) (k : respectsPair (star R) (star W) F)
    (t : ℝ) : Commute W (graphEffect F t) := by
  show W * graphEffect F t = graphEffect F t * W
  ext x
  have e := graphRead_pair h k t (inSecond x)
  rw [pairOperators_second] at e
  exact congrArg outSecond e.symm

theorem graphRegular_pair (h : respectsPair R W F) (k : respectsPair (star R) (star W) F)
    (t : ℝ) : W * graphRegular F t = graphRegular F t * R := by
  ext x
  have e := graphRead_pair h k t (inFirst x)
  rw [pairOperators_first] at e
  change W ((t:ℂ) • outSecond (graphRead F t (inFirst x))) =
    (t:ℂ) • outSecond (graphRead F t (inFirst (R x)))
  rw [map_smul,e]
  rfl

#print axioms XuGap.respectsPair.of_core
#print axioms XuGap.respectsPair.scaled
#print axioms XuGap.pairOperators_first
#print axioms XuGap.pairOperators_second
#print axioms XuGap.pairOperators_inner
#print axioms XuGap.graphRead_pair
#print axioms XuGap.graphEffect_pair
#print axioms XuGap.graphRegular_pair

end XuGap
