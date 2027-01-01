import ActualAuthorHardHalfReadRoster432
import ActualAuthorTwoBondPhysicalConditional432

/-! Entire original Cube.links positive retained roster on the actual
doubled raw StepData gauge field. The sum-index of both raw halves is
injective and the complement consists of literal unused raw bonds.
Joint pair tests and unused-edge tests factor under the original fixed
predictor product, by exact finite product Haar reindex. -/
noncomputable section
set_option autoImplicit false
namespace YM.RG
open MeasureTheory Lattice Wilson Set
open scoped BigOperators
open YM.CF.Cube

abbrev ActualAuthorRetained432 (N : Side) := Edge (Site N)

def actualAuthorHardHalfSum432 (N : Side) :
    ActualAuthorRetained432 N ⊕ ActualAuthorRetained432 N →
      Edge (Site (More N))
  | .inl e => actualAuthorHardHalfEdge432 N (e,false)
  | .inr e => actualAuthorHardHalfEdge432 N (e,true)

theorem actualAuthorHardHalfSumInjective432 (N : Side) :
    Function.Injective (actualAuthorHardHalfSum432 N) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have he := actualAuthorHardHalfEdgeInjective432 N h
      exact congrArg Sum.inl (congrArg Prod.fst he)
    | inr b =>
      have he := actualAuthorHardHalfEdgeInjective432 N h
      have hbool : false = true := congrArg Prod.snd he
      cases hbool
  | inr a =>
    cases b with
    | inl b =>
      have he := actualAuthorHardHalfEdgeInjective432 N h
      have hbool : true = false := congrArg Prod.snd he
      cases hbool
    | inr b =>
      have he := actualAuthorHardHalfEdgeInjective432 N h
      exact congrArg Sum.inr (congrArg Prod.fst he)

abbrev ActualAuthorHardUsed432 (N : Side) := Set.range (actualAuthorHardHalfSum432 N)
abbrev ActualAuthorHardUnused432 (N : Side) :=
  {i : Edge (Site (More N)) // i ∉ ActualAuthorHardUsed432 N}

def actualAuthorHardUsedEquiv432 (N : Side) :
    ActualAuthorRetained432 N ⊕ ActualAuthorRetained432 N ≃ ActualAuthorHardUsed432 N :=
  Equiv.ofInjective _ (actualAuthorHardHalfSumInjective432 N)

variable {N f : Side} {G : Gauge} (S : StepData (More N) f)

def actualAuthorHardPairRawTest432 (β : ℝ) (Q : Config G (More N))
    (T : ActualAuthorRetained432 N → G.El → G.El → ℝ)
    (e : ActualAuthorRetained432 N) (p : G.El × G.El) : ℝ :=
  let a := actualAuthorHardHalfEdge432 N (e,false)
  let b := actualAuthorHardHalfEdge432 N (e,true)
  let z := p.1*(Q a)⁻¹
  let v := p.2*(Q b)⁻¹
  actualAuthorResidualDensity432 S β z * actualAuthorResidualDensity432 S β v *
    T e z (z*(Q a*v*(Q a)⁻¹))

/-- Literal full per-pair joint test product on the whole selected
author raw conditional field, including unused raw tests. No
independence is implied after adding arbitrary external selectors. -/
theorem actualAuthorHardFullPairProduct432 (β : ℝ) (Q : Config G (More N))
    (T : ActualAuthorRetained432 N → G.El → G.El → ℝ)
    (U : ActualAuthorHardUnused432 N → G.El → ℝ) :
    (∫ V : Config G (More N), S.noise β Q V *
      (∏ e : ActualAuthorRetained432 N,
        T e (V (actualAuthorHardHalfEdge432 N (e,false)) *
          (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹)
          (links V e*(links Q e)⁻¹)) *
      (∏ i : ActualAuthorHardUnused432 N,U i (V i.val*(Q i.val)⁻¹))
        ∂prior G (More N)) =
      (∏ e : ActualAuthorRetained432 N,
        ∫ p : G.El × G.El,actualAuthorHardPairRawTest432 S β Q T e p
          ∂(G.probHaar.prod G.probHaar)) *
      (∏ i : ActualAuthorHardUnused432 N,actualAuthorResidualMoment432 S β (U i)) := by
  classical
  let I := ActualAuthorRetained432 N
  let P := ActualAuthorHardUsed432 N
  letI : Fintype ↥P := Subtype.fintype (fun i => i ∈ P)
  let R := ActualAuthorHardUnused432 N
  let E0 := actualAuthorHardUsedEquiv432 N
  let d : Edge (Site (More N)) → G.El → ℝ :=
    fun i z => actualAuthorResidualDensity432 S β (z*(Q i)⁻¹)
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge (Site (More N)) => G.El)
    (fun i => i∈P)
  let F : (P → G.El) → ℝ := fun x =>
    (∏ i : P,d i.val (x i)) *
      ∏ e : I,
        let a := E0 (.inl e)
        let b := E0 (.inr e)
        let z := x a*(Q a.val)⁻¹
        let v := x b*(Q b.val)⁻¹
        T e z (z*(Q a.val*v*(Q a.val)⁻¹))
  let H : (R → G.El) → ℝ := fun x =>
    ∏ i : R,d i.val (x i)*U i (x i*(Q i.val)⁻¹)
  have hE := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Edge (Site (More N)) => G.probHaar) (fun i => i∈P)
  have hs (V : Config G (More N)) :
      S.noise β Q V *
        (∏ e : I,T e
          (V (actualAuthorHardHalfEdge432 N (e,false)) *
            (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹)
          (links V e*(links Q e)⁻¹)) *
        (∏ i : R,U i (V i.val*(Q i.val)⁻¹)) =
      F (E V).1 * H (E V).2 := by
    have hl (e : I) : links V e*(links Q e)⁻¹ =
        (V (actualAuthorHardHalfEdge432 N (e,false)) *
          (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹) *
        (Q (actualAuthorHardHalfEdge432 N (e,false)) *
          (V (actualAuthorHardHalfEdge432 N (e,true)) *
            (Q (actualAuthorHardHalfEdge432 N (e,true)))⁻¹) *
          (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹) := by
      rw [actualAuthorHardPairLinks432 N V,actualAuthorHardPairLinks432 N Q]
      exact actualAuthorRetainedTwoLinkResidual432 Q V _ _
    simp_rw [hl]
    unfold F H
    have he1 : (E V).1 = (fun i : P => V i.val) := rfl
    have he2 : (E V).2 = (fun i : R => V i.val) := rfl
    rw [he1,he2]
    unfold StepData.noise d actualAuthorResidualDensity432
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i∈P)
      (fun i => (S.penaltyZ β G)⁻¹*S.penaltyWeight β (V i*(Q i)⁻¹))]
    have ha (e : I) : (E0 (.inl e)).val = actualAuthorHardHalfEdge432 N (e,false) := rfl
    have hb (e : I) : (E0 (.inr e)).val = actualAuthorHardHalfEdge432 N (e,true) := rfl
    simp only [Finset.prod_mul_distrib,ha,hb]
    ring
  have hH : (∫ x : R → G.El,H x ∂Measure.pi (fun _ : R => G.probHaar)) =
      ∏ i : R,actualAuthorResidualMoment432 S β (U i) := by
    unfold H
    calc
      _ = ∏ i : R, ∫ y : G.El, d i.val y * U i (y*(Q i.val)⁻¹) ∂G.probHaar :=
        integral_fintype_prod_eq_prod (fun i y => d i.val y * U i (y*(Q i.val)⁻¹))
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        unfold d actualAuthorResidualMoment432 actualAuthorResidualDensity432
        exact (measurePreserving_mul_right G.probHaar (Q i.val)⁻¹).integral_comp
          ((Homeomorph.mulRight (Q i.val)⁻¹).measurableEmbedding)
          (fun z : G.El => (S.penaltyZ β G)⁻¹ * S.penaltyWeight β z * U i z)
  have hF : (∫ x : P → G.El,F x ∂Measure.pi (fun _ : P => G.probHaar)) =
      ∏ e : I,∫ p : G.El × G.El,actualAuthorHardPairRawTest432 S β Q T e p
        ∂(G.probHaar.prod G.probHaar) := by
    let E1 := MeasurableEquiv.piCongrLeft (fun _ : P => G.El) E0
    have h1 := measurePreserving_piCongrLeft (fun _ : P => G.probHaar) E0
    let E2 := MeasurableEquiv.sumPiEquivProdPi
      (fun _ : I ⊕ I => G.El)
    have h2 := measurePreserving_sumPiEquivProdPi
      (fun _ : I ⊕ I => G.probHaar)
    let K : (I → G.El) × (I → G.El) → ℝ := fun x =>
      ∏ e : I,actualAuthorHardPairRawTest432 S β Q T e (x.1 e,x.2 e)
    let E3 := MeasurableEquiv.arrowProdEquivProdArrow G.El G.El I
    have h3 := measurePreserving_arrowProdEquivProdArrow G.El G.El I
      (fun _ : I => G.probHaar) (fun _ : I => G.probHaar)
    calc
      _ = ∫ x : I ⊕ I → G.El,F (E1 x)
          ∂Measure.pi (fun _ : I ⊕ I => G.probHaar) := (h1.integral_comp' F).symm
      _ = ∫ x : I ⊕ I → G.El,K (E2 x)
          ∂Measure.pi (fun _ : I ⊕ I => G.probHaar) := by
        apply integral_congr_ae
        filter_upwards [] with x
        unfold F K
        rw [← E0.prod_comp, Fintype.prod_sum_type, ←Finset.prod_mul_distrib,
          ←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        simp only [E1,MeasurableEquiv.piCongrLeft_apply_apply,E2,MeasurableEquiv.coe_sumPiEquivProdPi,d,actualAuthorHardPairRawTest432]
        rfl
      _ = ∫ x : (I → G.El) × (I → G.El),K x
          ∂((Measure.pi fun _ : I => G.probHaar).prod
            (Measure.pi fun _ : I => G.probHaar)) := h2.integral_comp' K
      _ = ∫ x : I → G.El × G.El,K (E3 x)
          ∂Measure.pi (fun _ : I => G.probHaar.prod G.probHaar) :=
        (h3.integral_comp' K).symm
      _ = _ := by
        change (∫ x : I → G.El × G.El,∏ e : I,
          actualAuthorHardPairRawTest432 S β Q T e (x e)
            ∂Measure.pi (fun _ : I => G.probHaar.prod G.probHaar)) = _
        exact integral_fintype_prod_eq_prod _
  rw [show (∫ V : Config G (More N), S.noise β Q V *
      (∏ e : ActualAuthorRetained432 N,
        T e (V (actualAuthorHardHalfEdge432 N (e,false)) *
          (Q (actualAuthorHardHalfEdge432 N (e,false)))⁻¹)
          (links V e*(links Q e)⁻¹)) *
      (∏ i : ActualAuthorHardUnused432 N,U i (V i.val*(Q i.val)⁻¹))
        ∂prior G (More N)) = ∫ V, F (E V).1*H (E V).2 ∂prior G (More N) from
    integral_congr_ae (Filter.Eventually.of_forall hs)]
  change (∫ V, (fun y : (P → G.El) × (R → G.El) => F y.1*H y.2)
    (E V) ∂prior G (More N)) = _
  rw [show prior G (More N) = Measure.pi
    (fun _ : Edge (Site (More N)) => G.probHaar) from rfl]
  rw [hE.integral_comp' (fun y : (P → G.El) × (R → G.El) => F y.1*H y.2),
    integral_prod_mul]
  change (∫ x : P → G.El,F x ∂Measure.pi (fun _ : P => G.probHaar)) *
    (∫ x : R → G.El,H x ∂Measure.pi (fun _ : R => G.probHaar)) = _
  rw [hF,hH]

end YM.RG
#print axioms YM.RG.actualAuthorHardFullPairProduct432
