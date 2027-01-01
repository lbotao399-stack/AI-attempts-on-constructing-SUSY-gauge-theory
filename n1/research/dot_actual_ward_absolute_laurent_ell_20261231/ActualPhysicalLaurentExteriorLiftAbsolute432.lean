import ActualPhysicalLaurentExteriorLift432
import ActualStationaryLaurentDivisionGroupedAbsolute432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Length of actual lifted exterior path decreases again when
future axes in the same momentum group are evaluated at one. -/
theorem actualPhysicalLaurentLiftLength432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g):
    actualStationaryLaurentLength432 (actualPhysicalLaurentLiftExponent432 g p)≤
      actualStationaryLaurentLength432
        (actualStationaryLaurentDivExponent432 (g,p.1) p.2.2):=by
  apply Finset.sum_le_sum
  intro r _
  by_cases h:r.1=g ∧ p.1<r.2
  · simp [actualPhysicalLaurentLiftExponent432,h]
  · simp [actualPhysicalLaurentLiftExponent432,h]

def actualPhysicalLaurentExteriorMass432 {k:ℕ}(η:ℝ)
    (C:ActualPhysicalLaurentExterior432 k)
    (p:ActualStationaryLaurentExponent432 k×Finset (Fin 4)):ℝ:=
  actualStationaryLaurentWeightedAbs432 η (fun n=>C n p.2) p.1

def actualPhysicalLaurentLiftMass432 {k:ℕ}(η:ℝ)(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)(p:ActualPhysicalLaurentLiftKey432 k g):ℝ:=
  |actualPhysicalLaurentLiftValue432 g C p|*
    Real.exp (η*(actualStationaryLaurentLength432
      (actualPhysicalLaurentLiftExponent432 g p):ℝ))

/-- Exact path-by-path mass cap by literal monomial division.
Exterior max-axis sign has norm one; future-axis evaluation
only decreases weight. No extra type or output multiplicity. -/
theorem actualPhysicalLaurentLiftPathMass432 {k:ℕ}(η:ℝ)(hη:0≤η)
    (g:Fin k)(C:ActualPhysicalLaurentExterior432 k)
    (p:ActualPhysicalLaurentLiftKey432 k g):
    actualPhysicalLaurentLiftMass432 η g C p≤
      actualStationaryLaurentDivWeightedMass432 η (g,p.1)
        (fun n=>C n p.2.1.val) p.2.2:=by
  have hs:|(-1:ℝ)^p.2.1.val.card|=1:=by simp
  unfold actualPhysicalLaurentLiftMass432 actualPhysicalLaurentLiftValue432
    actualStationaryLaurentDivWeightedMass432 actualStationaryLaurentDivValue432
  simp only [abs_mul,hs,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hη
  exact_mod_cast actualPhysicalLaurentLiftLength432 g p

/-- Absolutely summable actual four-axis LIFT PATH pre-sum.
The input is a real universal exterior coefficient with its
genuine positive width receipt, rather than an arbitrary
finite-period array or an assigned path bound. -/
theorem actualPhysicalLaurentLiftSummable432 {k:ℕ}
    (η η':ℝ)(hη':0≤η')(hη:η'<η)(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)
    (hC:Summable (actualPhysicalLaurentExteriorMass432 η C)):
    Summable (actualPhysicalLaurentLiftMass432 η' g C):=by
  have h0:∀p:ActualPhysicalLaurentLiftKey432 k g,
      0≤actualPhysicalLaurentLiftMass432 η' g C p:=by
    intro p
    unfold actualPhysicalLaurentLiftMass432
    positivity
  apply (summable_sigma_of_nonneg h0).mpr
  constructor
  · intro j
    apply (summable_prod_of_nonneg (fun r=>h0 ⟨j,r⟩)).mpr
    constructor
    · intro S
      have hcS:Summable (actualStationaryLaurentWeightedAbs432 η
          (fun n=>C n S.val)):=by
        have hinj:Function.Injective
            (fun n:ActualStationaryLaurentExponent432 k=>(n,S.val)):=by
          intro n m h
          exact congrArg Prod.fst h
        exact hC.comp_injective hinj
      have hd:=actualStationaryLaurentDivSummable432 η η' hη' hη
        (g,j) (fun n=>C n S.val) hcS
      exact Summable.of_nonneg_of_le (fun r=>h0 ⟨j,(S,r)⟩)
        (fun r=>actualPhysicalLaurentLiftPathMass432 η' hη' g C ⟨j,(S,r)⟩) hd
    · exact summable_fintype _
  · exact summable_fintype _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftPathMass432
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftSummable432
