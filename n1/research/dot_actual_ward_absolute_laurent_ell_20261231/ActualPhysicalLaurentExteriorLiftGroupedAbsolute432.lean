import ActualPhysicalLaurentExteriorLiftAbsolute432
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Exact actual output exterior/exponent fiber, not a product
of independently chosen output labels. -/
def actualPhysicalLaurentLiftOutput432 {k:ℕ}(g:Fin k)
    (p:ActualPhysicalLaurentLiftKey432 k g):
    ActualStationaryLaurentExponent432 k×Finset (Fin 4):=
  (actualPhysicalLaurentLiftExponent432 g p,actualPhysicalLaurentLiftExterior432 g p)

def actualPhysicalLaurentLiftFiber432 {k:ℕ}(g:Fin k)
    (m:ActualStationaryLaurentExponent432 k×Finset (Fin 4)):
    Set (ActualPhysicalLaurentLiftKey432 k g):=
  {p|actualPhysicalLaurentLiftOutput432 g p=m}

/-- Original literal grouped lift is exactly the signed sum over
its one true output fiber; no extra factor from counting output
choices. -/
theorem actualPhysicalLaurentLiftFiberEq432 {k:ℕ}(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)
    (m:ActualStationaryLaurentExponent432 k×Finset (Fin 4)):
    actualPhysicalLaurentLift432 g C m.1 m.2=
      ∑' p:actualPhysicalLaurentLiftFiber432 g m,
        actualPhysicalLaurentLiftValue432 g C p.val:=by
  classical
  unfold actualPhysicalLaurentLift432
  rw [tsum_subtype]
  congr 1
  funext p
  simp [actualPhysicalLaurentLiftFiber432,actualPhysicalLaurentLiftOutput432,
    Set.indicator,Prod.mk.injEq]

/-- Actual grouped independent exterior lift has absolutely
summable coefficients on the smaller positive Laurent width.
Complete signed path mass supplies this directly; no duplicate
output labels, no arbitrary closed tensor hypothesis. -/
theorem actualPhysicalLaurentLiftGroupedSummable432 {k:ℕ}
    (η η':ℝ)(hη':0≤η')(hη:η'<η)(g:Fin k)
    (C:ActualPhysicalLaurentExterior432 k)
    (hC:Summable (actualPhysicalLaurentExteriorMass432 η C)):
    Summable (actualPhysicalLaurentExteriorMass432 η'
      (actualPhysicalLaurentLift432 g C)):=by
  let f:=actualPhysicalLaurentLiftMass432 η' g C
  have hf:Summable f:=actualPhysicalLaurentLiftSummable432 η η' hη' hη g C hC
  have hf0:0≤f:=by intro p; dsimp [f,actualPhysicalLaurentLiftMass432]; positivity
  have huniq:∀p:ActualPhysicalLaurentLiftKey432 k g,
      ∃! m:ActualStationaryLaurentExponent432 k×Finset (Fin 4),
        p∈actualPhysicalLaurentLiftFiber432 g m:=by
    intro p
    exact ⟨actualPhysicalLaurentLiftOutput432 g p,rfl,fun m hm=>hm.symm⟩
  have hs:=((summable_partition hf0 huniq).mp hf).2
  have hv:Summable (fun p=>|actualPhysicalLaurentLiftValue432 g C p|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun p=>by
      dsimp [f,actualPhysicalLaurentLiftMass432]
      have he:1≤Real.exp (η'*(actualStationaryLaurentLength432
          (actualPhysicalLaurentLiftExponent432 g p):ℝ)):=
        Real.one_le_exp_iff.mpr (mul_nonneg hη' (by positivity))
      nlinarith [abs_nonneg (actualPhysicalLaurentLiftValue432 g C p)]) hf
  apply Summable.of_nonneg_of_le
    (f:=fun m=>∑' p:actualPhysicalLaurentLiftFiber432 g m,f p.val)
  · intro m
    unfold actualPhysicalLaurentExteriorMass432 actualStationaryLaurentWeightedAbs432
    positivity
  · intro m
    let Fib:=actualPhysicalLaurentLiftFiber432 g m
    have hsub:Summable (fun p:Fib=>|actualPhysicalLaurentLiftValue432 g C p.val|):=
      hv.subtype _
    have hn:|∑' p:Fib,actualPhysicalLaurentLiftValue432 g C p.val|≤
        ∑' p:Fib,|actualPhysicalLaurentLiftValue432 g C p.val|:=by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f:=fun p:Fib=>actualPhysicalLaurentLiftValue432 g C p.val)
          (by simpa only [Real.norm_eq_abs] using hsub))
    unfold actualPhysicalLaurentExteriorMass432 actualStationaryLaurentWeightedAbs432
    rw [actualPhysicalLaurentLiftFiberEq432]
    calc
      _≤(∑' p:Fib,|actualPhysicalLaurentLiftValue432 g C p.val|)*
          Real.exp (η'*(actualStationaryLaurentLength432 m.1:ℝ)):=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _=∑' p:Fib,f p.val:=by
        rw [←tsum_mul_right]
        congr 1
        funext p
        dsimp [f,actualPhysicalLaurentLiftMass432]
        have hp:actualPhysicalLaurentLiftExponent432 g p.val=m.1:=
          congrArg Prod.fst (show actualPhysicalLaurentLiftOutput432 g p.val=m from p.property)
        rw [hp]
  · exact hs

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalLaurentLiftGroupedSummable432
