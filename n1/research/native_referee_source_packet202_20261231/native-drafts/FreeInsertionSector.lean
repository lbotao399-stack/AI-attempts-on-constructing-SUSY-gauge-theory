import FreeOperatorMomentBounds

/-! Actual finite normal-Wick insertion in the reflected word Gram.
No unbounded-field operator is assumed: the insertion is evaluated
as finite annihilation integrals between explicitly heat-damped
open amplitudes, with the correct exterior order. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

def spatialPhase(p:P3)(x:E4):ℂ:=
  Complex.exp(Complex.I*∑ i:Fin 3,(p i*x(i.val+1:Fin 4):ℝ))

def evenInsertionWave(a:Factor)(x:E4)(p:EvenMode):ℂ:=
  evenWave p.1 a p.2*spatialPhase p.1 x

def oddInsertionWave(a:Factor)(x:E4)(p:OddMode):ℂ:=
  oddWave p.1 a p.2*spatialPhase p.1 x

def evenStarInsertionWave(a:Factor)(x:E4)(p:EvenMode):ℂ:=
  match a with
  | (.curv ds ρ σ,c)=>LatticeDag.Symmetry.sign 3 (ρ::σ::ds)*evenInsertionWave a x p
  | _=>0

def oddStarInsertionWave(a:Factor)(x:E4)(p:OddMode):ℂ:=
  match a with
  | (.gluino ds α,c)=>LatticeDag.Symmetry.sign 3 ds*
    ∑ β:Fin 4,reflectionSpin α β*oddInsertionWave(.gluino ds β,c)x p
  | _=>0

def evenRoster(l:List Factor):List Factor:=l.filter fun a=> !(isOdd a)
def oddRoster(l:List Factor):List Factor:=l.filter isOdd

def selectFactors(l:List Factor)(s:Fin l.length→Bool)(cr:Bool):List Factor:=
  (List.ofFn fun i:Fin l.length=>(l.get i,s i)).filterMap
    (fun a=>if a.2=cr then some a.1 else none)

/-- Only an odd annihilator crossing a later odd creator contributes
one sign. Creator adjoint removal is in original order;
annihilators act from the right, hence their removal roster reversed. -/
def normalOrderSign(l:List Factor)(s:Fin l.length→Bool):ℂ:=
  (-1:ℂ)^(Finset.univ.filter
    (fun ij:Fin l.length×Fin l.length=>ij.1<ij.2 ∧
      s ij.1=false ∧ s ij.2=true ∧ isOdd(l.get ij.1)=true ∧ isOdd(l.get ij.2)=true)).card

def rosterMode(l:List Factor)(x:E4)(star:Bool):
    Sector(evenRoster l).length(oddRoster l).length→ℂ:=
  fun p=>
    (∏ i:Fin(evenRoster l).length,
      (if star then evenStarInsertionWave else evenInsertionWave)((evenRoster l).get i)x(p.1 i))*
    (∏ j:Fin(oddRoster l).length,
      (if star then oddStarInsertionWave else oddInsertionWave)((oddRoster l).get j)x(p.2 j))

def combinedAmp{n:ℕ}(c:Fin n→ℂ)(F:Fin n→Wd)(s t:ℕ):Sector s t→ℂ:=
  fun p=>∑ i,c i*wordAmp(F i)s t p

def sectorInner(s t:ℕ)(A B:Sector s t→ℂ):ℂ:=
  (sectorWeight s t:ℂ)*(∫ p,conj(A p)*B p∂sectorMeasure s t)

def normalTerm{n m:ℕ}(c:Fin n→ℂ)(d:Fin m→ℂ)(F:Fin n→Wd)(K:Fin m→Wd)
    (l:List Factor)(s:Fin l.length→Bool)(ε:ℝ)(x:E4):ℂ:=
  let C:=selectFactors l s true
  let D:=(selectFactors l s false).reverse
  let ce:=(evenRoster C).length
  let co:=(oddRoster C).length
  let de:=(evenRoster D).length
  let do':=(oddRoster D).length
  let N:=max(rosterBound F)(rosterBound K)
  normalOrderSign l s*
    ∑ r:Fin(N+1),∑ t:Fin(N+1),
      sectorInner r.val t.val
        (annihilateHeat (ε+x 0)(rosterMode C x false)
          (combinedAmp c F (ce+r.val)(co+t.val)))
        (annihilateHeat (ε-x 0)(rosterMode D x true)
          (combinedAmp d K (de+r.val)(do'+t.val)))

def fullInsertionKernel {n m:ℕ}(c:Fin n→ℂ)(d:Fin m→ℂ)
    (F:Fin n→Wd)(K:Fin m→Wd)(V:Label)(ε:ℝ)(x:E4):ℂ:=
  let coeff:=coefficients(RadialRaw.expand(rawRepresentative V))
  ∑ w∈coeff.support,coeff w*
    ∑ s:Fin w.toList.length→Bool,normalTerm c d F K w.toList s ε x

/-- Actual Wick equality for one inserted field between time-shifted
positive and reflected exterior words. This is the finite matching
decomposition with one marked normal-ordered slot; every vertex of
the insertion pairs left or right, no two pair inside the slot. -/
def ActualInsertionIdentity(o:Ops):Prop:=
  ∀ V ε,0<ε→ε≤1→∀ h:Test,HasCompactSupport h→
    (∀x∈tsupport h,|x 0|≤ε/2)→
    ∀ n m(c:Fin n→ℂ)(d:Fin m→ℂ)(F F' E:Fin n→Wd)(K K' E':Fin m→Wd),
      (∀i,Positive(F i)∧Reflected o(F i)(F' i)∧
        ∃ L,Moved(ε•e0)(F i)L∧Reflected o L(E i))→
      (∀j,Positive(K j)∧Reflected o(K j)(K' j)∧
        Moved(ε•e0)(K j)(E' j))→
      form SLabels c d E(fun j=>(V,h)::E' j)=
        ∫ x:E4,fullInsertionKernel c d F K V ε x*h x

/-- Uniform bound for a fixed raw monomial and each split, source
dimension as an explicit natural ceiling of the engineering
half-weight. Constants independent of exterior word length, sector,
and all smearing profiles. -/
def NormalInsertionBound(o:Ops):Prop:=
  ∀ l:List Factor,∃ C:ℝ,0≤C∧∀ s:Fin l.length→Bool,∀ ε:ℝ,0<ε→ε≤1→
    ∀ x:E4,|x 0|≤ε/2→
    ∀ n m(c:Fin n→ℂ)(d:Fin m→ℂ)(F F':Fin n→Wd)(K K':Fin m→Wd),
      (∀i,Positive(F i)∧Reflected o(F i)(F' i))→
      (∀j,Positive(K j)∧Reflected o(K j)(K' j))→
      ‖normalTerm c d F K l s ε x‖≤
        C/ε^((wordWeight l+1)/2)*
          Real.sqrt(form SLabels c c F' F).re*
          Real.sqrt(form SLabels d d K' K).re

#print axioms LinearJets.RadialGaussian.fullInsertionKernel
end LinearJets.RadialGaussian
