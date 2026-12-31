import FreePhysicalPairGram
import FreeMatchingSignsLite
import FreeOpenAmplitudeGramLite
import FreePermutationGramLite

/-! Concrete finite open-leg amplitudes of the actual Gaussian label
kernel. These are scalar wave functions on finitely many shell/color/
polarization variables, not an assumed Fock Hilbert-space object. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

structure OpenTerm(k:ℕ) where
  c:ℂ
  legs:List(Tagged k)

def retainLeg {k:ℕ}(a:Tagged k)(T:OpenTerm k):OpenTerm k:=
  ⟨T.c,a::T.legs⟩

def pairTermCoeff {k:ℕ}(x:Fin k→R4)(a:Tagged k)(l:List(Tagged k))
    (j:Fin l.length):ℂ:=
  if a.slot≠(l.get j).slot ∧ isOdd a.atom=isOdd(l.get j).atom then
    pairSign a(l.take j.val)*pairKernel a.atom(l.get j).atom(x a.slot-x(l.get j).slot)
  else 0

def internalTerms {k:ℕ}(x:Fin k→R4):ℕ→List(Tagged k)→List(OpenTerm k)
  | 0,l => if l.isEmpty then [⟨1,[]⟩] else []
  | _+1,[] => [⟨1,[]⟩]
  | n+1,a::l =>
    (internalTerms x n l).map(retainLeg a) ++
      (List.ofFn fun j:Fin l.length=>
        (internalTerms x n (l.take j.val++l.drop(j.val+1))).map fun T=>
          ⟨pairTermCoeff x a l j*T.c,T.legs⟩).flatten

def taggedWord {k:ℕ}(w:Fin k→FreeMonoid Factor):List(Tagged k):=
  (List.ofFn fun i=>(FreeMonoid.toList(w i)).map fun a=>(⟨i,a⟩:Tagged k)).flatten

abbrev EvenMode:=P3×(Fin 3×Fin 3)
abbrev OddMode:=P3×(Fin 3×Fin 4)
abbrev Sector(s t:ℕ):=(Fin s→EvenMode)×(Fin t→OddMode)

def evenModeMeasure:Measure EvenMode:=shellMeasure.prod Measure.count
def oddModeMeasure:Measure OddMode:=shellMeasure.prod Measure.count

def sectorMeasure(s t:ℕ):Measure(Sector s t):=
  (Measure.pi fun _:Fin s=>evenModeMeasure).prod
    (Measure.pi fun _:Fin t=>oddModeMeasure)

def sectorWeight(s t:ℕ):ℝ:=((s.factorial:ℝ)*(t.factorial:ℝ))⁻¹

def atEven {k:ℕ}(x:Fin k→R4)(a:Tagged k)(p:EvenMode):ℂ:=
  evenWave p.1 a.atom p.2*
    positivePhase p.1 (x a.slot 3)(fun i=>x a.slot(Fin.castSucc i))

def atOdd {k:ℕ}(x:Fin k→R4)(a:Tagged k)(p:OddMode):ℂ:=
  oddWave p.1 a.atom p.2*
    positivePhase p.1 (x a.slot 3)(fun i=>x a.slot(Fin.castSucc i))

def evenLegs {k:ℕ}(l:List(Tagged k)):=l.filter fun a=> !(isOdd a.atom)
def oddLegs {k:ℕ}(l:List(Tagged k)):=l.filter fun a=>isOdd a.atom

/-- Unnormalized symmetrizer/antisymmetrizer on literal open legs.
Weight 1/(s!t!) appears once in the outer Gram. -/
def openSymAlt {k:ℕ}(x:Fin k→R4)(l:List(Tagged k))
    (s t:ℕ)(p:Sector s t):ℂ:=
  if he:(evenLegs l).length=s then
    if ho:(oddLegs l).length=t then
      (∑ π:Equiv.Perm(Fin s),∏ i:Fin s,
          atEven x ((evenLegs l).get (Fin.cast he.symm i)) (p.1(π i)))*
      (∑ π:Equiv.Perm(Fin t),(π.sign:ℤ) • (∏ i:Fin t,
          atOdd x ((oddLegs l).get (Fin.cast ho.symm i)) (p.2(π i))))
    else 0
  else 0

def pointWordAmp {k:ℕ}(x:Fin k→R4)(w:Fin k→FreeMonoid Factor)
    (s t:ℕ)(p:Sector s t):ℂ:=
  let l:=taggedWord w
  ((internalTerms x l.length l).map fun T=>T.c*openSymAlt x T.legs s t p).sum

def pointRawAmp {k:ℕ}(x:Fin k→E4)(P:Fin k→Raw)(s t:ℕ)(p:Sector s t):ℂ:=
  let c:=fun i=>coefficients(RadialRaw.expand(P i))
  ∑ w∈Fintype.piFinset(fun i:Fin k=>(c i).support),
    (∏ i,c i(w i))*pointWordAmp (oldCoords∘x) w s t p

def pointLabelAmp {k:ℕ}(x:Fin k→E4)(V:Fin k→Label)(s t:ℕ)(p:Sector s t):ℂ:=
  pointRawAmp x (fun i=>rawRepresentative(V i)) s t p

def wordAmp(F:Wd)(s t:ℕ)(p:Sector s t):ℂ:=
  ∫ x:Fin F.length→E4,
    pointLabelAmp x (fun i=>(F.get i).1) s t p*
      ∏ i,(F.get i).2(x i)

def maxWordFactors(F:Wd):ℕ:=
  ∑ i:Fin F.length,
    ((coefficients (RadialRaw.expand(rawRepresentative (F.get i).1))).support.sup
       fun w=>w.toList.length)

def rosterBound {n:ℕ}(F:Fin n→Wd):ℕ:=
  Finset.univ.sup fun i=>maxWordFactors(F i)

theorem sectorWeight_nonneg(s t:ℕ):0≤sectorWeight s t:=by unfold sectorWeight;positivity

/-- Exact concrete amplitudes and finite sector roster, rather than
existential arbitrary Hilbert representations. Mathematical source is
the proved partial-matching factorization plus actual one-edge Gram,
absolute integrability and finite Fubini. This is the next typed
registration boundary. -/
structure OpenAmplitudeSource(o:Ops):Prop where
  gram : ∀ F F',Positive F→Reflected o F F'→∀ K,Positive K→∀ N,
    maxWordFactors F≤N→maxWordFactors K≤N→
    val SLabels (F'++K)=
      ∑ j:Fin(N+1)×Fin(N+1),(sectorWeight j.1.val j.2.val:ℂ)*
        FreeOpenAmplitudeGramLite.gram (I:=Fin 2)
          (sectorMeasure j.1.val j.2.val)
          (fun i=>if i=0 then wordAmp F j.1.val j.2.val else wordAmp K j.1.val j.2.val) 0 1
  integral : ∀ F K,Positive F→Positive K→∀ s t,
    Integrable(fun p=>conj(wordAmp F s t p)*wordAmp K s t p)(sectorMeasure s t)

theorem rosterBound_le {n:ℕ}(F:Fin n→Wd)(i:Fin n):
    maxWordFactors(F i)≤rosterBound F:=Finset.le_sup(Finset.mem_univ i)

theorem actual_reflection_positive (o:Ops)(h:OpenAmplitudeSource o) :
    ∀ n (c:Fin n→ℂ)(F F':Fin n→Wd),(∀ i,Positive(F i))→
      (∀ i,Reflected o(F i)(F' i))→0≤(form SLabels c c F' F).re:=by
  intro n c F F' hf hr
  let N:=rosterBound F
  let J:=Fin(N+1)×Fin(N+1)
  let X:=fun j:J=>Sector j.1.val j.2.val
  let A:=fun j:J=>fun i:Fin n=>wordAmp(F i)j.1.val j.2.val
  let μ:=fun j:J=>sectorMeasure j.1.val j.2.val
  let w:=fun j:J=>sectorWeight j.1.val j.2.val
  have eq:form SLabels c c F' F=
    ∑ j:J,(w j:ℂ)*(∑ i,∑ k,conj(c i)*c k*
      FreeOpenAmplitudeGramLite.gram (μ j)(A j) i k):=by
    unfold form
    simp_rw [h.gram (F _) (F' _) (hf _) (hr _) (F _) (hf _) N
      (rosterBound_le F _) (rosterBound_le F _)]
    simp only[FreeOpenAmplitudeGramLite.gram,A,μ,w,Fin.isValue,if_true,if_false]
    simp_rw[Finset.mul_sum]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw[Finset.sum_comm]
    simp_rw[Finset.mul_sum]
    ring
  rw[eq]
  exact FreeOpenAmplitudeGramLite.reflected_gram_nonneg μ A w
    (fun j=>sectorWeight_nonneg _ _) c (fun j i k=>h.integral _ _ (hf i)(hf k) _ _)

#print axioms LinearJets.RadialGaussian.actual_reflection_positive
end LinearJets.RadialGaussian

namespace LinearJets.RadialGaussian
theorem internalTerms_length {k:ℕ}(x:Fin k→R4)(n:ℕ)(l:List(Tagged k))
    (T:OpenTerm k)(h:T∈internalTerms x n l):T.legs.length≤l.length:=by
  induction n generalizing l T with
  | zero =>
    simp only[internalTerms] at h
    split at h
    · simp at h
      subst T
      simp
    · simp at h
  | succ n ih =>
    cases l with
    | nil =>
      simp[internalTerms] at h
      subst T
      simp
    | cons a l =>
      simp only[internalTerms,List.mem_append,List.mem_map,List.mem_flatten,List.mem_ofFn] at h
      rcases h with h|h
      · obtain⟨Z,hZ,rfl⟩:=h
        simp only[retainLeg,List.length_cons]
        exact Nat.succ_le_succ (ih _ _ hZ)
      · obtain ⟨Q,⟨j,rfl⟩,hQ⟩:=h
        obtain ⟨Z,hZ,rfl⟩:=List.mem_map.mp hQ
        have e:=ih _ _ hZ
        simp only[List.length_append,List.length_take,List.length_drop] at e
        simp[List.length_cons]
        omega

theorem open_parity_count {k:ℕ}(l:List(Tagged k)):
    (evenLegs l).length+(oddLegs l).length=l.length:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases h:isOdd a.atom <;> simp[evenLegs,oddLegs,List.filter_cons,h] at * <;> omega

theorem openSymAlt_zero {k:ℕ}(x:Fin k→R4)(l:List(Tagged k))(s t:ℕ)
    (p:Sector s t)(h:l.length<s+t):openSymAlt x l s t p=0:=by
  unfold openSymAlt
  split
  · rename_i he
    split
    · rename_i ho
      have e:=open_parity_count l
      omega
    · rfl
  · rfl

theorem pointWordAmp_zero {k:ℕ}(x:Fin k→R4)(w:Fin k→FreeMonoid Factor)
    (s t:ℕ)(p:Sector s t)(h:(taggedWord w).length<s+t):
    pointWordAmp x w s t p=0:=by
  unfold pointWordAmp
  apply List.sum_eq_zero
  intro c hc
  obtain⟨T,hT,rfl⟩:=List.mem_map.mp hc
  rw[openSymAlt_zero _ _ _ _ _ ((internalTerms_length _ _ _ _ hT).trans_lt h),mul_zero]

theorem taggedWord_length {k:ℕ}(w:Fin k→FreeMonoid Factor):
    (taggedWord w).length=∑ i,(w i).toList.length:=by
  simp[taggedWord,List.length_flatten,List.map_ofFn,←List.sum_ofFn]

theorem wordAmp_zero(F:Wd)(s t:ℕ)(p:Sector s t)(h:maxWordFactors F<s+t):
    wordAmp F s t p=0:=by
  unfold wordAmp pointLabelAmp pointRawAmp
  have hz (x:Fin F.length→E4):
      (let c:=fun i=>coefficients(RadialRaw.expand(rawRepresentative (F.get i).1))
       ∑ w∈Fintype.piFinset(fun i:Fin F.length=>(c i).support),
        (∏ i,c i(w i))*pointWordAmp (oldCoords∘x) w s t p)=0:=by
    dsimp
    apply Finset.sum_eq_zero
    intro w hw
    apply mul_eq_zero_of_right
    apply pointWordAmp_zero
    rw[taggedWord_length]
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) h
    intro i _
    exact Finset.le_sup (Fintype.mem_piFinset.mp hw i)
  simp_rw [hz,zero_mul,integral_zero]

#print axioms LinearJets.RadialGaussian.internalTerms_length
#print axioms LinearJets.RadialGaussian.wordAmp_zero
end LinearJets.RadialGaussian
