import ActualPeriodicFourierHorizontalShift432
import ActualPhysicalFourierBoxFubini432
import ActualOrdinaryEllCoverGeomCore432
import ActualRegularHistoryPoleSeamAlgebra432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval Topology

/-- True signed shift height on each actual lifted physical
integer exponent. Zero exponent has no imaginary displacement. -/
def actualEllFourierHeight432 (η:ℝ)(z:LiftVector)(i:Fin 4):ℝ:=
  -η*(if z i<0 then -1 else if z i=0 then 0 else 1)

/-- Partial actual contour shift of the four independent physical
momentum axes. S records only axes already shifted, not a new law. -/
def actualEllPartialPoint432 (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))
    (p:Momentum):HistMomentum:=
  fun i=>(p i:ℂ)+(if i∈S then (actualEllFourierHeight432 η z i:ℂ) else 0)*Complex.I

def actualEllComplexDot432 (p:HistMomentum)(z:LiftVector):ℂ:=
  ∑ i,p i*(z i:ℂ)


theorem actualEllComplexDotUpdate432 (p:HistMomentum)(z:LiftVector)(i:Fin 4)(d:ℂ):
    actualEllComplexDot432 (Function.update p i (p i+d)) z=
      actualEllComplexDot432 p z+d*(z i:ℂ):=by
  have h:Function.update p i (p i+d)=
      fun j=>p j+if j=i then d else 0:=by
    funext j
    by_cases hj:j=i <;> simp [hj]
  rw [h]
  unfold actualEllComplexDot432
  simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  simp


/-- Same partial point changing the real i-coordinate, when i
has not yet shifted. Exact insertNth on the true physical box. -/
theorem actualEllPartialPointInsert432
    (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(hi:i∉S)
    (y:Fin 3→ℝ)(x:ℝ):
    actualEllPartialPoint432 η z S (i.insertNth x y)=
      Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i (x:ℂ):=by
  funext j
  by_cases hj:j=i
  · subst j
    simp [actualEllPartialPoint432,hi,Fin.insertNth_apply_same]
  · obtain ⟨r,rfl⟩:=Fin.exists_succAbove_eq hj
    simp [actualEllPartialPoint432,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]

theorem actualEllPartialPointShiftInsert432
    (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(hi:i∉S)
    (y:Fin 3→ℝ)(x:ℝ):
    actualEllPartialPoint432 η z (insert i S) (i.insertNth x y)=
      Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i
        ((x:ℂ)+(actualEllFourierHeight432 η z i:ℂ)*Complex.I):=by
  funext j
  by_cases hj:j=i
  · subst j
    simp [actualEllPartialPoint432,Fin.insertNth_apply_same]
  · obtain ⟨r,rfl⟩:=Fin.exists_succAbove_eq hj
    simp [actualEllPartialPoint432,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]


def actualOrdinaryEllShift432 (η:ℝ)(z:LiftVector)(p:Momentum):HistMomentum:=
  fun μ=>(p μ:ℂ)-Complex.I*(η:ℂ)*
    (if z μ<0 then -1 else if z μ=0 then 0 else 1)


/-- Exact sign-height price of one physical lifted Fourier axis. -/
theorem actualEllHeightPrice432 (η:ℝ)(z:LiftVector)(i:Fin 4):
    actualEllFourierHeight432 η z i*(z i:ℝ)= -η*((z i).natAbs:ℝ):=by
  by_cases hn:z i<0
  · have hnat : ((z i).natAbs:ℝ)=-(z i:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun n:ℤ=>(n:ℝ)) (Int.ofNat_natAbs_of_nonpos hn.le)
    simp only [actualEllFourierHeight432,if_pos hn,hnat]
    ring
  · have hnat : ((z i).natAbs:ℝ)=(z i:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n:ℤ=>(n:ℝ)) (Int.natAbs_of_nonneg (le_of_not_gt hn))
    by_cases hz:z i=0
    · simp [actualEllFourierHeight432,hz]
    · simp only [actualEllFourierHeight432,if_neg hn,if_neg hz,hnat]
      ring

theorem actualEllPartialFullPoint432 (η:ℝ)(z:LiftVector)(p:Momentum):
    actualEllPartialPoint432 η z Finset.univ p=actualOrdinaryEllShift432 η z p:=by
  funext i
  unfold actualEllPartialPoint432 actualOrdinaryEllShift432 actualEllFourierHeight432
  simp only [Finset.mem_univ,if_true]
  by_cases hn:z i<0 <;> by_cases hz:z i=0 <;> simp [hn,hz,Complex.ofReal_mul] <;> ring

theorem actualEllPartialEmptyPoint432 (η:ℝ)(z:LiftVector)(p:Momentum):
    actualEllPartialPoint432 η z ∅ p=(fun i=>(p i:ℂ)):=by
  funext i
  simp [actualEllPartialPoint432]

/-- The actual complex phase with all four signed heights is
the original real phase plus the physical negative exponent
sum. No imaginary sign or volume ambiguity. -/
theorem actualEllAllAxesPhase432 (η:ℝ)(z:LiftVector)(p:Momentum):
    -Complex.I*actualEllComplexDot432 (actualEllPartialPoint432 η z Finset.univ p) z=
      -Complex.I*(dotLift p z:ℂ)+
      ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ):=by
  unfold actualEllComplexDot432
  rw [Finset.mul_sum]
  calc
    _=∑ i:Fin 4,(-Complex.I*((p i:ℂ)*(z i:ℂ))+
      ((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)):=by
      apply Finset.sum_congr rfl
      intro i _
      simp [actualEllPartialPoint432] <;> push_cast <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    _= -Complex.I*(dotLift p z:ℂ)+
      ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ):=by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i:Fin 4,-Complex.I*((p i:ℂ)*(z i:ℂ))) = -Complex.I*(dotLift p z:ℂ) := by
        unfold dotLift
        push_cast
        rw [Finset.mul_sum]
      have h2 : (∑ i:Fin 4,((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)) = ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ) := by
        rw [show (∑ i:Fin 4,((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)) = ∑ i:Fin 4,((-η*((z i).natAbs:ℝ)):ℂ) from Finset.sum_congr rfl (fun i _=>by simpa only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_intCast,Complex.ofReal_natCast] using congrArg Complex.ofReal (actualEllHeightPrice432 η z i))]
        unfold actualOrdinaryEllCoverLength432
        push_cast
        rw [Finset.mul_sum]
      rw [h1,h2]



theorem actualEllHeightAbs432 (η:ℝ)(hη:0≤η)(z:LiftVector)(i:Fin 4):
    |actualEllFourierHeight432 η z i|≤η:=by
  unfold actualEllFourierHeight432
  by_cases hn:z i<0 <;> by_cases hz:z i=0 <;> simp [hn,hz,abs_neg,abs_of_nonneg hη,hη]


def actualPhysicalScalarComplexCoeff432 (f:Momentum→ℂ)(z:LiftVector):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*∫p in physicalMomentumBox,
    Complex.exp (-Complex.I*(dotLift p z:ℂ))*f p


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllAllAxesPhase432
