import ActualFirstStationaryUncutWilsonJet432
import ActualOrdinaryStationaryNextQuarticResidual432

/-! Exact physical FIRST compound outgoing cubic/quartic signed
coefficients from the raw hard fine Wilson germ and one soft noise.
The literal full top canonical C3/C4 match through degree4 is
required upstream; these do NOT replace stored positive occurrences.
The ordinary output base uses the actual hard-two history then
one soft step; no bare-only gauge base is substituted. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstHardMid3_432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential (N*2)):FirstStationaryPotential N:=
  fun e=>
    let x:=Paper.fineSite (e.1.1+actualCenteredFineShift N L cutF)
    let u:=fun c=>A ((x,e.1.2),c)
    let v:=fun c=>A ((x+Paper.unitStep e.1.2,e.1.2),c)
    (1/12:ℝ)*(actualOrdinaryColorBracket u
      (fun c=>actualOrdinaryColorBracket u v c) e.2+
      actualOrdinaryColorBracket v (fun c=>actualOrdinaryColorBracket v u c) e.2)

/-- Raw hard two-link Lie germ divided by t before the actual
soft exp-coordinate predictor, with no division at t=0. -/
def actualFirstHardMidGerm3_432 (step:ActualOrdinaryHistoryStep)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))(t:ℝ):
    FirstStationaryPotential N :=
  actualFirstHardMid1_432 step.L cutF A+
    t • actualFirstHardMid2_432 step.L cutF A+
    t^2 • actualFirstHardMid3_432 step.L cutF A

/-- Third SINE of the actual composite noise. The true ordinary
QGerm3 includes normalized quaternion mean and frame jets; inserting
the literal hard Taylor germ before it includes ALL mixed Q2 and
Q1 hard terms. Actual physical channel predecessor is applied once. -/
def actualFirstHardSoftNoise3_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(h:ActualOrdinaryStationaryChannel)
    (A:FirstStationaryPotential (N*2))(B:FirstStationaryPotential M):
    FirstStationaryPotential M :=
  let ctr:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let Bh:=actualOrdinarySignedPotential 0 h B
  fun e=>(1/6:ℝ)*
    (iteratedFDeriv ℝ 3 (fun t:ℝ=>
      let Vt:=actualOrdinarySignedPotential ctr h (actualFirstHardMidGerm3_432 step cutF A t)
      actualOrdinaryPredictorLieRead
        (actualFrameExp (fun c=>t*Bh (e.1,c))*
          star (actualOrdinaryStationaryQGerm3_432 step data cutF Vt e.1 t)) e.2) 0)
      (fun _=>1)

def actualFirstUncutE3_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ActualFirstUncutStationaryRow432 N M→ℝ
  | .inl p=>actualOrdinaryStationaryF3_432 A p
  | .inr p=>actualOrdinaryStationaryChannelScale*Real.sqrt step.κ*
      actualFirstHardSoftNoise3_432 step data cutF p.1 A B p.2

/-- Sine-square row correction uses the true color norm fourth,
not the fourth power of a scaled single color row. Fine Wilson
appears ONCE; soft stiffness κ and 384 averaging enter ONCE. -/
def actualFirstUncutChordQuartic432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  (1/8:ℝ)*(∑ p:Paper.Lattice (N*2)×HistTwo,
    (∑ c:Fin 3,actualOrdinaryStationaryF1 A (p.1,p.2,c)^2)^2)+
  (step.κ/8)*(∑ h:ActualOrdinaryStationaryChannel,
    let Bh:=actualOrdinarySignedPotential 0 h B
    let Q1:=actualFirstHardSoftQ1_432 step data cutF h A
    ∑ p:ActualStationaryLink M,(∑ c:Fin 3,(Bh (p,c)-Q1 (p,c))^2)^2)/
      (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualFirstUncutS4_432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  let E1:=actualFirstUncutE1_432 step data cutF A B
  let E2:=actualFirstUncutE2_432 step data cutF A B
  let E3:=actualFirstUncutE3_432 step data cutF A B
  (∑ i:ActualFirstUncutStationaryRow432 N M,E1 i*E3 i+(1/2:ℝ)*(E2 i)^2)+
    actualFirstUncutChordQuartic432 step data cutF A B

def actualFirstUncutOutputCubic432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  actualFirstUncutS3_432 step data cutF
    (actualFirstUncutAlinear432 step data cutF T B) B

def actualFirstUncutOutputQuartic432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  let A:=actualFirstUncutAlinear432 step data cutF T B
  let F:=actualFirstUncutForce2_432 step data cutF T A B
  let H:=actualFirstUncutHtree432 step data cutF T
  actualFirstUncutS4_432 step data cutF A B-
    (1/2:ℝ)*∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j

/-- The output base functions use the actual hard-two gauge history
at [] and append the single fixed special soft step. This is not
the raw top H=I, nor the separate bare ordinary-only history. -/
def actualFirstUncutNextCubicResidual432 (step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M):ℝ:=
  actualFirstUncutOutputCubic432 step data cutF T B-
    actualOrdinaryOutputBaseCubic432 [] step row B

def actualFirstUncutNextQuarticResidual432 {New3:Type}
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (new3:New3→ActualOrdinaryClassicalC3Record M)
    (B:FirstStationaryPotential M):ℝ:=
  actualFirstUncutOutputQuartic432 step data cutF T B-
    actualOrdinaryOutputBaseQuartic432 [] step row B-
    actualOrdinaryClassicalC3QuarticComplete432 new3 B

/-- Literal complete first physical Gram, not the selected C. -/
theorem actualFirstUncutTreeGramSquare432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (a:actualOrdinaryStationaryActive T→ℝ):
    let L:=actualFirstUncutLtree432 step data cutF T
    let H:=actualFirstUncutHtree432 step data cutF T
    (∑ i:ActualFirstUncutStationaryRow432 N M,(∑ j,L i j*a j)^2)=
      ∑ j:actualOrdinaryStationaryActive T,a j*(H *ᵥ a) j:=by
  classical
  let L:=actualFirstUncutLtree432 step data cutF T
  change (∑ i,(∑ j,L i j*a j)^2)=∑ j,a j*((Lᵀ*L) *ᵥ a) j
  calc
    _=∑ i,∑ j,a j*(L i j*(∑ k,L i k*a k)):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑ j,∑ i,a j*(L i j*(∑ k,L i k*a k)):=Finset.sum_comm
    _=∑ j,a j*(∑ i,L i j*(∑ k,L i k*a k)):=by
      simp_rw [Finset.mul_sum]
    _=∑ j,a j*(∑ k,(∑ i,L i j*L i k)*a k):=by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=_:=by simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]

/-- Exact FIRST stationary quartic exchange. The true full
raw-fine tree nonsingularity supplies hsolve; no window inverse. -/
theorem actualFirstUncutStationaryQuarticEliminate432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree (N*2))
    (B:FirstStationaryPotential M)
    (hsolve:
      let A:=actualFirstUncutAlinear432 step data cutF T B
      let F:=actualFirstUncutForce2_432 step data cutF T A B
      let H:=actualFirstUncutHtree432 step data cutF T
      H *ᵥ (H⁻¹ *ᵥ F)=F):
    let A:=actualFirstUncutAlinear432 step data cutF T B
    let F:=actualFirstUncutForce2_432 step data cutF T A B
    let H:=actualFirstUncutHtree432 step data cutF T
    let L:=actualFirstUncutLtree432 step data cutF T
    let a2:=-(H⁻¹ *ᵥ F)
    (1/2:ℝ)*(∑ i:ActualFirstUncutStationaryRow432 N M,(∑ j,L i j*a2 j)^2)+
      (∑ j:actualOrdinaryStationaryActive T,F j*a2 j)=
    -(1/2:ℝ)*∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j:=by
  classical
  let A:=actualFirstUncutAlinear432 step data cutF T B
  let F:=actualFirstUncutForce2_432 step data cutF T A B
  let H:=actualFirstUncutHtree432 step data cutF T
  let L:=actualFirstUncutLtree432 step data cutF T
  let a2:=-(H⁻¹ *ᵥ F)
  change (1/2:ℝ)*(∑ i,(∑ j,L i j*a2 j)^2)+(∑ j,F j*a2 j)=_
  have hGram:=actualFirstUncutTreeGramSquare432 step data cutF T a2
  change (∑ i,(∑ j,L i j*a2 j)^2)=∑ j,a2 j*(H *ᵥ a2) j at hGram
  change H *ᵥ (H⁻¹ *ᵥ F)=F at hsolve
  have hs:H *ᵥ a2= -F:=by
    funext j
    have he:=congrFun hsolve j
    change (H *ᵥ (-(H⁻¹ *ᵥ F))) j=(-F) j
    simp only [Matrix.mulVec,dotProduct,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    exact congrArg Neg.neg he
  rw [hGram,hs]
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have ha: (∑ j:actualOrdinaryStationaryActive T,a2 j*F j)=∑ j,F j*a2 j:=by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ha]
  have hb:(∑ j:actualOrdinaryStationaryActive T,F j*a2 j)=
      -(∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j):=by
    simp [a2,mul_neg,Finset.sum_neg_distrib]
  rw [hb]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstUncutStationaryQuarticEliminate432
