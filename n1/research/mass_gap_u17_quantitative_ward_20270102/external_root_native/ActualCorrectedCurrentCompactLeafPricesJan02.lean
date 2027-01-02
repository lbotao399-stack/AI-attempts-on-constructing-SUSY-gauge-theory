import ActualCorrectedCurrentSixStaticPriceJan02
import ActualCorrectedCurrentNonratioJan02
import B7ActualOldChronologicalOneUsedClassical432
import B7ActualOldLoopC2PhysicalCoverRecord432
import Mathlib.Tactic

/-! Literal C2/C3/C4 and Ell label compact prices. The untracked
old actualStationaryBasedValue requires the true curvature-coordinate
source identity before hBased can be discharged. No native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {N:ℕ+}

def actualCompactC2PriceJan02(r:ActualOldLoopC2Record432 N):ℝ:=12*|r.coeff|
def actualCompactC3PriceJan02(r:ActualOrdinaryClassicalC3Record N):ℝ:=
  8*∑c:Fin 3→Fin 3,|r.coeff*r.tint c|
def actualCompactC4PriceJan02(r:ActualOrdinaryClassicalC4Record N):ℝ:=
  16*∑c:Fin 4→Fin 3,|r.coeff*r.tint c|

theorem actualCompactC2BoundJan02(r:ActualOldLoopC2Record432 N)(U:Paper.GaugeField N)
    (hr:∀j:Fin 2,∀c:Fin 3,‖actualStationaryBasedValue U r.root (actualOldLoopC2Based432 r j) c‖≤2):
    ‖actualOldLoopC2Value432 r U‖≤actualCompactC2PriceJan02 r:=by
  unfold actualOldLoopC2Value432 actualCompactC2PriceJan02
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm 12]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∑c:Fin 3,‖actualStationaryBasedValue U r.root (actualOldLoopC2Based432 r 0) c*
      actualStationaryBasedValue U r.root (actualOldLoopC2Based432 r 1) c‖:=norm_sum_le _ _
    _≤∑c:Fin 3,(4:ℝ):=Finset.sum_le_sum fun c _=>by
      rw [norm_mul]
      exact (mul_le_mul (hr 0 c) (hr 1 c) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    _=_:=by norm_num

theorem actualCompactC3BoundJan02(r:ActualOrdinaryClassicalC3Record N)(U:Paper.GaugeField N)
    (hr:∀j:Fin 3,∀c:Fin 3,‖actualStationaryBasedValue U r.root (actualClassicalC3Based r j) c‖≤2):
    ‖actualOldPriorC3UnitValue432 r U‖≤actualCompactC3PriceJan02 r:=by
  unfold actualOldPriorC3UnitValue432 actualCompactC3PriceJan02
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod,mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∏j:Fin 3,(2:ℝ):=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hr j (c j))
    _=_:=by norm_num

theorem actualCompactC4BoundJan02(r:ActualOrdinaryClassicalC4Record N)(U:Paper.GaugeField N)
    (hr:∀j:Fin 4,∀c:Fin 3,‖actualStationaryBasedValue U r.root (actualClassicalC4Based r j) c‖≤2):
    ‖actualOldPriorC4UnitValue432 r U‖≤actualCompactC4PriceJan02 r:=by
  unfold actualOldPriorC4UnitValue432 actualCompactC4PriceJan02
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_prod,mul_comm 16]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∏j:Fin 4,(2:ℝ):=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hr j (c j))
    _=_:=by norm_num

variable {n:ℕ}[NeZero n]
theorem actualCompactChordLeTwoJan02(U:SU2):chord U≤2:=by
  have hu:=physicalUnitNorm U
  have hs:=chord_sq U
  have h0:0≤chord U:=Real.sqrt_nonneg _
  have h1:-1≤(fundamental U 0 0).re:=by nlinarith
  nlinarith

def actualCompactEllColumnPriceJan02(F:FlatSymbol HistTwo HistTwo)
    (p:RegisteredFace n)(q:ActualOldNativeEllColumn432):ℝ:=
  6*|actualPhysicalFourierCoefficient F q.1 p.2 q.2|
def actualCompactEllPairPriceJan02(F:FlatSymbol HistTwo HistTwo)
    (p:RegisteredFace n)(q q':ActualOldNativeEllColumn432):ℝ:=
  (3/2)*actualCompactEllColumnPriceJan02 F p q * actualCompactEllColumnPriceJan02 F p q'

theorem actualCompactEllColumnBoundJan02(F:FlatSymbol HistTwo HistTwo)
    (U:Config n)(p:RegisteredFace n)(q:ActualOldNativeEllColumn432)(a:Fin 3)
    (hT:∀c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c|≤1):
    |actualOldNativeEllColumnValue432 F U p q a|≤actualCompactEllColumnPriceJan02 F p q:=by
  unfold actualOldNativeEllColumnValue432 actualCompactEllColumnPriceJan02
  dsimp only
  rw [abs_mul,mul_comm 6]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∑c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c*
       faceK U (actualOldNativeEllColumnTarget432 p q).1
        (orderedFaceAxis (actualOldNativeEllColumnTarget432 p q).2 0)
        (orderedFaceAxis (actualOldNativeEllColumnTarget432 p q).2 1) c|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ c:Fin 3,(2:ℝ):=by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      have hk:|faceK U (actualOldNativeEllColumnTarget432 p q).1
        (orderedFaceAxis (actualOldNativeEllColumnTarget432 p q).2 0)
        (orderedFaceAxis (actualOldNativeEllColumnTarget432 p q).2 1) c|≤2:=
        (curvatureAbs _ c).trans (actualCompactChordLeTwoJan02 _)
      exact (mul_le_mul (hT c) hk (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    _=_:=by norm_num

theorem actualCompactEllPairBoundJan02(F:FlatSymbol HistTwo HistTwo)
    (U:Config n)(p:RegisteredFace n)(q q':ActualOldNativeEllColumn432)(t rsel:ℝ)
    (hT:∀a c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c|≤1)
    (hT':∀a c:Fin 3,|gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q') a c|≤1):
    |actualOldNativeEllPair432 F U t rsel p q q'|≤actualCompactEllPairPriceJan02 F p q q':=by
  unfold actualOldNativeEllPair432 actualCompactEllPairPriceJan02
  split
  · rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have h:|∑a:Fin 3,actualOldNativeEllColumnValue432 F U p q a *actualOldNativeEllColumnValue432 F U p q' a|
       ≤∑a:Fin 3,actualCompactEllColumnPriceJan02 F p q*actualCompactEllColumnPriceJan02 F p q':=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (actualCompactEllColumnBoundJan02 F U p q a (hT a))
        (actualCompactEllColumnBoundJan02 F U p q' a (hT' a))
        (abs_nonneg _) (by unfold actualCompactEllColumnPriceJan02;positivity)
    norm_num at h
    linarith
  · simp
    unfold actualCompactEllColumnPriceJan02
    positivity

section Physical
variable {m:ℕ}[NeZero m]
variable (X: Input (n:=n)(m:=m)(F:=RegisteredFace n)(B:=RegisteredBond m)
    (C:=RegisteredFace m)(K:=RegisteredComplement m))

/-- Actual eAll compact price by original physical registered row
and actual uniform unweighted ell row bound (weighted theorem at
rate zero). No selector differentiation and no moving Q denominator. -/
def actualCompactRegisteredEAllPriceJan02(cd κ E:ℝ):
    InputRow (RegisteredFace n) (RegisteredBond m)→ℝ
  | .inl (_,i,_)=>if i=0 then 2*Real.sqrt cd else 2*E
  | .inr _=>2*Real.sqrt κ

theorem actualCompactRegisteredEAllBoundJan02(E:ℝ)
    (hEll:∀p:RegisteredFace n×Fin 3,∑q,|X.ell p q|≤E):
    ∀a,|eAll X.eval a|≤actualCompactRegisteredEAllPriceJan02 X.cd X.κ E a:=by
  intro a
  rcases a with ⟨p,i,c⟩|⟨b,c⟩
  · by_cases hi:i=0
    · subst i
      unfold Input.eval eAll physicalRows actualCompactRegisteredEAllPriceJan02
      simp only [Sum.elim_inl,if_true,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ((curvatureAbs _ c).trans (actualCompactChordLeTwoJan02 _))
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    · unfold Input.eval eAll physicalRows actualCompactRegisteredEAllPriceJan02
      simp only [Sum.elim_inl,hi,if_false]
      unfold Matrix.mulVec dotProduct
      calc
        _≤∑q:RegisteredFace n×Fin 3,|X.ell (p,c) q*faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2|:=
          Finset.abs_sum_le_sum_abs _ _
        _≤∑q:RegisteredFace n×Fin 3,|X.ell (p,c) q|*2:=by
          apply Finset.sum_le_sum
          intro q _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((curvatureAbs _ q.2).trans (actualCompactChordLeTwoJan02 _)) (abs_nonneg _)
        _≤_:=by rw [←Finset.sum_mul];nlinarith [hEll (p,c)]
  · unfold Input.eval eAll physicalRows actualCompactRegisteredEAllPriceJan02
    simp only [Sum.elim_inr,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((curvatureAbs _ c).trans (actualCompactChordLeTwoJan02 _))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
end Physical

end Step17Source.Occupied.Marked
