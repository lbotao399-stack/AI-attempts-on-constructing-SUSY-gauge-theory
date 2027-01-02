import ActualOldNativePathWeakAdjoint432
import ActualOldNativePhysicalEndpointMass432
import ActualOldNativePhysicalAbsEntry432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
local instance (p:Prop):Decidable p:=Classical.propDecidable p
theorem actualOldNativeAnnularRelativePathEntry432
    (U V:Config n)(x:Site n)(p:List Step)(a b:Fin 3)(δ:ℝ)
    (h:∀e:Link n,actualOldNativeRelativeChord432 (U e) (V e)≤δ):
    |gaugeTransportEntry U x p a b-gaugeTransportEntry V x p a b|≤2*δ*p.length:=by
  have hPath:=actualOldNativeStoredPathChordSum432 U V x p
  have hList:∀l:List (Link n),((l.map (fun e=>actualOldNativeRelativeChord432 (U e) (V e))).sum)≤δ*l.length:=by
    intro l
    induction l with
    | nil=>simp
    | cons e l ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [h e,ih]
  have hlenAux:∀(p:List Step)(x:Site n),(actualRouteReads x p).length=p.length:=by
    intro p
    induction p with
    | nil=>intro x;rfl
    | cons s p ih=>intro x;simp [actualRouteReads,ih]
  have hT:=hPath.trans (hList _)
  rw [hlenAux] at hT
  have he:|gaugeTransportEntry U x p a b-gaugeTransportEntry V x p a b|≤
      2*actualOldNativeRelativeChord432 (signedTransport U x p) (signedTransport V x p):=by
    simpa [gaugeTransportEntry,adMatrix,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      actualOldNativeRelativeChord432] using actualAdjointEntryChord (signedTransport U x p) (signedTransport V x p) a b
  exact he.trans ((mul_le_mul_of_nonneg_left hT (show (0:ℝ)≤2 by norm_num)).trans_eq (by ring))

theorem actualOldNativeAnnularRelativeContourEntry432
    {A B:Type}(T:FlatSymbol A B)(U V:Config n)(R:ℕ)
    (x y:Site n)(a:A)(b:B)(ca cb:Fin 3)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hc:∀z,|actualPhysicalFourierCoefficient T z a b|≤H z)
    (hpath:∀z,|gaugeTransportEntry U x (canonicalRoute z) ca cb-
      gaugeTransportEntry V x (canonicalRoute z) ca cb|≤J z):
    |actualCanonicalGaugeCoefficient T U R x y a b ca cb-
      actualCanonicalGaugeCoefficient T V R x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then H z*J z else 0:=by
  let Q:LiftVector→ℝ:=fun z=>if endSigned x (canonicalRoute z)=y then H z*J z else 0
  have hQ0:∀z,0≤Q z:=by intro z;unfold Q;split;exact mul_nonneg (h0 z) (hJ z);exact le_rfl
  have hQ:Summable Q:=Summable.of_nonneg_of_le hQ0
    (fun z=>by unfold Q;split;exact le_rfl;exact mul_nonneg (h0 z) (hJ z)) hH
  unfold actualCanonicalGaugeCoefficient
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun u _=>?_)).trans
    (actualOldNativeRegisteredFiniteCoverPositiveSum432 Q hQ0 hQ R)
  let z:=boundedLiftVector R u
  change |(if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry U x (canonicalRoute z) ca cb else 0)-
    (if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry V x (canonicalRoute z) ca cb else 0)|≤Q z
  by_cases hz:(canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y
  · simp only [hz.1,hz.2,true_and,if_true,Q]
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (hc z) (hpath z) (abs_nonneg _) (h0 z)
  · simpa [hz] using hQ0 z

theorem actualOldNativeAnnularRelativeContourRows432
    {A B:Type}[Fintype B](T:FlatSymbol A B)(U V:Config n)(R:ℕ)
    (x:Site n)(a:A)(ca:Fin 3)(H J:LiftVector→ℝ)
    (hH:Summable (fun z=>H z*J z))(h0:∀z,0≤H z)(hJ:∀z,0≤J z)
    (hc:∀z b,|actualPhysicalFourierCoefficient T z a b|≤H z)
    (hpath:∀z cb,|gaugeTransportEntry U x (canonicalRoute z) ca cb-
      gaugeTransportEntry V x (canonicalRoute z) ca cb|≤J z):
    ∑y:Site n×B×Fin 3,|actualCanonicalGaugeCoefficient T U R x y.1 a y.2.1 ca y.2.2-
      actualCanonicalGaugeCoefficient T V R x y.1 a y.2.1 ca y.2.2|≤
      (Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z*J z:=by
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z*J z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeAnnularRelativeContourEntry432 T U V R x y.1 a y.2.1 ca y.2.2 H J hH h0 hJ
        (fun z=>hc z y.2.1) (fun z=>hpath z y.2.2))
    _≤_:=actualOldNativeSameLevelRowIndicatorMass432 (E:=B×Fin 3) x (fun z=>H z*J z) hH
      (fun z=>mul_nonneg (h0 z) (hJ z))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRelativePathEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRelativeContourEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRelativeContourRows432
