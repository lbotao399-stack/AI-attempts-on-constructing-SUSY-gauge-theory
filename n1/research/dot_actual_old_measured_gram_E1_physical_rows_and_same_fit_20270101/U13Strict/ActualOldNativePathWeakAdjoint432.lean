import OriginalActualNativeAdjointPathLipschitz851
import OriginalActualNativeGroupedPathPrice851
import ActualOldOrdinaryUncutFlatPhysicalRowsCoreUnified432

/-! Actual signed path weak/marked reads using the already native
operator-norm SU2 chord and actual adjoint entry Lipschitz theorem.
No duplicate Frobenius estimate or new color convention. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.L2Operator

def actualOldNativeRelativeChord432(u v:SU2):ℝ:=chord (u*v⁻¹)

theorem actualOldNativeRelativeChordNorm432(u v:SU2):
    actualOldNativeRelativeChord432 u v=‖fundamental u-fundamental v‖:=by
  apply le_antisymm _ (fundamentalRelativeNorm u v)
  rw [←fundamentalChordNorm, norm_sub_rev]
  have he:fundamental (u*v⁻¹)-1=(fundamental u-fundamental v)*fundamental v⁻¹:=by
    rw [sub_mul,←fund_mul,←fund_mul,mul_inv_cancel]
    rfl
  rw [he]
  exact (norm_mul_le _ _).trans_eq (by rw [fund_norm_one,mul_one])

theorem actualOldNativeRelativeChordInv432(u v:SU2):
    actualOldNativeRelativeChord432 u⁻¹ v⁻¹=actualOldNativeRelativeChord432 u v:=by
  rw [actualOldNativeRelativeChordNorm432,actualOldNativeRelativeChordNorm432,fund_inv,fund_inv]
  change ‖(fundamental u)ᴴ-(fundamental v)ᴴ‖=‖fundamental u-fundamental v‖
  rw [←Matrix.conjTranspose_sub]
  exact Matrix.l2_opNorm_conjTranspose _

theorem actualOldNativeRelativeChordMul432(u v a b:SU2):
    actualOldNativeRelativeChord432 (u*a) (v*b)≤actualOldNativeRelativeChord432 u v+actualOldNativeRelativeChord432 a b:=by
  rw [actualOldNativeRelativeChordNorm432,actualOldNativeRelativeChordNorm432,actualOldNativeRelativeChordNorm432,fund_mul,fund_mul]
  have he:fundamental u*fundamental a-fundamental v*fundamental b=
      (fundamental u-fundamental v)*fundamental a+fundamental v*(fundamental a-fundamental b):=by noncomm_ring
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans_eq (by rw [fund_norm_one,mul_one]))
    ((norm_mul_le _ _).trans_eq (by rw [fund_norm_one,one_mul]))

theorem actualOldNativeStoredPathChordSum432 {n:ℕ}[NeZero n]
    (U V:Config n)(x:Site n)(p:List Step):
    actualOldNativeRelativeChord432 (signedTransport U x p) (signedTransport V x p)≤
      ((actualRouteReads x p).map (fun e=>actualOldNativeRelativeChord432 (U e) (V e))).sum:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,actualRouteReads,actualOldNativeRelativeChordNorm432]
  | cons s p ih=>
    have hS:actualOldNativeRelativeChord432 (stepUnit U x s) (stepUnit V x s)=
        actualOldNativeRelativeChord432 (U (stepStoredLink x s)) (V (stepStoredLink x s)):=by
      cases s
      · rfl
      · simp [stepUnit,stepStoredLink,actualOldNativeRelativeChordInv432]
    simp only [signedTransport,actualRouteReads,List.map_cons,List.sum_cons]
    exact (actualOldNativeRelativeChordMul432 _ _ _ _).trans (add_le_add (le_of_eq hS) (ih (stepEnd x s)))

theorem actualOldNativeStoredPathSingleHit432 {n:ℕ}[NeZero n]
    (U V:Config n)(x:Site n)(p:List Step)(e:Link n)
    (hEq:∀f,f≠e→U f=V f):
    actualOldNativeRelativeChord432 (signedTransport U x p) (signedTransport V x p)≤
      ((actualRouteReads x p).count e:ℝ)*actualOldNativeRelativeChord432 (U e) (V e):=by
  apply (actualOldNativeStoredPathChordSum432 U V x p).trans
  have hMap:∀l:List (Link n),((l.map (fun f=>actualOldNativeRelativeChord432 (U f) (V f))).sum)=
      (l.count e:ℝ)*actualOldNativeRelativeChord432 (U e) (V e):=by
    intro l
    induction l with
    | nil=>simp
    | cons f l ih=>
      simp only [List.map_cons,List.sum_cons,List.count_cons,ih]
      by_cases hf:f=e
      · subst f;simp;ring
      · simp [hf,hEq f hf,actualOldNativeRelativeChordNorm432]
  rw [hMap]

theorem actualOldNativePathAdjointSingleHit432 {n:ℕ}[NeZero n]
    (U V:Config n)(x:Site n)(p:List Step)(e:Link n)
    (hEq:∀f,f≠e→U f=V f)(a b:Fin 3):
    |gaugeTransportEntry U x p a b-gaugeTransportEntry V x p a b|≤
      2*((actualRouteReads x p).count e:ℝ)*actualOldNativeRelativeChord432 (U e) (V e):=by
  have h:=actualAdjointEntryChord (signedTransport U x p) (signedTransport V x p) a b
  unfold gaugeTransportEntry
  have he:|adjColor (signedTransport U x p) a b-adjColor (signedTransport V x p) a b|≤
      2*actualOldNativeRelativeChord432 (signedTransport U x p) (signedTransport V x p):=by
    simpa [XuGap.ActualU1AdjointAlgebraU01.adMatrix,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,actualOldNativeRelativeChord432] using h
  exact he.trans ((mul_le_mul_of_nonneg_left (actualOldNativeStoredPathSingleHit432 U V x p e hEq)
    (by norm_num)).trans_eq (by ring))

theorem actualOldNativePathWeakAdjoint432 {n:ℕ}[NeZero n]
    (U:Config n)(x:Site n)(p:List Step)(δ:ℝ)(hδ:0≤δ)
    (hWeak:∀e∈actualRouteReads x p,chord (U e)≤δ)
    (a b:Fin 3):
    |gaugeTransportEntry U x p a b-(if a=b then 1 else 0)|≤2*δ*p.length:=by
  have hFlat:signedTransport (fun _:Link n=>1) x p=1:=actualOldFlatSignedTransport432 x p
  have hPath:=actualOldNativeStoredPathChordSum432 U (fun _=>1) x p
  rw [hFlat] at hPath
  have hList:∀l:List (Link n),(∀e∈l,chord (U e)≤δ)→
      ((l.map (fun e=>actualOldNativeRelativeChord432 (U e) 1)).sum)≤δ*l.length:=by
    intro l
    induction l with
    | nil=>simp
    | cons e l ih=>
      intro h
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have he:=h e List.mem_cons_self
      have hh:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
      have hE:actualOldNativeRelativeChord432 (U e) 1≤δ:=by simpa [actualOldNativeRelativeChord432] using he
      nlinarith only [hE,hh]
  have hlenAux:∀(p:List Step)(x:Site n),(actualRouteReads x p).length=p.length:=by
    intro p
    induction p with
    | nil=>intro x;rfl
    | cons s p ih=>intro x;simp [actualRouteReads,ih]
  have hlen:=hlenAux p x
  have hT:=hPath.trans (hList _ hWeak)
  rw [hlen] at hT
  have h:=actualAdjointEntryChord (signedTransport U x p) (1:SU2) a b
  have he:|gaugeTransportEntry U x p a b-(if a=b then 1 else 0)|≤
      2*actualOldNativeRelativeChord432 (signedTransport U x p) 1:=by
    unfold gaugeTransportEntry
    rw [show (if a=b then (1:ℝ) else 0)=adjColor (1:SU2) a b from by
      have h1:=congrArg (fun M:XuGap.ActualU1AdjointAlgebraU01.Mat3=>(M a b).re) XuGap.ActualU1AdjointAlgebraU01.adjoint_one
      by_cases h:a=b <;> simpa [XuGap.ActualU1AdjointAlgebraU01.adMatrix,Matrix.one_apply,h] using h1.symm]
    simpa [XuGap.ActualU1AdjointAlgebraU01.adMatrix,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,actualOldNativeRelativeChord432] using h
  exact he.trans ((mul_le_mul_of_nonneg_left hT (show (0:ℝ)≤2 by norm_num)).trans_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePathAdjointSingleHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativePathWeakAdjoint432
