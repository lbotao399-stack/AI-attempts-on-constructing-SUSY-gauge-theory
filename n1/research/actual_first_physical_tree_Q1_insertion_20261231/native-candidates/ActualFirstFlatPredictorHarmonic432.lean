import OriginalActualNativeCanonicalLiftPath851

/-! Exact harmonic constant response of the original compiled native
rootedBond, complementing its already compiled rootedBondGradient.
True full signed lift, not periodic endpoint reduction. For each
J-fold offset left/right lifts match and the straight connector
has lift L e_mu. This gives the actual flat predictor linear
harmonic law used for the full first stationary tree kernel. -/
noncomputable section
namespace XuGap.ActualNativeSignedRootedPredictor851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
open ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualHarmonicPair432 (c:Fin 4→ℝ)(d:LiftVector):ℝ:=
  ∑ μ,c μ*(d μ:ℝ)

theorem actualHarmonicPair_sub432 (c:Fin 4→ℝ)(x y:LiftVector):
    actualHarmonicPair432 c (fun μ=>x μ-y μ)=
      actualHarmonicPair432 c x-actualHarmonicPair432 c y:=by
  simp [actualHarmonicPair432,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

/-- Constant link cochain pairing with the literal full signed net. -/
theorem actualSumSignedHarmonic432 (c:Fin 4→ℝ)(x:Site n)(p:List Step):
    sumSigned (fun e=>c e.2) x p=actualHarmonicPair432 c (signedNet p):=by
  induction p generalizing x with
  | nil=>simp [sumSigned,actualHarmonicPair432,signedNet]
  | cons s p ih=>
    rw [sumSigned,ih]
    have h:∀ μ,signedNet (s::p) μ=signedNet [s] μ+signedNet p μ:=by
      intro μ
      exact signedNet_append [s] p μ
    simp only [actualHarmonicPair432,h,Int.cast_add,mul_add,Finset.sum_add_distrib]
    congr 1
    rcases s with j|j
    · have hs:([Sum.inl j]:List Step)=axisRoute j 1:=by simp [axisRoute]
      rw [hs]
      simp [stepVal,axisRoute_net,mul_ite,eq_comm]
    · have hs:([Sum.inr j]:List Step)=axisRoute j (-1):=by simp [axisRoute]
      rw [hs]
      simp [stepVal,axisRoute_net,mul_ite,eq_comm]

variable {S T J K P:Type}[Fintype S][Nonempty S][Fintype T][Nonempty T]
  [Fintype J][Fintype K][Fintype P]

/-- Actual ordered pair paths take the literal difference of lifted
patch sites, including any crossing of the physical period. -/
theorem actualFrameHarmonic432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(hw:∑o,w o=1)
    (lift:S→LiftVector)
    (hpath:∀ x y o μ,signedNet (path x y o) μ=lift y μ-lift x μ)
    (c:Fin 4→ℝ)(x:S):
    frameResponse site path w (fun e=>c e.2) x=
      actualHarmonicPair432 c (lift x)-
        (∑ y:S,actualHarmonicPair432 c (lift y))/(Fintype.card S:ℝ):=by
  have hp:∀y:S,(∑o:J,w o*sumSigned (fun e=>c e.2) (site x) (path x y o))=
      actualHarmonicPair432 c (lift y)-actualHarmonicPair432 c (lift x):=by
    intro y
    have hh:∀o:J,signedNet (path x y o)=(fun μ=>lift y μ-lift x μ):=by
      intro o;funext μ;exact hpath x y o μ
    simp_rw [actualSumSignedHarmonic432,hh,actualHarmonicPair_sub432]
    rw [←Finset.sum_mul,hw,one_mul]
  unfold frameResponse
  simp_rw [hp]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Fintype.card]
  have hc:(Fintype.card S:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

theorem actualRootedFrameHarmonic432
    (site:S→Site n)(path:S→S→J→List Step)(w:J→ℝ)(hw:∑o,w o=1)
    (lift:S→LiftVector)
    (hpath:∀ x y o μ,signedNet (path x y o) μ=lift y μ-lift x μ)
    (c:Fin 4→ℝ)(x root:S):
    frameResponse site path w (fun e=>c e.2) x-
      frameResponse site path w (fun e=>c e.2) root=
      actualHarmonicPair432 c (lift x)-actualHarmonicPair432 c (lift root):=by
  rw [actualFrameHarmonic432 site path w hw lift hpath,
    actualFrameHarmonic432 site path w hw lift hpath]
  ring

/-- The original actual rootedBond coefficient of a harmonic
constant, with exactly the true J-fold common lifted offsets, root
zero and normalized sample weights. The physical connector is an
ordered path of lift d (in actual source L times a signed axis). -/
theorem actualRootedBondHarmonic432
    (site:S→Site n)(site':T→Site n)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(hw:∑o,w o=1)(hw':∑o,w' o=1)
    (lift:S→LiftVector)(lift':T→LiftVector)
    (hpath:∀ x y o μ,signedNet (path x y o) μ=lift y μ-lift x μ)
    (hpath':∀ x y o μ,signedNet (path' x y o) μ=lift' y μ-lift' x μ)
    (root:S)(root':T)(left:P→S)(right:P→T)
    (conn:P→List Step)(weight:P→ℝ)(hweight:∑i,weight i=1)
    (d:LiftVector)(hroot:lift root=0)(hroot':lift' root'=0)
    (hcommon:∀i,lift (left i)=lift' (right i))
    (hconn:∀i,signedNet (conn i)=d)(c:Fin 4→ℝ):
    rootedBond site site' path path' w w' root root' left right conn weight (fun e=>c e.2)=
      actualHarmonicPair432 c d:=by
  unfold rootedBond
  have hterm (i:P):
      (frameResponse site path w (fun e=>c e.2) (left i)-
        frameResponse site path w (fun e=>c e.2) root)+
      sumSigned (fun e=>c e.2) (site (left i)) (conn i)-
      (frameResponse site' path' w' (fun e=>c e.2) (right i)-
        frameResponse site' path' w' (fun e=>c e.2) root')=actualHarmonicPair432 c d:=by
    rw [actualRootedFrameHarmonic432 site path w hw lift hpath,
      actualRootedFrameHarmonic432 site' path' w' hw' lift' hpath',
      actualSumSignedHarmonic432,hconn,hroot,hroot',hcommon]
    ring
  simp_rw [hterm]
  rw [←Finset.sum_mul,hweight,one_mul]

end XuGap.ActualNativeSignedRootedPredictor851
#print axioms XuGap.ActualNativeSignedRootedPredictor851.actualSumSignedHarmonic432
#print axioms XuGap.ActualNativeSignedRootedPredictor851.actualRootedBondHarmonic432
