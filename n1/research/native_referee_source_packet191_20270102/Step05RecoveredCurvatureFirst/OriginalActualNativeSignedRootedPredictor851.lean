import OriginalActualNativeAdditiveAxialCurl851

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
namespace XuGap.ActualNativeSignedRootedPredictor851
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {n : ℕ} [NeZero n]

/-- Native predecessor of the stored positive link. -/
def retreat (x : Site n) (mu : Fin 4) : Site n :=
  (if mu=0 then x.1-1 else x.1,
   if mu=1 then x.2.1-1 else x.2.1,
   if mu=2 then x.2.2.1-1 else x.2.2.1,
   if mu=3 then x.2.2.2-1 else x.2.2.2)

theorem advance_retreat (x : Site n) (mu : Fin 4) :
    advance (retreat x mu) mu=x := by
  fin_cases mu <;> simp [advance,retreat]

theorem retreat_advance (x : Site n) (mu : Fin 4) :
    retreat (advance x mu) mu=x := by
  fin_cases mu <;> simp [advance,retreat]

/-- actual ordered signed path step; reverse reads the preceding
stored positive link with minus sign, not minus the initial-cell link. -/
abbrev Step := Sum (Fin 4) (Fin 4)

def stepEnd (x : Site n) : Step → Site n
  | .inl j => advance x j
  | .inr j => retreat x j

def stepVal (a : Cochain n) (x : Site n) : Step → ℝ
  | .inl j => a (x,j)
  | .inr j => -a (retreat x j,j)

def endSigned (x : Site n) : List Step → Site n
  | [] => x
  | s::p => endSigned (stepEnd x s) p

def sumSigned (a : Cochain n) (x : Site n) : List Step → ℝ
  | [] => 0
  | s::p => stepVal a x s+sumSigned a (stepEnd x s) p

theorem step_gradient (u : Site n → ℝ) (x : Site n) (s : Step) :
    stepVal (gradient u) x s=u (stepEnd x s)-u x := by
  rcases s with j|j
  · rfl
  · simp only [stepVal,stepEnd,gradient,advance_retreat]
    ring

theorem signed_gradient (u : Site n → ℝ) (x : Site n) (p : List Step) :
    sumSigned (gradient u) x p=u (endSigned x p)-u x := by
  induction p generalizing x with
  | nil => simp [sumSigned,endSigned]
  | cons s p ih =>
    simp only [sumSigned,endSigned,step_gradient,ih]
    ring

theorem endSigned_append (x : Site n) (p q : List Step) :
    endSigned x (p++q)=endSigned (endSigned x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append,endSigned]
    exact ih (stepEnd x s)

theorem sumSigned_append (a : Cochain n) (x : Site n) (p q : List Step) :
    sumSigned a x (p++q)=sumSigned a x p+sumSigned a (endSigned x p) q := by
  induction p generalizing x with
  | nil => simp [sumSigned,endSigned]
  | cons s p ih =>
    simp only [List.cons_append,sumSigned,endSigned]
    rw [ih (stepEnd x s),add_assoc]

/-- Actual flat unrooted uniform mean-zero frame response (8.35).
The true finite ordered pair paths and order average are supplied. -/
noncomputable def frameResponse {S J : Type} [Fintype S] [Fintype J]
    (site : S → Site n) (path : S → S → J → List Step) (w : J→ℝ)
    (a : Cochain n) (x : S) : ℝ :=
  -(∑ y, ∑ o, w o*sumSigned a (site x) (path x y o))/(Fintype.card S:ℝ)

theorem frameGradient {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    (site : S → Site n) (path : S → S → J → List Step) (w : J→ℝ)
    (hw : ∑ o,w o=1)
    (he : ∀ x y o,endSigned (site x) (path x y o)=site y)
    (u : Site n → ℝ) (x : S) :
    frameResponse site path w (gradient u) x =
      u (site x)-(∑ y,u (site y))/(Fintype.card S:ℝ) := by
  have hp : ∀ y:S, (∑ o:J,w o*sumSigned (gradient u) (site x) (path x y o)) =
      u (site y)-u (site x) := by
    intro y
    simp_rw [signed_gradient,he]
    rw [← Finset.sum_mul,hw,one_mul]
  unfold frameResponse
  simp_rw [hp]
  rw [Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card]
  have hc : (Fintype.card S:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

/-- Root normalization cancels uniform or weighted recentering.
This is the actual physical rooted frame response on gradients. -/
theorem rootedFrameGradient {S J : Type} [Fintype S] [Nonempty S] [Fintype J]
    (site : S → Site n) (path : S → S → J → List Step) (w : J→ℝ)
    (hw : ∑ o,w o=1)
    (he : ∀ x y o,endSigned (site x) (path x y o)=site y)
    (u : Site n → ℝ) (x root : S) :
    frameResponse site path w (gradient u) x -
      frameResponse site path w (gradient u) root = u (site x)-u (site root) := by
  rw [frameGradient site path w hw he u x,frameGradient site path w hw he u root]
  ring

/-- Literal normalized bond mean from its actual rooted frame and
straight connecting signed paths, with actual sample weights. -/
noncomputable def rootedBond {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S → Site n) (site' : T → Site n)
    (path : S → S → J → List Step) (path' : T → T → K → List Step)
    (w : J→ℝ) (w' : K→ℝ)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (a : Cochain n) : ℝ :=
  ∑ i, weight i * (
     (frameResponse site path w a (left i)-frameResponse site path w a root)
      + sumSigned a (site (left i)) (conn i)
      -(frameResponse site' path' w' a (right i)-frameResponse site' path' w' a root'))

/-- Exact rooted predictor gradient response (8.35–37): every actual
connector derivative is the SAME root-to-root difference, so normalized
sample averaging preserves that difference. -/
theorem rootedBondGradient {S T J K I : Type}
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    [Fintype J] [Fintype K] [Fintype I]
    (site : S → Site n) (site' : T → Site n)
    (path : S → S → J → List Step) (path' : T → T → K → List Step)
    (w : J→ℝ) (w' : K→ℝ)
    (hw : ∑ o,w o=1) (hw' : ∑ o,w' o=1)
    (he : ∀ x y o,endSigned (site x) (path x y o)=site y)
    (he' : ∀ x y o,endSigned (site' x) (path' x y o)=site' y)
    (root : S) (root' : T) (left : I→S) (right : I→T)
    (conn : I→List Step) (weight : I→ℝ) (hweight : ∑ i,weight i=1)
    (hc : ∀ i,endSigned (site (left i)) (conn i)=site' (right i))
    (u : Site n → ℝ) :
    rootedBond site site' path path' w w' root root' left right conn weight (gradient u)
      =u (site' root')-u (site root) := by
  unfold rootedBond
  have hterm (i : I) :
      (frameResponse site path w (gradient u) (left i)-frameResponse site path w (gradient u) root)
      +sumSigned (gradient u) (site (left i)) (conn i)
      -(frameResponse site' path' w' (gradient u) (right i)-frameResponse site' path' w' (gradient u) root')
      =u (site' root')-u (site root) := by
    rw [rootedFrameGradient site path w hw he,rootedFrameGradient site' path' w' hw' he',
      signed_gradient,hc]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul,hweight,one_mul]

end XuGap.ActualNativeSignedRootedPredictor851
#print axioms XuGap.ActualNativeSignedRootedPredictor851.advance_retreat
#print axioms XuGap.ActualNativeSignedRootedPredictor851.retreat_advance
#print axioms XuGap.ActualNativeSignedRootedPredictor851.step_gradient
#print axioms XuGap.ActualNativeSignedRootedPredictor851.signed_gradient
#print axioms XuGap.ActualNativeSignedRootedPredictor851.endSigned_append
#print axioms XuGap.ActualNativeSignedRootedPredictor851.sumSigned_append
#print axioms XuGap.ActualNativeSignedRootedPredictor851.frameGradient
#print axioms XuGap.ActualNativeSignedRootedPredictor851.rootedFrameGradient
#print axioms XuGap.ActualNativeSignedRootedPredictor851.rootedBondGradient
