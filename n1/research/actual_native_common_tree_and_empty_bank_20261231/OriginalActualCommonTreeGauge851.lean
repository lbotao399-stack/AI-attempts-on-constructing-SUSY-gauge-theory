import OriginalActualRepairCompatiblePair851

noncomputable section
namespace XuGap.ActualCommonTreeGauge851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairedGaugeFrame851 ActualRepairCompatiblePair851
 ActualRepairClippedField851 ActualRepairPathCompatibility851
 ActualReplicaPlaquette851 ActualNativeQuaternionChord851
variable {n m:ℕ}[NeZero n][NeZero m]

/-- The actual SAME fixed internal-tree routes, used with raw and
repaired fine arguments, each has its literal endpoint. -/
structure CommonForest (n:ℕ)[NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath : ∀ x, root x = x → route x = []

def undoTree (U:Config n)(F:CommonForest n)(x:Site n):SU2:=
  (signedTransport U (F.root x) (F.route x))⁻¹

def relTree (U V:Config n)(F:CommonForest n)(x:Site n):SU2:=
  undoTree U F x * (undoTree V F x)⁻¹

theorem relTree_root (U V:Config n)(F:CommonForest n)(x:Site n)
    (hx:F.root x=x):relTree U V F x=1:=by
  simp [relTree,undoTree,F.rootPath x hx,signedTransport]

theorem gaugeFrame_comp (g h:Site n→SU2)(U:Config n):
    gaugeFrame g (gaugeFrame h U)=gaugeFrame (fun x=>g x*h x) U:=by
  funext e
  unfold gaugeFrame
  group

def commonFine (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (relTree U V F) (repairedFine L W V (undoTree V F) d0 χ)

def rawColumn (L:ℕ)(W:Config m)(U:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  repairedFine L W U (undoTree U F) d0 χ

theorem commonFine_exact (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):
    commonFine L W U V F d0 χ=
      gaugeFrame (undoTree U F)
        (clippedField (gaugeFrame (fun x=>(undoTree V F x)⁻¹) V)
          (centeredReplica L W) d0 χ):=by
  unfold commonFine repairedFine
  rw [gaugeFrame_comp]
  have h:(fun x=>relTree U V F x*undoTree V F x)=undoTree U F:=by
    funext x
    simp [relTree,mul_assoc]
  rw [h]

theorem commonRelative (g:Site n→SU2)(A B:Config n)(l:Link n):
    chord (gaugeFrame g A l*(gaugeFrame g B l)⁻¹)=chord (A l*(B l)⁻¹):=by
  have h:gaugeFrame g A l*(gaugeFrame g B l)⁻¹=
        g l.1*(A l*(B l)⁻¹)*(g l.1)⁻¹:=by unfold gaugeFrame; group
  rw [h,chordConj]

theorem clippedRelative (A B R:Config n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (clippedField A R d0 χ l*(clippedField B R d0 χ l)⁻¹)≤4*d0:=by
  let a:=clippedField A R d0 χ l
  let b:=clippedField B R d0 χ l
  have ha:chord (a*(R l)⁻¹)≤2*d0:=clippedFieldRelative A R d0 hd χ hχ l
  have hb:chord (b*(R l)⁻¹)≤2*d0:=clippedFieldRelative B R d0 hd χ hχ l
  have h:=nativeChordMul (a*(R l)⁻¹) (R l*b⁻¹)
  have he:(a*(R l)⁻¹)*(R l*b⁻¹)=a*b⁻¹:=by group
  have hf:R l*b⁻¹=(b*(R l)⁻¹)⁻¹:=by group
  rw [he,hf,chordInv] at h
  change chord (a*b⁻¹)≤4*d0
  linarith

theorem actualCommonTreeLinkCap (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (commonFine L W U V F d0 χ l*(rawColumn L W U F d0 χ l)⁻¹)≤4*d0:=by
  rw [commonFine_exact]
  unfold rawColumn repairedFine
  rw [commonRelative]
  exact clippedRelative _ _ _ d0 hd χ hχ l

theorem actualCommonTreePathCap (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(x:Site n)(p:List Step):
    chord (signedTransport (commonFine L W U V F d0 χ) x p*
      (signedTransport (rawColumn L W U F d0 χ) x p)⁻¹)≤(p.length:ℝ)*(4*d0):=
  actualRouteRelativeChord _ _ _ _ _ (actualCommonTreeLinkCap L W U V F d0 hd χ hχ)

#print axioms relTree_root
#print axioms gaugeFrame_comp
#print axioms commonFine_exact
#print axioms actualCommonTreeLinkCap
#print axioms actualCommonTreePathCap
end XuGap.ActualCommonTreeGauge851
end
