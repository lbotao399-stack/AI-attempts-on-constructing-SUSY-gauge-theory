import OriginalActualNativeCurvatureChord851
import OriginalActualSixPhysicalRows851
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Literal physical native row evaluator of the original (10.7),
(10.9), on actual U01 compact group fields. The existing native U01
group plaquette is used directly, not an artificial real curvature.
True selected ell,M,N numerical kernels are supplied on their exact
physical indices; their analytic construction is a separate source. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
namespace XuGap.ActualPhysicalRowsBuild851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
variable {n m:ℕ} [NeZero n] [NeZero m]
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]

def faceK {k:ℕ} [NeZero k] (U:Config k) (x:Site k) (μ ν:Fin 4):Fin 3→ℝ :=
  curvature (plaquetteGroup U x μ ν)

/-- The physical original relaxed retained test, independent of the
numeric nonzero coefficients of the transported ell row. -/
def retained {I:Type} [Fintype I] (t rsel:ℝ)
    (d:I→I→ℝ) (r:I→ℝ) (p:I):Bool := by
  classical
  exact decide (∀ q:I,r q≤t * Real.exp (d p q/rsel))

omit [NeZero n] [NeZero m] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] in
theorem retained_iff {I:Type} [Fintype I] (t rsel:ℝ) (d:I→I→ℝ) (r:I→ℝ) (p:I):
    retained t rsel d r p=true ↔ ∀ q:I,r q≤t*Real.exp (d p q/rsel):=by
  classical
  simp [retained]

/-- Exactly native group direct and noise curvature coordinates,
true doubled transported components and actual clipped-row selectors.
The noise is the same physical V Q⁻¹ comparison. -/
def physicalRows
    (U:Config n) (V:Config m)
    (fx:F→Site n) (fμ fν:F→Fin 4)
    (cx:C→Site m) (cμ cν:C→Fin 4)
    (bond:B→Link m) (Q:B→SU2)
    (cd bf t κ cdc bc tc rsel:ℝ)
    (df:F→F→ℝ) (dc:C→C→ℝ)
    (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)
    (ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ)
    (M:Matrix (InputRow F B) (CC C) ℝ)
    (N:Matrix K (CC C) ℝ) : Rows F B C K where
  cd:=cd
  bf:=bf
  t:=t
  κ:=κ
  cdc:=cdc
  bc:=bc
  tc:=tc
  r:=fun p=>chord (plaquetteGroup U (fx p) (fμ p) (fν p))
  n:=fun b=>chord (V (bond b)*(Q b)⁻¹)
  rc:=fun q=>chord (plaquetteGroup V (cx q) (cμ q) (cν q))
  mask:=retained t rsel df (fun p=>chord (plaquetteGroup U (fx p) (fμ p) (fν p)))
  maskc:=retained tc rsel dc (fun q=>chord (plaquetteGroup V (cx q) (cμ q) (cν q)))
  fine:=fun p=>if p.2.1=0 then Real.sqrt cd * faceK U (fx p.1) (fμ p.1) (fν p.1) p.2.2
    else (ell*ᵥ (fun q=>faceK U (fx q.1) (fμ q.1) (fν q.1) q.2)) (p.1,p.2.2)
  noise:=fun b=>Real.sqrt κ * curvature (V (bond b.1)*(Q b.1)⁻¹) b.2
  coarse:=fun q=>if q.2.1=0 then Real.sqrt cdc * faceK V (cx q.1) (cμ q.1) (cν q.1) q.2.2
    else (ellc*ᵥ (fun p=>faceK V (cx p.1) (cμ p.1) (cν p.1) p.2)) (q.1,q.2.2)
  M:=M
  N:=N

omit [NeZero n] [NeZero m] [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] in
/-- Each true physical compact curvature coordinate is bounded by the
same whole compact chord; no extra real row inequality postulated. -/
theorem curvatureAbs (U:SU2)(a:Fin 3):|curvature U a|≤chord U:=by
  have ha:(curvature U a)^2≤∑ c:Fin 3,(curvature U c)^2:=
    Finset.single_le_sum (fun c _=>sq_nonneg (curvature U c)) (Finset.mem_univ a)
  have h: (curvature U a)^2≤chord U^2:=ha.trans (curvature_chord_le U)
  exact (abs_le_of_sq_le_sq h (Real.sqrt_nonneg _))

omit [DecidableEq F] in
/-- Actual retained secondary physical row bound from its LITERAL
transported path coefficient absolute row sum and actual relaxed test.
The row price is not the absolute of a signed numerical sum. -/
theorem retainedCurvatureRow (t rsel Lcap:ℝ)(ht:0≤t)
    (U:F→SU2)(d:F→F→ℝ)(ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)
    (p:F)(c:Fin 3)
    (hm:retained t rsel d (fun q=>chord (U q)) p=true)
    (hrow:∑ q:F×Fin 3,|ell (p,c) q| *Real.exp (d p q.1/rsel)≤Lcap):
    |(ell*ᵥ(fun q:F×Fin 3=>curvature (U q.1) q.2)) (p,c)|≤t*Lcap:=by
  have hr:∀ q:F,chord (U q)≤t*Real.exp (d p q/rsel):=(retained_iff _ _ _ _ _).mp hm
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ q:F×Fin 3,|ell (p,c) q*curvature (U q.1) q.2|:=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q:F×Fin 3,|ell (p,c) q| * |curvature (U q.1) q.2|:=by simp only [abs_mul]
    _ ≤ ∑ q:F×Fin 3,|ell (p,c) q| *(t*Real.exp (d p q.1/rsel)):=by
      apply Finset.sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left ((curvatureAbs _ _).trans (hr q.1)) (abs_nonneg _)
    _ = t*(∑ q:F×Fin 3,|ell (p,c) q| *Real.exp (d p q.1/rsel)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    _ ≤ _ :=mul_le_mul_of_nonneg_left hrow ht

end
end XuGap.ActualPhysicalRowsBuild851
#print axioms XuGap.ActualPhysicalRowsBuild851.retained_iff
#print axioms XuGap.ActualPhysicalRowsBuild851.physicalRows
#print axioms XuGap.ActualPhysicalRowsBuild851.curvatureAbs
#print axioms XuGap.ActualPhysicalRowsBuild851.retainedCurvatureRow
