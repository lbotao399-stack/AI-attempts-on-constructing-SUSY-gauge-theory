import OriginalActualNativePathJetDerivative432
import OriginalActualNativeGroupedPathPrice851
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
/-! Physical left exponential curve and path jet price on ITS actual
read roster only. No maximum over unrelated raw links. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator
namespace XuGap.OriginalActualNativePathLocalSlope432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
 ActualNativeSignedPathStokes948 ActualNativeGroupedPathPrice851 ActualNativePathJetPrice851
 ActualNativeAdjointPathLipschitz851 OriginalActualNativePathJetDerivative432
variable {n:ℕ} [NeZero n]

theorem actual_left_exp_path_curve (U:ℝ→Config n) (X:Link n→Mat2)
    (hX:∀ l,star (X l)= -(X l))
    (h:∀ l,∀ᶠ t in 𝓝 (0:ℝ),
      fundamental (U t l)=NormedSpace.exp (t•X l)*fundamental (U 0 l))
    (x:Site n) (p:List Step):
    HasDerivAt (fun t=>fundamental (signedTransport (U t) x p))
      (pathJet (U 0) X x p 1) 0:=by
  apply actual_path_curve U X 0 hX
  intro l
  have h1:HasDerivAt (fun t:ℝ=>NormedSpace.exp (t•X l)) (X l) 0:=by
    simpa using hasDerivAt_exp_smul_const (X l) (0:ℝ)
  exact (h1.mul_const (fundamental (U 0 l))).congr_of_eventuallyEq (h l)

theorem actual_step_jet_on_read (U:Config n) (X:Link n→Mat2) (x:Site n)
    (s:Step) (k:ℕ) (B:ℝ) (_hB:0≤B) (h:‖X (stepStoredLink x s)‖≤B):
    ‖stepJet U X x s k‖≤B^k:=by
  cases s with
  | inl j=>
    unfold stepJet
    refine (norm_mul_le _ _).trans ?_
    rw [fund_norm_one,mul_one]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  | inr j=>
    unfold stepJet
    refine (norm_mul_le _ _).trans ?_
    rw [fund_norm_one,one_mul]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (by simpa [stepStoredLink] using h) _)

theorem actual_path_jet_on_reads (U:Config n) (X:Link n→Mat2) (x:Site n)
    (p:List Step) (k:ℕ) (B:ℝ) (hB:0≤B)
    (h:∀ l∈actualRouteReads x p,‖X l‖≤B):
    ‖pathJet U X x p k‖≤((p.length:ℝ)*B)^k:=by
  induction p generalizing x k with
  | nil=>
    by_cases hk:k=0
    · subst k; simp [pathJet]
    · simp [pathJet,hk,zero_pow hk]
  | cons s p ih=>
    have hs:=h (stepStoredLink x s) (by simp [actualRouteReads])
    have ht:∀ l∈actualRouteReads (stepEnd x s) p,‖X l‖≤B:=fun l hl=>h l (by simp [actualRouteReads,hl])
    simp only [pathJet,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _≤∑j∈Finset.range (k+1),‖(Nat.choose k j:ℂ) •
        (stepJet U X x s j*pathJet U X (stepEnd x s) p (k-j))‖:=norm_sum_le _ _
      _≤∑j∈Finset.range (k+1),(Nat.choose k j:ℝ)*(B^j*(((p.length:ℝ)*B)^(k-j))):=by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul
          (actual_step_jet_on_read U X x s j B hB hs)
          (ih (stepEnd x s) (k-j) ht) (norm_nonneg _) (by positivity))
      _=(B+(p.length:ℝ)*B)^k:=by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _=>by ring
      _=(((p.length:ℝ)+1)*B)^k:=by congr 1; ring

theorem actual_path_root_weighted_jet (U:Config n) (X:Link n→Mat2) (x:Site n)
    (p:List Step) (k P:ℕ) (t R:ℝ) (dist:Link n→ℝ)
    (ht:0≤t) (hR:0≤R)
    (hd:∀ l∈actualRouteReads x p,0≤dist l)
    (hreach:∀ l∈actualRouteReads x p,dist l≤R+p.length)
    (hX:∀ l∈actualRouteReads x p,‖X l‖≤t*(1+dist l)^P):
    ‖pathJet U X x p k‖≤((p.length:ℝ)*t*(1+R)^P*(1+p.length)^P)^k:=by
  let B:=t*(1+R)^P*(1+p.length)^P
  have hB:0≤B:=by dsimp [B]; positivity
  have hh:∀ l∈actualRouteReads x p,‖X l‖≤B:=by
    intro l hl
    apply (hX l hl).trans
    have hdist:1+dist l≤(1+R)*(1+(p.length:ℝ)):=by
      nlinarith [hreach l hl,mul_nonneg hR (show 0≤(p.length:ℝ) by positivity)]
    dsimp [B]
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hd l hl]) hdist P) ht
  have h:=actual_path_jet_on_reads U X x p k B hB hh
  simpa only [B,mul_assoc] using h

end XuGap.OriginalActualNativePathLocalSlope432
#print axioms XuGap.OriginalActualNativePathLocalSlope432.actual_left_exp_path_curve
#print axioms XuGap.OriginalActualNativePathLocalSlope432.actual_step_jet_on_read
#print axioms XuGap.OriginalActualNativePathLocalSlope432.actual_path_jet_on_reads
#print axioms XuGap.OriginalActualNativePathLocalSlope432.actual_path_root_weighted_jet
