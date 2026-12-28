import LocalBounds.StartAction
import LocalBounds.SmoothSites

/-!
# Actual exterior motion from the two regularized sites

The data here are single-field paths, common-domain time smears,
the untested initial value and the untested single-field endpoints.
In particular no limit, integral bound, or tested derivative is an
independent input.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

variable {q : Charges g φ} {v : ℂ}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
variable {V τ : Type*} [AddCommGroup V] [Module ℂ V]
    {M : PointMultiplet q.physical V τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {L : Finset Chart} {p : Probe L} {E : EnergyPieces D H}
    {a b : SingleSeed D} {K : Momentum → ℝ → Z →ₗ[ℂ] Op H}
    {X Y : ℝ → Op H} {x y : ℕ → ℝ → physicalSite q p.spinor p.w}

/-- Uniform separated time families and equality of the individual smears. -/
def Compose.timeSites {z : Z} {w : Momentum} (E : EnergyPieces D H)
    (v : ℂ) (x y : ℕ → ℝ → physicalSite q z w) : Prop :=
  ∃ (n : ℕ) (C : ℝ) (b : ContDiffBump (0:ℝ)) (S : Spread → SeparatedFields Bool E n C b)
    (c : Bool → ContDiffBump (0:ℝ)) (R : Spread → ℕ → SeparatedFields Bool E n C b),
    0 ≤ C ∧
    (∀ a j i, TimeAverageOf ((R a j).field i) ((S a).field i)
      (timeDilate (timeBump (c i)) (2^j))) ∧
    (∀ a : Spread, ∀ j,
      (firstSite v (x j (a.2.val/2)) a.1).act =
        ((S a).field false).smear (timeDilate (timeBump (c false)) (2^j))) ∧
    (∀ a : Spread, ∀ j,
      (secondSite v (y j (-(a.2.val/2))) a.1).act =
        ((S a).field true).smear (timeDilate (timeBump (c true)) (2^j)))

theorem Compose.physical_match (align : aligned s E)
    (hx : ∀ j, weakSite B v (x j)) (hy : ∀ j, weakSite B v (y j))
    (time : timeSites E v x y) (share : sharedAxes a b v x y)
    (he : e ∈ Ioc (0:ℝ) 1) (start : startWord v x y e =
      partialSum g he.1.le (rayWeights p.spinor) (K p.w e p.spinor) +
      dotted q he.1.le (dottedWeights p.spinor) (X e) +
      partialSum g he.1.le (rayWeights p.spinor) (Y e))
    (plus : limUnder atTop (fun j => cutAt s e (x j (1/2)).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) ((1/2:ℝ) • p.w))
    (minus : limUnder atTop (fun j => cutAt s e (y j (-(1/2))).a) =
      (blocks m.tr read).raw e (diag (odd M) p.spinor) (-((1/2:ℝ) • p.w)))
    (d : ℝ → CompactTransfer) (ρ : ℝ) :
    siteMatch B M (blocks m.tr read) (operatorOrbit m) (angularSource K)
      (radialSource s a b) p v e ρ
      (waveTerms q p.spinor d (limitSix (separatedSix v x y)) X Y e) (d e) := by
  classical
  obtain ⟨n,C,bump,S,c,R,hc,avg,left,right⟩ := time
  obtain ⟨A,_,h⟩ := c2_sites align S hc c R avg left right
  obtain ⟨cx,cy⟩ := c2_endpoints align S hc c R avg left right he
  have bounds := fun i r hr => h i r hr e he
  have cont := smooth_words he.1 hx hy
  let tests (j : ℕ) := Classical.choice (smooth_pair he.1.le (d e) (hx j) (hy j))
  let G j := physicalPair he.1 (d e) (tests j)
  let P := limitSix (separatedSix v x y)
  let A₀ := diag (odd M) p.spinor
  let cut := (blocks m.tr read).raw e A₀
  let hp := waveP g he.1.le (d e) p.spinor
  let hq := waveQ q he.1.le (d e) p.spinor
  let motion : MotionLimit (Ops D) B v hp hq (Displace.stop e) := {
    A := G
    U := hp (K p.w e p.spinor) + hq (X e) + hp (Y e)
    plus := offsetRead cut ((1/2:ℝ) • p.w) (d e)
    minus := offsetRead cut (-((1/2:ℝ) • p.w)) (d e)
    W := operatorTest m e (d e) (P.asig e⁻¹ e + P.siga e⁻¹ e)
    N := gradientLimit v x y e
    M t := P.m (Real.exp t) e
    unit := transfer_start he.1 (d e) cx cy
      (six_of_eight (fun i => (bounds i 1 le_rfl).1)) tests start
    right := endpoint_read he.1 (d e) (fun j => (x j (1/2)).a) A₀ _ cx plus
    left := endpoint_read he.1 (d e) (fun j => (y j (-(1/2))).a) A₀ _ cy minus
    far := far_read he (fun i r hr => (bounds i r hr).1) (d e) tests
    gradient := by
      have eq : (fun j => (G j).N) = gradientWord v x y e :=
        funext fun j => funext (physical_gradient he.1 (d e) j (tests j))
      rw [eq]
      exact gradientRay bounds cont
    exactPart := by
      have eq : (fun j => (G j).M) = fun j t => (separatedSix v x y j).m (Real.exp t) e :=
        funext fun j => funext (physical_middle he.1 (d e) j (tests j))
      rw [eq]
      exact middleRay bounds cont }
  simp only [waveTerms,dif_pos he.1]
  refine ⟨motion,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · intro j t
    obtain ⟨xx,_,vx,_⟩ := share j (halfDistance t)
    obtain ⟨_,yy,_,vy⟩ := share j (-halfDistance t)
    refine ⟨xx,yy,vx,vy,?_⟩
    exact dif_pos he.1
  · exact tested_partial g he.1 p.spinor (d e) _

#print axioms XuGap.Compose.physical_match
end XuGap
