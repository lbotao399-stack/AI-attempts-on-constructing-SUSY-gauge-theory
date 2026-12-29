import ProjectedMatching

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op SU2 Mat2 advance fundamental colorBasis)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open scoped Matrix.L2OpNorm
open XuGap.ActualU1AdjointAlgebraU01 (fund_one adjoint_one adMatrix)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.NativePTransitions947 (diagonalU diagonalU_zero)
open XuGap.NativePSU2947 (diagonalU_SU)

/-!
## A derivative in the actual link chart and the coefficient of the lower graph
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def linkChart (A : Config n) : RealLinks n :=
  fun x i j => lieSlot (A ((neutralSite n).symm x,i)) j

theorem linkChart_rate (A : RealLinks n) :
    Tendsto (fun t : ℝ => t⁻¹ • linkChart (realMotion A t)) (𝓝[≠] 0) (𝓝 A) := by
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_
  obtain ⟨X,p,q⟩ := (real_motion A) ((neutralSite n).symm x) i
  have v := (Complex.continuous_re.tendsto _).comp (p.slope j)
  rw [q,Equiv.apply_symm_apply] at v
  simpa only [Function.comp_def,Complex.ofReal_re,←Complex.ofReal_inv,←Complex.ofReal_mul,linkChart,
    realLinks,Pi.smul_apply,smul_eq_mul] using v

omit [NeZero n] in
theorem second_implies_first {X : ℝ → SlotMatrix n} {Z : SlotMatrix n}
    (h : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^2 • X t) (𝓝[≠] 0) (𝓝 Z)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • X t) (𝓝[≠] 0) (𝓝 0) := by
  have y : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 (0:ℂ)) :=
    Complex.ofReal_zero ▸ (Complex.continuous_ofReal.continuousWithinAt (x:=0))
  have g := y.smul h
  rw [zero_smul] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with t e
  have p : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from e)
  rw [smul_smul,pow_two,←mul_assoc,mul_inv_cancel₀ p,one_mul]
end

/-!
## Eliminate the a priori linear coefficient of the second residual on all real links
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def quadraticResidual (R : Config n → SlotMatrix n)
    (H : FullIndex n → FullIndex n → Λ → LinkJet n 2) :=
  ∃ L : RealLinks n →L[ℝ] SlotMatrix n, ∀ U B, LinkMotion U B →
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^2 • (R (U t) - L (linkChart (U t))))
      (𝓝[≠] 0) (𝓝 (linkPolynomial H B))

theorem quadraticResidual.cancel {R : Config n → SlotMatrix n}
    {H : FullIndex n → FullIndex n → Λ → LinkJet n 2}
    (q : quadraticResidual R H) (h : ∀ A : RealLinks n,
      Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • R (realMotion A t)) (𝓝[≠] 0) (𝓝 0)) :
    leadingResidual R H := by
  obtain ⟨L,b⟩ := q
  have f (A : RealLinks n) : L A = 0 := by
    have v := second_implies_first (X:=fun t => R (realMotion A t) -
      L (linkChart (realMotion A t))) (b _ _ (real_motion A))
    have w := (L.continuous.tendsto _).comp (linkChart_rate A)
    have a := (h A).sub v
    rw [sub_zero] at a
    apply tendsto_nhds_unique _ a
    apply w.congr
    intro t
    rw [Function.comp_apply,map_smul,smul_sub,sub_sub_cancel,←Complex.ofReal_inv,
      Complex.coe_smul]
  intro U B v
  simpa only [f,sub_zero] using b _ _ v
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.linkChart_rate
#print axioms XuGap.MagneticGrid.second_implies_first
#print axioms XuGap.MagneticGrid.quadraticResidual.cancel
