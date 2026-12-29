import SiteCovariance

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
## An exact three-point continuation of each ordered degree-one or degree-two jet
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def axisPart (s : ℝ) (z : ℂ) := z.re + s*z.im

def fieldLine (s : ℝ) (B : LinkValues n) : RealLinks n :=
  fun x i j => axisPart s (B x i j)

def angleLine (s : ℝ) (φ : Site n → Fin 3 → ℂ) : SiteAngles n :=
  fun x j => axisPart s (φ x j)

omit [NeZero n] in
theorem axis_add (s : ℝ) (x y z : ℂ) :
    axisPart s (x+y-z) = axisPart s x + axisPart s y - axisPart s z := by
  simp only [axisPart,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

omit [NeZero n] in
theorem gauge_line (s : ℝ) (B : LinkValues n) (φ : Site n → Fin 3 → ℂ) :
    realLinks (fieldLine s (linkGauge B φ)) =
      linkGauge (realLinks (fieldLine s B)) (realAngles (angleLine s φ)) := by
  funext x i j
  simp [realLinks,realAngles,fieldLine,angleLine,linkGauge,axis_add]

def interpolateI (a b c : ℂ) :=
  2*a + ((-1+Complex.I)/2)*b + ((-1-Complex.I)/2)*c

theorem polar_one (a z : ℂ) : a*z =
    interpolateI (a*axisPart 0 z) (a*axisPart 1 z) (a*axisPart (-1) z) := by
  apply Complex.ext <;> simp [interpolateI,axisPart] <;> ring

theorem polar_two (a z y : ℂ) : a*(z*y) =
    interpolateI (a*(axisPart 0 z:ℂ)*axisPart 0 y) (a*(axisPart 1 z:ℂ)*axisPart 1 y)
      (a*(axisPart (-1) z:ℂ)*axisPart (-1) y) := by
  apply Complex.ext <;> simp [interpolateI,axisPart] <;> ring
end

/-!
## Normal convergence on all complex link directions
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

theorem linkBound.evaluate {c : ℝ} (h : linkBound H c M) (hc : 0 ≤ c)
    (B : LinkValues n) (i v : FullIndex n) : Summable (fun l => (H i v l).eval B) := by
  obtain ⟨C,r⟩ := (Set.finite_range (fun z : historyLink n =>
    ‖B z.1 z.2.1 z.2.2‖)).bddAbove
  apply Summable.of_norm_bounded _ (((h.rows i).1 v).mul_right (C^k))
  intro l
  rw [LinkJet.eval,norm_mul,norm_prod]
  refine _root_.mul_le_mul ?_ ?_ (by positivity) (by unfold LinkJet.cost; positivity)
  · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (by unfold LinkJet.radius; positivity))
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ =>
    r ⟨(H i v l).mark j,rfl⟩)).trans_eq (by simp)

theorem interpolate_sum {f g h : Λ → ℂ}
    (u : Summable f) (v : Summable g) (w : Summable h) :
    (∑' l, interpolateI (f l) (g l) (h l)) =
      interpolateI (∑' l, f l) (∑' l, g l) (∑' l, h l) :=
  (((u.hasSum.mul_left 2).add (v.hasSum.mul_left ((-1+Complex.I)/2))).add
    (w.hasSum.mul_left ((-1-Complex.I)/2))).tsum_eq
end

/-!
## Holomorphic continuation of the leading gauge equation by the three real samples
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

omit [NeZero n] in
theorem LinkJet.interpolate (t : LinkJet n k) (hk : k = 1 ∨ k = 2) (B : LinkValues n) :
    t.eval B = interpolateI (t.eval (realLinks (fieldLine 0 B)))
      (t.eval (realLinks (fieldLine 1 B))) (t.eval (realLinks (fieldLine (-1) B))) := by
  rcases hk with rfl | rfl
  · simp only [eval,Fin.prod_univ_one,realLinks,fieldLine]
    exact polar_one _ _
  simp only [eval,Fin.prod_univ_two,realLinks,fieldLine]
  simpa only [mul_assoc] using polar_two t.coeff
    (B (t.mark 0).1 (t.mark 0).2.1 (t.mark 0).2.2)
    (B (t.mark 1).1 (t.mark 1).2.1 (t.mark 1).2.2)

theorem linkBound.interpolate {c : ℝ} (h : linkBound H c M) (hc : 0 ≤ c)
    (hk : k = 1 ∨ k = 2) (i v : FullIndex n) (B : LinkValues n) :
    linkPolynomial H B i v =
      interpolateI (linkPolynomial H (realLinks (fieldLine 0 B)) i v)
        (linkPolynomial H (realLinks (fieldLine 1 B)) i v)
        (linkPolynomial H (realLinks (fieldLine (-1) B)) i v) := by
  apply Eq.trans _ (interpolate_sum (h.evaluate hc _ i v) (h.evaluate hc _ i v)
    (h.evaluate hc _ i v))
  exact tsum_congr fun l => (H i v l).interpolate hk B

theorem realBlind.continueComplex {c : ℝ} (e : realBlind H)
    (h : linkBound H c M) (hc : 0 ≤ c) (hk : k = 1 ∨ k = 2) : gaugeBlind H := by
  intro i v B φ
  change linkPolynomial H (linkGauge B φ) i v = linkPolynomial H B i v
  rw [h.interpolate hc hk i v (linkGauge B φ),h.interpolate hc hk i v B]
  simp only [gauge_line,e _ _]
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.axis_add
#print axioms XuGap.MagneticGrid.gauge_line
#print axioms XuGap.MagneticGrid.polar_one
#print axioms XuGap.MagneticGrid.polar_two
#print axioms XuGap.MagneticGrid.linkBound.evaluate
#print axioms XuGap.MagneticGrid.interpolate_sum
#print axioms XuGap.MagneticGrid.LinkJet.interpolate
#print axioms XuGap.MagneticGrid.linkBound.interpolate
#print axioms XuGap.MagneticGrid.realBlind.continueComplex
