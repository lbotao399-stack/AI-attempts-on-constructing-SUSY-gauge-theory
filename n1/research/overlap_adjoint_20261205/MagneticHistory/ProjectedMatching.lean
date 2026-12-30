import FreeCompressionLimit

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

/-!
## Convergence of the actual projected remainder with the lower graph retained
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {z : FreeCompression d D} {c : ℝ → Rectangular m n D}
variable {G : ℝ → SlotMatrix m}

theorem Curved.project (h : Curved z c) (g : Tendsto G (𝓝[≠] 0) (𝓝 0))
    (L : ℝ → SlotMatrix n) :
    ∀ᶠ t in 𝓝[≠] 0, graphC (c t).H
      ((c t).transferred z.Y (G t) - graphC (c t).H (L t)) =
        (c t).transferred z.Y (G t) - graphC (c t).H (L t) := by
  filter_upwards [(h.ends g).1] with t a
  have e : (1-(c t).H)*(1-(c t).H) = 1-(c t).H := by
    rw [sub_mul,one_mul,mul_sub,mul_one,a.Hsq,sub_self,sub_zero]
  rw [graph_minus,Rectangular.transferred,a.range]
  congr 1
  simp only [graphC,←Matrix.mul_assoc,e]
  rw [Matrix.mul_assoc _ (c t).H (c t).H,a.Hsq]

omit [NeZero m] in
theorem fit_leading {P Y L Z : ℝ → SlotMatrix n} {W P₀ : SlotMatrix n}
    (p : Tendsto P (𝓝[≠] 0) (𝓝 P₀))
    (v : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • (Y t - graphC (P t) (L t)))
      (𝓝[≠] 0) (𝓝 W))
    (h : ∀ᶠ t in 𝓝[≠] 0, graphC (P t) (Y t - graphC (P t) (L t)) =
      Y t - graphC (P t) (L t))
    (b : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • Z t) (𝓝[≠] 0) (𝓝 W)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • (Y t - graphC (P t) (L t+Z t)))
      (𝓝[≠] 0) (𝓝 0) := by
  have a := v.sub (graph_dynamic p b)
  rw [graph_closed p v h,sub_self] at a
  exact a.congr fun t => by rw [graph_additive,←smul_sub,sub_sub]
end

/-!
## The homogeneous matching rule for either degree with its exact projections
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {z : FreeCompression d D} {c : ℝ → Rectangular m n D}
variable {G : ℝ → SlotMatrix m}

theorem Curved.fit (h : Curved z c)
    {q : GraphPart n k} {V : ℝ → Config m} {r : GraphPart m k} {f : Creation}
    {L : ℝ → SlotMatrix n} {W : SlotMatrix n}
    (hk : 0 < k) (hr : fullRows r σ f) (hq : fullRows q σ f)
    (u : LinkMotion U B) (v : LinkMotion V (applyLinks d.response B))
    (g : Tendsto G (𝓝[≠] 0) (𝓝 0))
    (e : leading q.terms B = W + d.inherited r B)
    (b : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k •
      ((c t).transferred z.Y (G t) - graphC (c t).H (L t))) (𝓝[≠] 0) (𝓝 W)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k •
      ((c t).transferred z.Y (G t+r.value (V t)) - graphC (c t).H (L t+q.value (U t))))
      (𝓝[≠] 0) (𝓝 0) := by
  have p := b.add (h.add_row g hr v hk)
  rw [←e] at p
  have a := g.add (GraphPart.vanish hr v hk)
  rw [add_zero] at a
  refine fit_leading h.coarse ?_ (h.project a L) (GraphPart.limit hq u)
  exact p.congr fun t => by rw [←smul_add]; congr 1; abel
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Curved.project
#print axioms XuGap.MagneticGrid.fit_leading
#print axioms XuGap.MagneticGrid.Curved.fit
