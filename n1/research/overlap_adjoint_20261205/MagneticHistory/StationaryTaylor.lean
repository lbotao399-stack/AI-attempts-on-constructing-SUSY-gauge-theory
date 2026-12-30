import QuadraticCancellation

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
## Three evaluations of one compression and the two Taylor residuals
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

structure StationaryTransfer (d : PrimitiveStep m n) (D : Type*) [Fintype D] [DecidableEq D] where
  z : FreeCompression d D
  V : Config n → Config m
  c : Config n → Rectangular m n D
  tree : ∀ U B, LinkMotion U B → LinkMotion (V ∘ U) (applyLinks d.response B)
  path : ∀ U B, LinkMotion U B → Curved z (c ∘ U)

variable {L : ℕ} (s : StationaryTransfer d D)

def StationaryTransfer.first (A : Config n) :=
  (s.c A).transferred s.z.Y 0

def StationaryTransfer.second (L : ℕ) (p : FineRows m) (A : Config n) :=
  (s.c A).transferred s.z.Y (p.first.value (s.V A)) -
    graphC (s.c A).H (((d.run L).act p).first.value A)

def StationaryTransfer.remainder (L : ℕ) (p : FineRows m) (A : Config n) :=
  let q := (d.run L).act p
  (s.c A).transferred s.z.Y (p.first.value (s.V A)+p.second.value (s.V A)) -
    graphC (s.c A).H (q.first.value A+q.second.value A)

structure OriginalTaylor (s : StationaryTransfer d D) (L : ℕ) (p : FineRows m) : Prop where
  diagonal : endDiagonal d.block.first.Eh
  response : linkCovariant d.response
  ordinary : ∀ i z B, z.long = false →
    ∑ q, d.block.first.Ψ z q * (d.block.first.output i z q).principal B =
      z.principal (applyLinks d.response B)
  first : leadingResidual s.first d.block.linear.jets
  firstGauge : residualGauge s.first
  second : quadraticResidual (s.second L p)
    (d.block.quadratic p.first ((d.run L).coarse p.first)).jets
  secondGauge : residualGauge (s.second L p)

theorem OriginalTaylor.begin_step {s : StationaryTransfer d D} (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) : gaugeBlind d.block.linear.jets :=
  (h.first.real h.firstGauge).continueComplex a.one
    (mul_nonneg (by norm_num) σ.g.hc.le) (Or.inl rfl)
end

/-!
## First fit before using any quadratic gauge identity
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {s : StationaryTransfer d D}

theorem OriginalTaylor.linear (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) (v : p.valid σ) (B : LinkValues n) :
    leading ((d.run σ.L).act p).first.terms B =
      linkPolynomial d.block.linear.jets B + d.inherited p.first B := by
  have b : (d.finish σ.L).first.resolves d.response :=
    d.block.first.all_resolved h.response h.ordinary σ.L (fun _ _ _ _ _ _ => [])
  exact (d.finish σ.L).first.taylor h.diagonal b p.first d.block.linear
    (a.accepts.linear_step v) (σ.g.pos σ.f).le (h.begin_step a) B

theorem OriginalTaylor.first_fit (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) (v : p.valid σ) (u : LinkMotion U B) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • s.second σ.L p (U t)) (𝓝[≠] 0) (𝓝 0) := by
  have f := (s.path _ _ u).fit (G:=fun _ => 0) (L:=fun _ => 0)
    (by decide : 0 < 1) v.1 (a.estimate v).1.1 u (s.tree _ _ u) tendsto_const_nhds
    (h.linear a v B)
  simp only [pow_one,zero_add,show ∀ P : SlotMatrix n, graphC P 0 = 0 from
    fun P => by simp [graphC],sub_zero] at f
  exact f (by simpa only [pow_one] using h.first _ _ u)
end

/-!
## Projection of the full output with both fine input rows and both restored coarse rows
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {s : StationaryTransfer d D}

theorem OriginalTaylor.leading_second (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) (v : p.valid σ) :
    leadingResidual (s.second σ.L p)
      (d.block.quadratic p.first ((d.run σ.L).coarse p.first)).jets :=
  h.second.cancel fun A => h.first_fit a v (real_motion A)

theorem OriginalTaylor.equations (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) (v : p.valid σ) :
    InputEquations d σ.L p :=
  ⟨h.diagonal,h.response,h.ordinary,h.begin_step a,
   ((h.leading_second a v).real h.secondGauge).continueComplex
    (a.two v.1 (a.estimate v).1.1) (mul_nonneg (by norm_num) σ.h.hc.le) (Or.inr rfl)⟩

theorem OriginalTaylor.second_fit (h : OriginalTaylor s σ.L p)
    (a : InputEstimates d σ p) (v : p.valid σ) (u : LinkMotion U B) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^2 • s.remainder σ.L p (U t)) (𝓝[≠] 0) (𝓝 0) :=
  (s.path _ _ u).fit (G:=fun t => p.first.value (s.V (U t)))
    (L:=fun t => ((d.run σ.L).act p).first.value (U t)) (by decide : 0 < 2)
    v.2 (a.estimate v).1.2 u (s.tree _ _ u)
    (GraphPart.vanish v.1 (s.tree _ _ u) (by decide))
    ((h.equations a v).leading_two a v B) (h.leading_second a v _ _ u)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.OriginalTaylor.begin_step
#print axioms XuGap.MagneticGrid.OriginalTaylor.linear
#print axioms XuGap.MagneticGrid.OriginalTaylor.first_fit
#print axioms XuGap.MagneticGrid.OriginalTaylor.leading_second
#print axioms XuGap.MagneticGrid.OriginalTaylor.equations
#print axioms XuGap.MagneticGrid.OriginalTaylor.second_fit
