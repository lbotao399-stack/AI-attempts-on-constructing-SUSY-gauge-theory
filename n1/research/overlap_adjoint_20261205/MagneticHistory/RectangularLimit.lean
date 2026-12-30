import GaugeContinuation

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
## Rectangular substitution in the occupied and complementary ranges
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

structure Rectangular (m n : ℕ) (D : Type*) where
  P : SlotMatrix m
  H : SlotMatrix n
  AF : Matrix D (FullIndex m) ℂ
  AG : Matrix D (FullIndex n) ℂ

structure SplitRows (m n : ℕ) (D : Type*) where
  K : Matrix (FullIndex m) D ℂ
  T : Matrix (FullIndex n) D ℂ

variable {c : Rectangular m n D} {r₀ r₁ : SplitRows m n D} {G : SlotMatrix m}

def Rectangular.col (c : Rectangular m n D) (G : SlotMatrix m) :=
  c.AF * (c.P + graphC c.P G)

structure Splits (c : Rectangular m n D) (G : SlotMatrix m)
    (r : SplitRows m n D) : Prop where
  Hsq : c.H * c.H = c.H
  ran : (1-c.H)*r.T = r.T
  inverse : c.col G*r.K + c.AG*r.T = 1
  left : r.T*c.col G = 0
  right : r.T*c.AG*(1-c.H) = 1-c.H

def Rectangular.graph (c : Rectangular m n D) (r : SplitRows m n D) :=
  -(r.T*c.AG*c.H)

def Rectangular.particle (c : Rectangular m n D) (r : SplitRows m n D) :=
  r.T*c.AF*(1-c.P)

def Rectangular.hole (c : Rectangular m n D) (r : SplitRows m n D) :=
  c.P*r.K*c.AG*c.H

theorem Splits.range (h : Splits c G r₀) :
    graphC c.H (c.graph r₀) = c.graph r₀ := by
  simp only [graphC,Rectangular.graph,Matrix.mul_neg,Matrix.neg_mul,←Matrix.mul_assoc,h.ran]
  rw [Matrix.mul_assoc _ c.H c.H,h.Hsq]
end

/-!
## An exact difference of the two rectangular graphs before passing to the Taylor limit
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

variable {c : Rectangular m n D} {r₀ r₁ : SplitRows m n D} {G F : SlotMatrix m}

theorem Splits.mixed (h : Splits c G r₀) (g : Splits c F r₁) :
    r₁.T * c.AG * r₀.T = r₀.T := by
  conv_lhs => rhs; rw [←h.ran]
  rw [←Matrix.mul_assoc,g.right,h.ran]

theorem Splits.difference (h : Splits c G r₀) (g : Splits c F r₁) :
    r₀.T - r₁.T = r₁.T * (c.col F - c.col G) * r₀.K := by
  have a := congrArg (fun W => r₁.T * W) h.inverse
  dsimp only at a
  rw [Matrix.mul_add,Matrix.mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc,h.mixed g] at a
  rw [Matrix.mul_sub,g.left,zero_sub,Matrix.neg_mul]
  conv_lhs => rhs; rw [←a]
  abel

theorem Splits.secant (h : Splits c G r₀) (g : Splits c F r₁) :
    c.graph r₁ - c.graph r₀ = c.particle r₁ * (F-G) * c.hole r₀ := by
  have e : c.col F - c.col G = c.AF*((1-c.P)*(F-G)*c.P) := by
    simp only [Rectangular.col,graphC,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add]
    abel
  rw [Rectangular.graph,Rectangular.graph,neg_sub_neg,←Matrix.sub_mul,←Matrix.sub_mul,
    h.difference g,e,Rectangular.particle,Rectangular.hole]
  simp only [Matrix.mul_assoc]
end

/-!
## Split rows and leading limits in the moving occupied space
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

omit [NeZero m] in
theorem graph_scale (P G : SlotMatrix n) (z : ℂ) :
    z • graphC P G = graphC P (z • G) := by
  simp only [graphC,Matrix.mul_smul,Matrix.smul_mul]

omit [NeZero m] in
theorem graph_additive (P G F : SlotMatrix n) :
    graphC P (G+F) = graphC P G + graphC P F := by
  simp only [graphC,Matrix.mul_add,Matrix.add_mul]

omit [NeZero m] in
theorem graph_minus (P G F : SlotMatrix n) :
    graphC P (G-F) = graphC P G - graphC P F := by
  simp only [graphC,Matrix.mul_sub,Matrix.sub_mul]

omit [NeZero m] in
theorem graph_dynamic {P V : ℝ → SlotMatrix n} {P₀ V₀ : SlotMatrix n}
    (p : Tendsto P (𝓝[≠] 0) (𝓝 P₀))
    (v : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • V t) (𝓝[≠] 0) (𝓝 V₀)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • graphC (P t) (V t)) (𝓝[≠] 0)
      (𝓝 (graphC P₀ V₀)) := by
  simp only [graph_scale]
  exact ((tendsto_const_nhds.sub p).mul v).mul p

omit [NeZero m] in
theorem graph_closed {P V : ℝ → SlotMatrix n} {P₀ V₀ : SlotMatrix n}
    (p : Tendsto P (𝓝[≠] 0) (𝓝 P₀))
    (v : Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • V t) (𝓝[≠] 0) (𝓝 V₀))
    (h : ∀ᶠ t in 𝓝[≠] 0, graphC (P t) (V t) = V t) : graphC P₀ V₀ = V₀ := by
  refine tendsto_nhds_unique ((graph_dynamic p v).congr' ?_) v
  exact h.mono fun t e => congrArg ((t:ℂ)⁻¹^k • ·) e
end

/-!
## The exact inherited coefficient along a true tree response
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

def GraphPart.value (p : GraphPart m k) : Config m → SlotMatrix m :=
  periodicGraph p.terms

omit [NeZero n] in
theorem GraphPart.limit {p : GraphPart m k} {V : ℝ → Config m} {A : LinkValues m}
    {g : Creation} (h : fullRows p σ g) (v : LinkMotion V A) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • p.value (V t)) (𝓝[≠] 0) (𝓝 (leading p.terms A)) :=
  slot_limit fun i j => rowBudget.derivative h (g.pos σ.f).le v i j

omit [NeZero n] [NeZero m] in
theorem matrix_limit {I J K : Type*} [Fintype J]
    {X : ℝ → Matrix I J ℂ} {Y : ℝ → Matrix J K ℂ}
    {Z : Matrix I J ℂ} {W : Matrix J K ℂ}
    (u : Tendsto X (𝓝[≠] 0) (𝓝 Z)) (v : Tendsto Y (𝓝[≠] 0) (𝓝 W)) :
    Tendsto (fun t => X t * Y t) (𝓝[≠] 0) (𝓝 (Z*W)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (Z,W)).comp (u.prodMk_nhds v)

theorem PrimitiveStep.inherit_limit {V : ℝ → Config m} {r : GraphPart m k}
    {c : ℝ → Rectangular m n D} {a b : ℝ → SplitRows m n D} {G : ℝ → SlotMatrix m}
    {g : Creation} (h : fullRows r σ g) (v : LinkMotion V (applyLinks d.response B))
    (base : ∀ᶠ t in 𝓝[≠] 0, Splits (c t) (G t) (a t))
    (next : ∀ᶠ t in 𝓝[≠] 0, Splits (c t) (G t+r.value (V t)) (b t))
    (ep : Tendsto (fun t => (c t).particle (b t)) (𝓝[≠] 0) (𝓝 d.block.first.Epᴴ))
    (eh : Tendsto (fun t => (c t).hole (a t)) (𝓝[≠] 0) (𝓝 d.block.first.Eh)) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • ((c t).graph (b t)-(c t).graph (a t)))
      (𝓝[≠] 0) (𝓝 (d.inherited r B)) := by
  apply (matrix_limit (matrix_limit ep (GraphPart.limit h v)) eh).congr'
  filter_upwards [base,next] with t x y
  rw [x.secant y,add_sub_cancel_left,Matrix.mul_smul,Matrix.smul_mul]
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Splits.range
#print axioms XuGap.MagneticGrid.Splits.mixed
#print axioms XuGap.MagneticGrid.Splits.difference
#print axioms XuGap.MagneticGrid.Splits.secant
#print axioms XuGap.MagneticGrid.graph_scale
#print axioms XuGap.MagneticGrid.graph_additive
#print axioms XuGap.MagneticGrid.graph_minus
#print axioms XuGap.MagneticGrid.graph_dynamic
#print axioms XuGap.MagneticGrid.graph_closed
#print axioms XuGap.MagneticGrid.GraphPart.limit
#print axioms XuGap.MagneticGrid.matrix_limit
#print axioms XuGap.MagneticGrid.PrimitiveStep.inherit_limit
