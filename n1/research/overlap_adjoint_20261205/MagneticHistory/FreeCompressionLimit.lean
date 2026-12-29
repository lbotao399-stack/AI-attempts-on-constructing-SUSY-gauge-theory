import MovingInverse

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
## Eliminate the moving occupied domains before taking limits
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

abbrev BlockSpace (m n : ℕ) := FullIndex m ⊕ FullIndex n

def Rectangular.band (c : Rectangular m n D) : Matrix (BlockSpace m n) (BlockSpace m n) ℂ :=
  Matrix.fromBlocks c.P 0 0 (1-c.H)

def Rectangular.columns (c : Rectangular m n D) (G : SlotMatrix m) :=
  Matrix.fromCols (c.col G) (c.AG*(1-c.H))

def splitAt (Y : Matrix (BlockSpace m n) D ℂ) : SplitRows m n D :=
  ⟨Y.toRows₁,Y.toRows₂⟩

def Rectangular.rows (c : Rectangular m n D) (G : SlotMatrix m)
    (Y : Matrix (BlockSpace m n) D ℂ) :=
  splitAt (rangeInverse c.band (c.columns G) Y)

omit [Fintype D] [DecidableEq D] in
theorem Rectangular.idempotent (c : Rectangular m n D)
    (p : c.P*c.P = c.P) (h : c.H*c.H = c.H) (G : SlotMatrix m) :
    c.band*c.band = c.band ∧ c.columns G*c.band = c.columns G := by
  have e : (1-c.H)*(1-c.H) = 1-c.H := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h,sub_self,sub_zero]
  have b : c.col G * c.P = c.col G := by
    rw [col,Matrix.mul_assoc,Matrix.add_mul,p,
      XuGap.ActualMagneticGraphProjector.graphC_right _ _ p]
  simp only [band,columns,Matrix.fromBlocks_multiply,Matrix.fromCols_mul_fromBlocks,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,p,e,b,Matrix.mul_assoc c.AG,and_self]

theorem Rectangular.split (c : Rectangular m n D) (G : SlotMatrix m)
    (Y : Matrix (BlockSpace m n) D ℂ)
    (h : c.H*c.H = c.H) (p : c.band*Y = Y)
    (a : c.columns G*Y = 1) (b : Y*c.columns G = c.band) : Splits c G (splitAt Y) := by
  rw [←Matrix.fromRows_toRows Y] at p a b
  simp only [band,columns,Matrix.fromBlocks_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,Matrix.fromRows_mul_fromCols,Matrix.fromCols_mul_fromRows,
    Matrix.fromBlocks_inj] at p a b
  have e := (Matrix.fromRows_inj p).2
  rw [Matrix.mul_assoc c.AG,e] at a
  exact ⟨h,e,a,b.2.2.1,(Matrix.mul_assoc _ _ _).trans b.2.2.2⟩
end

/-!
## Only projection identities, continuity and the specified free inverse at the base
-/
section
variable {n : ℕ} [NeZero n]
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {m k : ℕ} [NeZero m] {D : Type*} [Fintype D] [DecidableEq D]
variable {U : ℝ → Config n} {B : LinkValues n}
variable {σ : HistoryScale} {d : PrimitiveStep m n} {p : FineRows m}

structure FreeCompression (d : PrimitiveStep m n) (D : Type*) [Fintype D] [DecidableEq D] where
  free : Rectangular m n D
  Y : Matrix (BlockSpace m n) D ℂ
  left : Y * free.columns 0 = free.band
  right : free.columns 0 * Y = 1
  particle : free.particle (splitAt Y) = d.block.first.Epᴴ
  hole : free.hole (splitAt Y) = d.block.first.Eh

structure Curved (z : FreeCompression d D) (c : ℝ → Rectangular m n D) : Prop where
  fine : Tendsto (fun t => (c t).P) (𝓝[≠] 0) (𝓝 z.free.P)
  coarse : Tendsto (fun t => (c t).H) (𝓝[≠] 0) (𝓝 z.free.H)
  AF : Tendsto (fun t => (c t).AF) (𝓝[≠] 0) (𝓝 z.free.AF)
  AG : Tendsto (fun t => (c t).AG) (𝓝[≠] 0) (𝓝 z.free.AG)
  proj : ∀ᶠ t in 𝓝[≠] 0,
    (c t).P * (c t).P = (c t).P ∧ (c t).H * (c t).H = (c t).H

variable {z : FreeCompression d D} {c : ℝ → Rectangular m n D}

theorem Curved.band (h : Curved z c) :
    Tendsto (fun t => (c t).band) (𝓝[≠] 0) (𝓝 z.free.band) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  cases i <;> cases j
  · exact slot_apply h.fine _ _
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  exact slot_apply (tendsto_const_nhds.sub h.coarse (a:=(1 : SlotMatrix n))) _ _

theorem Curved.columns (h : Curved z c) {G : ℝ → SlotMatrix m}
    (g : Tendsto G (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t => (c t).columns (G t)) (𝓝[≠] 0) (𝓝 (z.free.columns 0)) := by
  have a := matrix_limit h.AF (h.fine.add
    (((tendsto_const_nhds.sub h.fine (a:=(1 : SlotMatrix m))).mul g).mul h.fine))
  have b := matrix_limit h.AG (tendsto_const_nhds.sub h.coarse (a:=(1 : SlotMatrix n)))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  rintro (j|j)
  · exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a i) j
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp b i) j
end

/-!
## The free two-sided inverse supplies the actual end matrices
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

theorem Curved.ends (h : Curved z c) (g : Tendsto G (𝓝[≠] 0) (𝓝 0)) :
    let rows := fun t => (c t).rows (G t) z.Y
    (∀ᶠ t in 𝓝[≠] 0, Splits (c t) (G t) (rows t)) ∧
    Tendsto (fun t => (c t).particle (rows t)) (𝓝[≠] 0) (𝓝 d.block.first.Epᴴ) ∧
    Tendsto (fun t => (c t).hole (rows t)) (𝓝[≠] 0) (𝓝 d.block.first.Eh) := by
  have p := h.proj.mono fun t e => (c t).idempotent e.1 e.2 (G t)
  obtain ⟨v,w⟩ := range_inverse_limit h.band (h.columns g) z.left z.right p
  let rows := fun t => (c t).rows (G t) z.Y
  have x : Tendsto (fun t => (rows t).K) (𝓝[≠] 0) (𝓝 (splitAt z.Y).K) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp v (Sum.inl i)
  have y : Tendsto (fun t => (rows t).T) (𝓝[≠] 0) (𝓝 (splitAt z.Y).T) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp v (Sum.inr i)
  rw [←z.particle,←z.hole]
  refine ⟨?_,matrix_limit (matrix_limit y h.AF)
    (tendsto_const_nhds.sub h.fine),matrix_limit (matrix_limit (matrix_limit h.fine x) h.AG)
      h.coarse⟩
  filter_upwards [w,h.proj] with t a b
  exact (c t).split _ _ b.2 a.1 a.2.1 a.2.2
end

/-!
## The true incoming degree term without a hypothesis on either moving end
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

omit [NeZero n] in
theorem GraphPart.vanish {r : GraphPart m k} {g : Creation} (hr : fullRows r σ g)
    {V : ℝ → Config m} {A : LinkValues m} (v : LinkMotion V A) (hk : 0 < k) :
    Tendsto (fun t => r.value (V t)) (𝓝[≠] 0) (𝓝 0) := by
  have y : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 (0:ℂ)) :=
    Complex.ofReal_zero ▸ (Complex.continuous_ofReal.continuousWithinAt (x:=0))
  have b := (y.pow k).smul (GraphPart.limit hr v)
  rw [zero_pow hk.ne',zero_smul] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have p : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show t ≠ 0 from h)
  rw [smul_smul,←mul_pow,mul_inv_cancel₀ p,one_pow,one_smul]

def Rectangular.transferred (c : Rectangular m n D) (Y : Matrix (BlockSpace m n) D ℂ)
    (G : SlotMatrix m) :=
  c.graph (c.rows G Y)

theorem Curved.add_row (h : Curved z c) (g : Tendsto G (𝓝[≠] 0) (𝓝 0))
    {V : ℝ → Config m} {r : GraphPart m k} {f : Creation}
    (hr : fullRows r σ f) (v : LinkMotion V (applyLinks d.response B)) (hk : 0 < k) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k •
      ((c t).transferred z.Y (G t+r.value (V t)) - (c t).transferred z.Y (G t)))
      (𝓝[≠] 0) (𝓝 (d.inherited r B)) := by
  have a := g.add (GraphPart.vanish hr v hk)
  rw [add_zero] at a
  exact PrimitiveStep.inherit_limit hr v (h.ends g).1 (h.ends a).1
    (h.ends a).2.1 (h.ends g).2.2
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Rectangular.idempotent
#print axioms XuGap.MagneticGrid.Rectangular.split
#print axioms XuGap.MagneticGrid.Curved.band
#print axioms XuGap.MagneticGrid.Curved.columns
#print axioms XuGap.MagneticGrid.Curved.ends
#print axioms XuGap.MagneticGrid.GraphPart.vanish
#print axioms XuGap.MagneticGrid.Curved.add_row
