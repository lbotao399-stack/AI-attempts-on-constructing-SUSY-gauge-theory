import LinkDifferential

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
## All non-diagonal transport entries before passing to the leading limit
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem AtUnit.transport (h : AtUnit g X) (i j : Fin 3) :
    Tendsto (fun t => adMatrix (g t) i j) (𝓝[≠] 0) (𝓝 ((1:Matrix (Fin 3) (Fin 3) ℂ) i j)) := by
  let f := fun A : Mat2 =>
    Complex.ofReal ((-(1/2:ℝ)) * (Matrix.trace (colorBasis i * A * colorBasis j * star A)).re)
  have w : Continuous (fun A : Mat2 => colorBasis i * A * colorBasis j * star A) :=
    ((continuous_const.mul continuous_id').mul continuous_const).mul continuous_star
  have z : Continuous (fun A : Mat2 =>
      (-(1/2:ℝ)) * (Matrix.trace (colorBasis i * A * colorBasis j * star A)).re) :=
    continuous_const.mul (Complex.continuous_re.comp w.matrix_trace)
  have p : Continuous f := Complex.continuous_ofReal.comp z
  rw [←adjoint_one]
  have u : Tendsto (fun t => fundamental (g t)) (𝓝[≠] 0) (𝓝 (fundamental 1)) := by
    rw [←h.start]
    exact h.gradient.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (p.tendsto _).comp u

def ColorEntry.periodic (A : Config n) (c : ColorEntry n) :=
  adMatrix (periodicPath A c.p c.x) c.i c.j

theorem periodic_product (A : Config n) (l : List (ColorEntry n)) :
    ‖(l.map (ColorEntry.periodic A)).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons e l h =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (entry_unit _ _ _)

theorem LinkMotion.products (h : LinkMotion U B) (l : List (ColorEntry n)) :
    Tendsto (fun t => (l.map (ColorEntry.periodic (U t))).prod)
      (𝓝[≠] 0) (𝓝 ((l.map (fun z => (1:Matrix (Fin 3) (Fin 3) ℂ) z.i z.j)).prod)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons e l a =>
    obtain ⟨X,q,_⟩ := h.path e.x e.p
    exact (q.transport e.i e.j).mul a
end

/-!
## Divide a degree-k row by the k-th power of the curve parameter
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

def OrderedRow.value (r : OrderedRow n k) (A : Config n) :=
  r.coeff * (r.transport.map (ColorEntry.periodic A)).prod *
    ∏ i, (r.mark i).periodic A

theorem OrderedRow.scale (r : OrderedRow n k) (A : Config n) (t : ℝ) :
    (t:ℂ)⁻¹^k * r.value A =
      r.coeff * (r.transport.map (ColorEntry.periodic A)).prod *
      ∏ i, ((t:ℂ)⁻¹ * (r.mark i).periodic A) := by
  rw [value,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem OrderedRow.limit (r : OrderedRow n k) (h : LinkMotion U B) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k * r.value (U t)) (𝓝[≠] 0) (𝓝 (r.lead B)) := by
  simp only [scale]
  exact (tendsto_const_nhds.mul (h.products r.transport)).mul
    (tendsto_finset_prod _ fun i _ => h.loop (r.mark i))

theorem OrderedRow.bound (r : OrderedRow n k) (i v : FullIndex n)
    (ha : 0 ≤ a) (t : ℝ) {C : ℝ} (A : Config n)
    (e : ∀ p : LoopSlot n, ‖(t:ℂ)⁻¹ * p.periodic A‖ ≤ C) :
    ‖(t:ℂ)⁻¹^k * r.value A‖ ≤ r.size a i v * C^k := by
  rw [scale,norm_mul,norm_mul,norm_prod]
  refine _root_.mul_le_mul ?_ ?_ (by positivity) (r.nonneg _ _ _)
  · exact (mul_le_of_le_one_right (norm_nonneg _) (periodic_product _ _)).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
        (by simp) (Real.one_le_exp (by positivity))))
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => e _)).trans_eq (by simp)
end

/-!
## Extract the true leading Taylor coefficient from the countable periodic row
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

def periodicGraph (T : FullIndex n → FullIndex n → Λ → OrderedRow n k) (A : Config n) :
    Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i v => ∑' l, (T i v l).value A

theorem rowBudget.derivative (e : rowBudget T a M) (ha : 0 ≤ a) (h : LinkMotion U B)
    (i v : FullIndex n) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k * periodicGraph T (U t) i v)
      (𝓝[≠] 0) (𝓝 (XuGap.MagneticGrid.leading T B i v)) := by
  obtain ⟨C,_,g⟩ := h.bound
  have w : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ l, ‖(t:ℂ)⁻¹^k * (T i v l).value (U t)‖ ≤
      (T i v l).size a i v * C^k :=
    g.mono fun t b l => (T i v l).bound i v ha t _ b
  have s := tendsto_tsum_of_dominated_convergence ((e.1 i v).mul_right (C^k))
    (fun l => (T i v l).limit h) w
  simpa only [tsum_mul_left] using s

theorem rowBudget.converges (e : rowBudget T a M) (ha : 0 ≤ a) (A : Config n)
    (i v : FullIndex n) : Summable (fun l => (T i v l).value A) := by
  apply Summable.of_norm_bounded _ (e.1 i v)
  intro l
  have b (p : LoopSlot n) : ‖((1:ℝ):ℂ)⁻¹ * p.periodic A‖ ≤ (1:ℝ) := by
    cases p <;> simp only [LoopSlot.periodic,Complex.ofReal_one,inv_one,one_mul,
      Complex.norm_real,Real.norm_eq_abs] <;> exact lie_unit _ _
  simpa using (T i v l).bound i v ha 1 A b
end

/-!
## Both matrix equations as actual directional limits on the periodic coefficient chart
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem PrimaryHistory.actual_jets {σ : HistoryScale} {t : PrimaryHistory}
    (h : t.applies σ) (e : t.equations σ.L)
    (i : ℕ) (v : i < t.depth) {U : ℝ → Config (t.side (i+1))} {B : LinkValues (t.side (i+1))}
    (a : LinkMotion U B) (x y : FullIndex (t.side (i+1))) :
    let u := t.data i v
    let p := (t.build σ.L).atLevel i
    let q := (t.build σ.L).atLevel (i+1)
    Tendsto (fun s : ℝ => (s:ℂ)⁻¹ * periodicGraph q.first.terms (U s) x y)
      (𝓝[≠] 0) (𝓝 ((linkPolynomial u.block.linear.jets B + u.inherited p.first B) x y)) ∧
    Tendsto (fun s : ℝ => (s:ℂ)⁻¹^2 * periodicGraph q.second.terms (U s) x y)
      (𝓝[≠] 0) (𝓝 ((linkPolynomial (u.block.quadratic p.first q.first).jets B +
        u.inherited p.second B) x y)) := by
  have b := (t.build σ.L).valid (t.bound h) (i+1) v
  obtain ⟨r,w⟩ := t.both h e i v B
  dsimp only
  rw [←r,←w]
  constructor
  · simpa only [pow_one] using rowBudget.derivative b.1 (σ.g.pos σ.f).le a x y
  exact rowBudget.derivative b.2 (σ.h.pos σ.f).le a x y
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.AtUnit.transport
#print axioms XuGap.MagneticGrid.periodic_product
#print axioms XuGap.MagneticGrid.LinkMotion.products
#print axioms XuGap.MagneticGrid.OrderedRow.scale
#print axioms XuGap.MagneticGrid.OrderedRow.limit
#print axioms XuGap.MagneticGrid.OrderedRow.bound
#print axioms XuGap.MagneticGrid.rowBudget.derivative
#print axioms XuGap.MagneticGrid.rowBudget.converges
#print axioms XuGap.MagneticGrid.PrimaryHistory.actual_jets
