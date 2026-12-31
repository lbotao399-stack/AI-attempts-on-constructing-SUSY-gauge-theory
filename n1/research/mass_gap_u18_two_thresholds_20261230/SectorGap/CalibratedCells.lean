import ChargeCalibration.Growth
import SectorGap.ZeroBuffer

/-!
# Energy growth from a sequence of physical cell measurements

The exact input at one cell is the experiment and the actual stress
trace of ChargeCalibration. Its growth exponent may vary with the cell.
Only the product of the exponent plus one and the cell volume must be
arbitrarily small. There is no bound on the number of omitted levels.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.Calibrated
open ZeroGrid

variable {fam : CouplingFamily} {d : Drive fam} (L : Listing d)

/-- These are the only two positive limits that select the measurements. -/
structure Reads (i : ℕ) (x : ℝ) (c : ℕ → ℕ) (D r : ℝ) : Prop where
  ordinary : 0 < D
  ratio : 0 < r
  left : Tendsto (fun j => L.sizeA i (c j) x) atTop (𝓝 D)
  quotient : Tendsto (fun j => Listing.rawRatio fam i (c j) x) atTop (𝓝 r)

def CellAt (fam : CouplingFamily) (n₀ M : ℝ) (k : ℕ) (b : Cell)
    (i : ℕ) (D a m : ℝ) : Prop :=
  Nonempty (Experiment b (weight (deficit n₀ ((fam.tr fam.lo).side i) M D)
    M (ChargeCalibration.volume n₀ k)) a m)

def StressAt (fam : CouplingFamily) (x : ℝ) (i : ℕ) (c : ℕ → ℕ)
    (r a m : ℝ) : Prop :=
  ∃ (j : ℕ → ℕ) (Θ : Stress), StrictMono j ∧
    ContactLimit a m r ((fam.tr fam.lo).side i ^ 4) Θ ∧
    Nonempty (LatticeTrace fam x i (c ∘ j) Θ)

def AtLevel (n₀ M : ℝ) (k : ℕ) (b : Cell) : Prop :=
  ∀ i, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c : ℕ → ℕ, StrictMono c →
    ∀ D r, Reads L i x c D r →
      ∃ a m, CellAt fam n₀ M k b i D a m ∧ StressAt fam x i c r a m

def Thin (n₀ M : ℝ) : Prop :=
  ∀ ε > 0, ∃ k b, AtLevel L n₀ M k b ∧
    (b.k.ν + 1) * ChargeCalibration.volume n₀ k ≤ ε

theorem upper : Upper L.scalar.disk 0 := by
  intro i N x hx
  rw [zero_mul,Real.exp_zero,← EnergyGrid.a_eq L.scalar.disk hx]
  exact (Complex.re_le_norm _).trans
    (L.ordinary_bound i N _ (EnergyGrid.inside L.scalar.disk hx))

theorem vacuum (i : ℕ) {x : ℝ} (hx : x ∈ fam.I) (N : ℕ) :
    L.sizeA i N x = Real.exp (-L.scalar.disk.w x i N) * ZA fam x i N :=
  (L.ordinary_real hx i N).symm.trans (EnergyGrid.a_eq L.scalar.disk hx i N)

variable {L : Listing d} {n₀ M ν : ℝ} {k : ℕ} {b : Cell}

theorem atLevel_iff : AtLevel L n₀ M k b ↔ Available L.scalar.disk n₀ M k b := by
  constructor
  · intro h i x hx c hc D r hD hr q t
    exact h i x hx c hc D r ⟨hD,hr,q.congr (fun j =>
      (vacuum L i (Ioo_subset_Icc_self hx) (c j)).symm),t⟩
  · intro h i x hx c hc D r u
    exact h i x hx c hc D r u.ordinary u.ratio
      (u.left.congr (fun j => vacuum L i (Ioo_subset_Icc_self hx) (c j))) u.quotient

theorem of_small (hn : 0 < n₀) (s : SmallCells L.scalar.disk n₀ M ν) : Thin L n₀ M := by
  intro ε he
  obtain ⟨k,b,_,h,_,m⟩ := choose_cell hn s (div_pos he (pow_pos hn 4))
  rw [div_mul_cancel₀ _ (pow_pos hn 4).ne'] at m
  exact ⟨k,b,atLevel_iff.mpr h,m⟩

theorem Thin.growth (h : Thin L n₀ M) (hn : 0 < n₀) (rate : d.Rate) :
    EnergyGrowth L.scalar.disk := by
  intro η hη
  obtain ⟨k,b,t,hb⟩ := h _ (mul_pos hη (pow_pos hn 4))
  obtain ⟨q,hq⟩ := cutoff_exists b
  have m := le_max_right 0 M
  have v := le_max_left 0 M
  have c : 0 / n₀^4 ≤ max 0 M := by rw [zero_div]; exact v
  refine ⟨constant b q n₀ (max 0 M) η,fun i x hx s hs H r e u => ?_⟩
  exact one_box hn (upper L) (L.rate_iff.mp rate) m c v (atLevel_iff.mp t) hq hb hx hs u

end SectorGap.Calibrated

#print axioms SectorGap.Calibrated.upper
#print axioms SectorGap.Calibrated.vacuum
#print axioms SectorGap.Calibrated.atLevel_iff
#print axioms SectorGap.Calibrated.of_small
#print axioms SectorGap.Calibrated.Thin.growth
