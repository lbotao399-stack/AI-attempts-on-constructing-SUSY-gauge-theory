import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open scoped Matrix BigOperators
namespace OriginalActualFlatGraph
open XuGap.ActualFiniteSU2OverlapU01
def vSq (v : Fin 4 → ℝ) : ℝ := ∑ μ, v μ ^ 2
def graphX (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => -Complex.I * ∑ μ : Fin 4,
    (v μ : ℂ) * gammaSpin μ (Fin.natAdd 2 i) (Fin.castAdd 2 j)

theorem graphX_gram (v : Fin 4 → ℝ) :
    (graphX v)ᴴ * graphX v = (vSq v : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [graphX, vSq, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, pow_two] <;> ring

def graphF (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if h : i.val < 2 then if i.val=j.val then 1 else 0
    else graphX v ⟨i.val-2, by omega⟩ j

theorem graphF_gram (v : Fin 4 → ℝ) :
    (graphF v)ᴴ * graphF v = ((1+vSq v : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [graphF, graphX, vSq, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, pow_two] <;> ring

def graphFComp (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if h : i.val < 2 then -(graphX v)ᴴ ⟨i.val,h⟩ j
    else if i.val-2=j.val then 1 else 0

theorem graphFComp_gram (v : Fin 4 → ℝ) :
    (graphFComp v)ᴴ * graphFComp v = ((1+vSq v : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [graphFComp, graphX, vSq, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, pow_two] <;> ring

def graphColumn (b : Bool) (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  if b then graphF v else graphFComp v

def graphScale (v : Fin 4 → ℝ) : ℝ := 1+vSq v

theorem graphScale_pos (v : Fin 4 → ℝ) : 0 < graphScale v := by
  have h : 0 ≤ vSq v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold graphScale
  linarith

theorem graphColumn_gram (b : Bool) (v : Fin 4 → ℝ) :
    (graphColumn b v)ᴴ * graphColumn b v = (graphScale v : ℂ) • 1 := by
  cases b <;> simp [graphColumn, graphScale, graphF_gram, graphFComp_gram]

noncomputable def graphProjector (b : Bool) (v : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (graphScale v : ℂ)⁻¹ • (graphColumn b v * (graphColumn b v)ᴴ)

theorem graphProjector_herm (b : Bool) (v : Fin 4 → ℝ) :
    (graphProjector b v)ᴴ = graphProjector b v := by
  simp [graphProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]

theorem graphProjector_idem (b : Bool) (v : Fin 4 → ℝ) :
    graphProjector b v * graphProjector b v = graphProjector b v := by
  have hn : (graphScale v : ℂ) ≠ 0 := by exact_mod_cast (graphScale_pos v).ne'
  unfold graphProjector
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hk : (graphColumn b v * (graphColumn b v)ᴴ) *
      (graphColumn b v * (graphColumn b v)ᴴ) =
      (graphScale v : ℂ) • (graphColumn b v * (graphColumn b v)ᴴ) := by
    calc
      _ = graphColumn b v * ((graphColumn b v)ᴴ * graphColumn b v) *
                (graphColumn b v)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [graphColumn_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hk, smul_smul, smul_smul]
  congr 1
  field_simp

def graphRead (b : Bool) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j => if j.val = (if b then i.val else i.val+2) then 1 else 0

theorem graphRead_column (b : Bool) (v : Fin 4 → ℝ) :
    graphRead b * graphColumn b v = 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [graphRead, graphColumn, graphF, graphFComp, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- Literal Ends(5): the coarse retained graph component is read in its
native Weyl chart, then placed in the fine graph and multiplied by t_l. -/
noncomputable def actualOpenEnd (b : Bool) (vf vc : Fin 4 → ℝ) (t : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (t / (graphScale vc : ℂ)) • (graphColumn b vf * (graphColumn b vc)ᴴ)

theorem actualOpenEnd_reading (b : Bool) (vf vc : Fin 4 → ℝ) (t : ℂ) :
    actualOpenEnd b vf vc t =
      t • (graphColumn b vf * graphRead b * graphProjector b vc) := by
  unfold actualOpenEnd graphProjector
  rw [Matrix.mul_smul, smul_smul, div_eq_mul_inv]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (graphRead b) (graphColumn b vc),
    graphRead_column, Matrix.one_mul]

noncomputable def aliasGramFactor (vf vc : Fin 4 → ℝ) (t : ℂ) : ℝ :=
  Complex.normSq t * graphScale vf / graphScale vc

theorem aliasGramFactor_nonneg (vf vc : Fin 4 → ℝ) (t : ℂ) :
    0 ≤ aliasGramFactor vf vc t :=
  div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (graphScale_pos _).le)
    (graphScale_pos _).le

theorem actualOpenEnd_gram (b : Bool) (vf vc : Fin 4 → ℝ) (t : ℂ) :
    (actualOpenEnd b vf vc t)ᴴ * actualOpenEnd b vf vc t =
      (aliasGramFactor vf vc t : ℂ) • graphProjector b vc := by
  have hn : (graphScale vc : ℂ) ≠ 0 := by exact_mod_cast (graphScale_pos vc).ne'
  unfold actualOpenEnd graphProjector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul]
  have hp : (graphColumn b vc * (graphColumn b vf)ᴴ) *
       (graphColumn b vf * (graphColumn b vc)ᴴ) =
       (graphScale vf : ℂ) • (graphColumn b vc * (graphColumn b vc)ᴴ) := by
    calc
      _ = graphColumn b vc * ((graphColumn b vf)ᴴ * graphColumn b vf) *
                (graphColumn b vc)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [graphColumn_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hp, smul_smul, smul_smul, smul_smul]
  congr 1
  unfold aliasGramFactor
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  field_simp

/-- Actual original centered X raw signs: occupied removes minus,
empty creates plus (spinJ is unitary on the latter). -/
def bareRawProjector (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  (graphRead (!b))ᴴ * graphRead (!b)

theorem bareRawProjectedGram (b : Bool) (v : Fin 4 → ℝ) :
    (graphColumn b v)ᴴ * bareRawProjector b * graphColumn b v =
      (vSq v : ℂ) • 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [bareRawProjector, graphRead, graphColumn, graphF, graphFComp, graphX,
      vSq, gammaSpin, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, pow_two] <;> ring

noncomputable def bareWeight (v : Fin 4 → ℝ) : ℝ := vSq v / graphScale v

theorem bareWeight_nonneg (v : Fin 4 → ℝ) : 0 ≤ bareWeight v :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (graphScale_pos _).le

theorem actualBareMetric (b : Bool) (v : Fin 4 → ℝ) :
    graphProjector b v * bareRawProjector b * graphProjector b v =
      (bareWeight v : ℂ) • graphProjector b v := by
  have hn : (graphScale v : ℂ) ≠ 0 := by exact_mod_cast (graphScale_pos v).ne'
  unfold graphProjector bareWeight
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  have hp : (graphColumn b v * (graphColumn b v)ᴴ * bareRawProjector b) *
      (graphColumn b v * (graphColumn b v)ᴴ) =
          (vSq v : ℂ) • (graphColumn b v * (graphColumn b v)ᴴ) := by
    calc
      _ = graphColumn b v * ((graphColumn b v)ᴴ * bareRawProjector b *
               graphColumn b v) * (graphColumn b v)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [bareRawProjectedGram, Matrix.mul_smul, Matrix.mul_one,
                       Matrix.smul_mul]
  rw [hp, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

def pairJ : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]

/-- Momentum conjugation includes v -> -v; a false same-momentum
quaternionic identity would lose the odd graph sign. -/
theorem actualGraphReality (b : Bool) (v : Fin 4 → ℝ) :
    graphColumn b v * pairJ =
      spinJ * (graphColumn b (fun μ => -v μ)).map (starRingEnd ℂ) := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [graphColumn, graphF, graphFComp, graphX, pairJ, spinJ, gammaSpin,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

theorem graphProjector_leftColumn (b : Bool) (v : Fin 4 → ℝ) :
    graphProjector b v * graphColumn b v = graphColumn b v := by
  have hn : (graphScale v : ℂ) ≠ 0 := by exact_mod_cast (graphScale_pos v).ne'
  unfold graphProjector
  rw [Matrix.smul_mul, Matrix.mul_assoc, graphColumn_gram,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem actualOpenEnd_fineProjected (b : Bool) (vf vc : Fin 4 → ℝ) (t : ℂ) :
    graphProjector b vf * actualOpenEnd b vf vc t = actualOpenEnd b vf vc t := by
  unfold actualOpenEnd
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, graphProjector_leftColumn]

/-- Tree(1) actual uniform signed pair with its L^-1 child normalizer.
All aliases retained. This is its Hermitian mass metric after same
quaternionic orientation is removed; no independently chosen Gram. -/
noncomputable def stationaryAliasMetric {I : Type*} [Fintype I]
    (b : Bool) (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (L : ℂ)⁻¹ • ∑ i, (actualOpenEnd b (vf i) vc (t i))ᴴ *
    ((w i : ℂ) • graphProjector b (vf i)) * actualOpenEnd b (vf i) vc (t i)

noncomputable def stationaryAliasWeight {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) : ℝ :=
  L⁻¹ * ∑ i, w i * aliasGramFactor (vf i) vc (t i)

theorem actualStationaryAliasMetric {I : Type*} [Fintype I]
    (b : Bool) (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) :
    stationaryAliasMetric b L vf vc t w =
      (stationaryAliasWeight L vf vc t w : ℂ) • graphProjector b vc := by
  have hp (i : I) :
      (actualOpenEnd b (vf i) vc (t i))ᴴ *
        ((w i : ℂ) • graphProjector b (vf i)) *
          actualOpenEnd b (vf i) vc (t i) =
        ((w i * aliasGramFactor (vf i) vc (t i) : ℝ) : ℂ) • graphProjector b vc := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      actualOpenEnd_fineProjected, actualOpenEnd_gram, smul_smul]
    push_cast
    rfl
  unfold stationaryAliasMetric stationaryAliasWeight
  simp only [hp, ← Finset.sum_smul, smul_smul]
  push_cast
  rfl

theorem stationaryAliasWeight_nonneg {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ stationaryAliasWeight L vf vc t w :=
  mul_nonneg (inv_nonneg.mpr hL.le) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (aliasGramFactor_nonneg _ _ _)))

theorem stationaryAlias_principal_lower {I : Type*} [Fintype I] [DecidableEq I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) (i0 : I) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) :
    L⁻¹ * (w i0 * aliasGramFactor (vf i0) vc (t i0)) ≤
      stationaryAliasWeight L vf vc t w := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
  exact Finset.single_le_sum (fun i _ =>
    mul_nonneg (hw i) (aliasGramFactor_nonneg _ _ _)) (Finset.mem_univ _)

/- The actual variable smooth filter Spin history (1),(2), not the
single-order fit h_M^m at each joint. The argument order is s to N,
ratio j is L_(j+1), exponent j is m_(j+1). -/
abbrev Momentum := Fin 4 → ℝ
def historyWidth (ratio : ℕ → ℕ) (s N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico s N, ratio j

noncomputable def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

noncomputable def centeredBox (M : ℕ) (q : Momentum) : ℝ :=
  ∏ μ, centeredBoxRatio M (q μ)

noncomputable def aliasMomentum (M : ℕ) (p : Momentum) (l : Fin 4 → Fin M) :
    Momentum :=
  fun μ => (p μ + 2*Real.pi*(l μ).val)/(M:ℝ)

noncomputable def wilsonK (q : Momentum) : ℝ :=
  -1 + ∑ μ, (1-Real.cos (q μ))
noncomputable def wilsonOmegaSq (q : Momentum) : ℝ :=
  wilsonK q^2 + ∑ μ, Real.sin (q μ)^2

noncomputable def historyFilter (ratio order : ℕ → ℕ) (s N : ℕ)
    (q : Momentum) : ℝ :=
  ∏ j ∈ Finset.Ico s N,
    centeredBox (ratio j) (fun μ => (historyWidth ratio (j+1) N : ℝ)*q μ) ^ order j

noncomputable def historyVector (ratio order : ℕ → ℕ) (s N : ℕ)
    (p : Momentum) : Momentum :=
  let M := historyWidth ratio s N
  fun μ => (M:ℝ)⁻¹ * ∑ l : Fin 4 → Fin M,
    (historyFilter ratio order s N (aliasMomentum M p l))^2 *
      (Real.sin (aliasMomentum M p l μ)/
        (Real.sqrt (wilsonOmegaSq (aliasMomentum M p l)) +
            wilsonK (aliasMomentum M p l)))

noncomputable def historyT (ratio order : ℕ → ℕ) (s : ℕ)
    (p : Momentum) (l : Fin 4 → Fin (ratio s)) : ℂ :=
  (Real.sqrt ((ratio s : ℝ)⁻¹) *
    centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s : ℝ)

theorem historyWidth_bare (ratio : ℕ → ℕ) (N : ℕ) :
    historyWidth ratio N N = 1 := by simp [historyWidth]

theorem historyFilter_bare (ratio order : ℕ → ℕ) (N : ℕ)
    (q : Momentum) : historyFilter ratio order N N q = 1 := by simp [historyFilter]

/-- Actual bare symbol away from the removable pole. The physical
all-four AP grid has no zero momentum; p=0 lifted analytic continuation
is a separate earlier mathematical chart. -/
theorem historyVector_bare (ratio order : ℕ → ℕ) (N : ℕ) (p : Momentum)
    (μ : Fin 4) :
    historyVector ratio order N N p μ =
      Real.sin (p μ)/(Real.sqrt (wilsonOmegaSq p)+wilsonK p) := by
  unfold historyVector
  have hm : historyWidth ratio N N = 1 := historyWidth_bare ratio N
  have hall (l : Fin 4 → Fin (historyWidth ratio N N)) :
      aliasMomentum (historyWidth ratio N N) p l = p := by
    funext ν
    have hv : (l ν).val = 0 := by
      have hb := (l ν).isLt
      omega
    unfold aliasMomentum
    simp [hv,hm]
  simp [historyFilter_bare, hall, hm]

/-- Generate scalar from the true bare raw metric and every exact
variable smooth alias. depth=number of actual backward steps from N;
only depth≤N is used physically. -/
noncomputable def actualHistoryWeight (ratio order : ℕ → ℕ) (N : ℕ) :
    ℕ → Momentum → ℝ
  | 0, p => bareWeight (historyVector ratio order N N p)
  | k+1, p =>
    let s := N-(k+1)
    stationaryAliasWeight (ratio s : ℝ)
      (fun l : Fin 4 → Fin (ratio s) =>
        historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l))
      (historyVector ratio order s N p)
      (historyT ratio order s p)
      (fun l => actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l))

theorem actualHistoryWeight_nonneg (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) (k : ℕ) (p : Momentum) :
    0 ≤ actualHistoryWeight ratio order N k p := by
  induction k generalizing p with
  | zero => exact bareWeight_nonneg _
  | succ k ih =>
    rw [actualHistoryWeight]
    apply stationaryAliasWeight_nonneg
    · exact_mod_cast hr _
    · intro l
      exact ih _

noncomputable def actualHistoryMetric (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (k : ℕ) (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ :=
  (actualHistoryWeight ratio order N k p : ℂ) •
    graphProjector b (historyVector ratio order (N-k) N p)

/-- The generated metric is exactly the physical bare centered source,
not a new stationary fitted input. -/
theorem actualHistoryMetric_bare (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (p : Momentum) :
    actualHistoryMetric ratio order N b 0 p =
      graphProjector b (historyVector ratio order N N p) *
      bareRawProjector b *
      graphProjector b (historyVector ratio order N N p) := by
  simp only [actualHistoryMetric, actualHistoryWeight, Nat.sub_zero, actualBareMetric]

/-- Exact actual Tree(1) metric step for every genuine adjacent depth.
The incoming physical metric is the recursive one, not independently
supplied w or Gram. -/
theorem actualHistoryMetric_step (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (k : ℕ) (p : Momentum) (hk : k < N) :
    let s := N-(k+1)
    let vf := fun l : Fin 4 → Fin (ratio s) =>
      historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l)
    let vc := historyVector ratio order s N p
    let t := historyT ratio order s p
    actualHistoryMetric ratio order N b (k+1) p =
      ((ratio s : ℝ) : ℂ)⁻¹ • ∑ l,
        (actualOpenEnd b (vf l) vc (t l))ᴴ *
        actualHistoryMetric ratio order N b k (aliasMomentum (ratio s) p l) *
        actualOpenEnd b (vf l) vc (t l) := by
  dsimp only
  have hs : N-(k+1)+1=N-k := by omega
  let s := N-(k+1)
  let vf := fun l : Fin 4 → Fin (ratio s) =>
      historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l)
  let vc := historyVector ratio order s N p
  let t := historyT ratio order s p
  let w := fun l : Fin 4 → Fin (ratio s) =>
      actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l)
  have h := actualStationaryAliasMetric b (ratio s : ℝ) vf vc t w
  change ((stationaryAliasWeight (ratio s : ℝ) vf vc t w : ℝ) : ℂ) •
      graphProjector b vc = ((ratio s : ℝ) : ℂ)⁻¹ • ∑ l,
      (actualOpenEnd b (vf l) vc (t l))ᴴ *
        ((w l : ℂ) • graphProjector b
          (historyVector ratio order (N-k) N (aliasMomentum (ratio s) p l))) *
        actualOpenEnd b (vf l) vc (t l)
  rw [← hs]
  exact h.symm

noncomputable def centeredMomentum (p : ℝ) : ℝ := if Real.pi < p then p-2*Real.pi else p

noncomputable def literalPrincipalAlias (L : ℕ) (hL : 0 < L) (p : Momentum) :
    Fin 4 → Fin L :=
  fun μ => if Real.pi < p μ then ⟨L-1,by omega⟩ else ⟨0,hL⟩

def zeroAlias (L : ℕ) (hL : 0 < L) : Fin 4 → Fin L := fun _ => ⟨0,hL⟩

theorem aliasMomentum_zero (L : ℕ) (hL : 0 < L) (p : Momentum) :
    aliasMomentum L p (zeroAlias L hL) = fun μ => p μ/(L:ℝ) := by
  funext μ
  simp [aliasMomentum, zeroAlias]

/-- Explicit retained genuine principal path: uses the same actual
nonzero-frequency graph values and t_0 at every variable step. -/
noncomputable def actualPrincipalWeight (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) : ℕ → Momentum → ℝ
  | 0,p => bareWeight (historyVector ratio order N N p)
  | k+1,p =>
    let s := N-(k+1)
    let l := literalPrincipalAlias (ratio s) (hr s) p
    let q := aliasMomentum (ratio s) p l
    (ratio s : ℝ)⁻¹ *
      (actualPrincipalWeight ratio order N hr k q *
        aliasGramFactor (historyVector ratio order (s+1) N q)
          (historyVector ratio order s N p) (historyT ratio order s p l))

theorem actualPrincipalWeight_nonneg (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) (k : ℕ) (p : Momentum) :
    0 ≤ actualPrincipalWeight ratio order N hr k p := by
  induction k generalizing p with
  | zero => exact bareWeight_nonneg _
  | succ k ih =>
    rw [actualPrincipalWeight]
    apply mul_nonneg
    · exact inv_nonneg.mpr (by positivity)
    · exact mul_nonneg (ih _) (aliasGramFactor_nonneg _ _ _)

theorem actualPrincipalWeight_le (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) (k : ℕ) (p : Momentum) :
    actualPrincipalWeight ratio order N hr k p ≤
      actualHistoryWeight ratio order N k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    let s := N-(k+1)
    let L := ratio s
    let l0 := literalPrincipalAlias L (hr s) p
    let q := aliasMomentum L p l0
    let vf := fun l : Fin 4 → Fin L =>
      historyVector ratio order (s+1) N (aliasMomentum L p l)
    let vc := historyVector ratio order s N p
    let t := historyT ratio order s p
    let w := fun l : Fin 4 → Fin L =>
      actualHistoryWeight ratio order N k (aliasMomentum L p l)
    have hL : 0 < (L:ℝ) := by exact_mod_cast hr s
    have h1 : (L:ℝ)⁻¹ * (actualPrincipalWeight ratio order N hr k q *
         aliasGramFactor (vf l0) vc (t l0)) ≤
        (L:ℝ)⁻¹ * (w l0 * aliasGramFactor (vf l0) vc (t l0)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ih q) (aliasGramFactor_nonneg _ _ _))
        (inv_nonneg.mpr hL.le)
    have h2 := stationaryAlias_principal_lower (L:ℝ) vf vc t w l0 hL
      (fun l => actualHistoryWeight_nonneg ratio order N hr k _)
    change (L:ℝ)⁻¹ * (actualPrincipalWeight ratio order N hr k q *
      aliasGramFactor (vf l0) vc (t l0)) ≤ stationaryAliasWeight (L:ℝ) vf vc t w
    exact h1.trans h2

/-- Literal momentum label on original U01 four-axis AP native sites. -/
noncomputable def actualAPMomentum {n : ℕ} (x : Site n) : Momentum :=
  fun μ => (2*Real.pi*((coord x μ).val:ℝ)+Real.pi)/(n:ℝ)

theorem actualAPMomentum_pos {n : ℕ} (hn : 0 < n) (x : Site n) (μ : Fin 4) :
    0 < actualAPMomentum x μ := by
  unfold actualAPMomentum
  have hnc : (0:ℝ)<n := by exact_mod_cast hn
  exact div_pos (by positivity) hnc

theorem actualAPMomentum_lt {n : ℕ} (hn : 0 < n) (x : Site n) (μ : Fin 4) :
    actualAPMomentum x μ < 2*Real.pi := by
  unfold actualAPMomentum
  have hnc : (0:ℝ)<n := by exact_mod_cast hn
  apply (div_lt_iff₀ hnc).mpr
  have h : ((coord x μ).val:ℝ)+1 ≤ n := by exact_mod_cast (coord x μ).isLt
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]

noncomputable def actualAPSpinMetric (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (k : ℕ) {n : ℕ} (x : Site n) : Matrix (Fin 4) (Fin 4) ℂ :=
  actualHistoryMetric ratio order N b k (actualAPMomentum x)

/-- Exact literal momentum-coordinate native Site × spin × adjoint color
metric. Fourier read/periodization is the separately derived original DFT. -/
noncomputable def actualNativeMomentumMetric (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (k n : ℕ) : Op n :=
  fun i j => if i.1=j.1 ∧ i.2.2=j.2.2 then
    actualAPSpinMetric ratio order N b k i.1 i.2.1 j.2.1 else 0

theorem nativeMomentumMetric_sameSiteColor (ratio order : ℕ → ℕ) (N : ℕ)
    (b : Bool) (k : ℕ) {n : ℕ} (x : Site n) (c : Fin 3) (i j : Fin 4) :
    actualNativeMomentumMetric ratio order N b k n (x,i,c) (x,j,c) =
       actualAPSpinMetric ratio order N b k x i j := by
  simp [actualNativeMomentumMetric]

theorem centeredBoxRatio_periodic (M : ℕ) (hM : Odd M) (q : ℝ) :
    centeredBoxRatio M (q+2*Real.pi) = centeredBoxRatio M q := by
  have h1 : Real.sin ((q+2*Real.pi)/2) = -Real.sin (q/2) := by
    rw [show (q+2*Real.pi)/2=q/2+Real.pi by ring, Real.sin_add_pi]
  have h2 : Real.sin ((M:ℝ)*(q+2*Real.pi)/2) =
      -Real.sin ((M:ℝ)*q/2) := by
    rw [show (M:ℝ)*(q+2*Real.pi)/2=(M:ℝ)*q/2+(M:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi, hM.neg_one_pow]
    ring
  unfold centeredBoxRatio
  rw [h1,h2]
  by_cases h : Real.sin (q/2)=0 <;> simp [h]

theorem literalPrincipal_center (L : ℕ) (hL : 2≤L) (p : Momentum)
    (μ : Fin 4) :
    centeredMomentum (aliasMomentum L p
      (literalPrincipalAlias L (by omega) p) μ) =
      centeredMomentum (p μ)/(L:ℝ) := by
  have hLc : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hL2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  by_cases h : Real.pi < p μ
  · have he : aliasMomentum L p
        (literalPrincipalAlias L (by omega) p) μ =
        2*Real.pi+(p μ-2*Real.pi)/(L:ℝ) := by
      simp only [aliasMomentum, literalPrincipalAlias, h, if_true]
      have hc : ((L-1:ℕ):ℝ) = (L:ℝ)-1 := by
        rw [Nat.cast_sub (show 1≤L by omega), Nat.cast_one]
      rw [hc]
      field_simp
      ring
    have hq : Real.pi < 2*Real.pi+(p μ-2*Real.pi)/(L:ℝ) := by
      have hh : -Real.pi < (p μ-2*Real.pi)/(L:ℝ) := by
        apply (lt_div_iff₀ hLc).mpr
        nlinarith [mul_nonneg Real.pi_pos.le (show 0≤(L:ℝ)-1 by linarith)]
      linarith
    rw [he]
    simp only [centeredMomentum, hq, h, if_true]
    ring
  · have he : aliasMomentum L p
        (literalPrincipalAlias L (by omega) p) μ = p μ/(L:ℝ) := by
      simp [aliasMomentum, literalPrincipalAlias, h]
    have hq : ¬ Real.pi < p μ/(L:ℝ) := by
      rw [not_lt, div_le_iff₀ hLc]
      nlinarith [le_of_not_gt h, mul_nonneg Real.pi_pos.le
        (show 0≤(L:ℝ)-1 by linarith)]
    rw [he]
    simp [centeredMomentum, h, hq]

noncomputable def uWilson (q : Momentum) (i : Fin 4) : ℝ :=
  1-Real.cos (q i)

theorem uWilson_nonneg (q : Momentum) (i : Fin 4) : 0≤uWilson q i :=
  sub_nonneg.mpr (Real.cos_le_one _)

theorem sinSquared_u (q : Momentum) (i : Fin 4) :
    (Real.sin (q i))^2=2*uWilson q i-(uWilson q i)^2 := by
  unfold uWilson
  nlinarith [Real.sin_sq_add_cos_sq (q i)]

theorem omegaSquared_actual (q : Momentum) :
    wilsonOmegaSq q=1+2*(uWilson q 0*uWilson q 1+uWilson q 0*uWilson q 2+
      uWilson q 0*uWilson q 3+uWilson q 1*uWilson q 2+
      uWilson q 1*uWilson q 3+uWilson q 2*uWilson q 3) := by
  unfold wilsonOmegaSq wilsonK
  change (-1+∑ μ,uWilson q μ)^2+(∑ μ,(Real.sin (q μ))^2)=_
  simp only [Fin.sum_univ_four,sinSquared_u]
  ring

theorem omegaSquared_ge_one (q : Momentum) : 1≤wilsonOmegaSq q := by
  rw [omegaSquared_actual]
  have h (i j:Fin 4):0≤uWilson q i*uWilson q j :=
    mul_nonneg (uWilson_nonneg q i) (uWilson_nonneg q j)
  linarith [h 0 1,h 0 2,h 0 3,h 1 2,h 1 3,h 2 3]

theorem denominator_lower (q : Momentum) :
    ∑ μ,uWilson q μ ≤ Real.sqrt (wilsonOmegaSq q)+wilsonK q := by
  have h:=Real.sqrt_le_sqrt (omegaSquared_ge_one q)
  rw [Real.sqrt_one] at h
  unfold wilsonK
  change _ ≤ Real.sqrt (wilsonOmegaSq q)+(-1+∑ μ,uWilson q μ)
  linarith

theorem denominator_pos (q : Momentum)
    (hlo : ∀ μ,0≤q μ) (hhi : ∀ μ,q μ<2*Real.pi)
    (hne : ∃ μ,q μ≠0) : 0 < Real.sqrt (wilsonOmegaSq q)+wilsonK q := by
  obtain ⟨μ,hμ⟩:=hne
  have hp:0<uWilson q μ := by
    unfold uWilson
    have hcos:Real.cos (q μ)≠1 := by
      intro he
      apply hμ
      exact (Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [hlo μ,Real.pi_pos]) (hhi μ)).mp he
    exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hcos)
  have hs:0<∑ ν,uWilson q ν :=
    Finset.sum_pos' (fun i _=>uWilson_nonneg q i) ⟨μ,Finset.mem_univ _,hp⟩
  exact hs.trans_le (denominator_lower q)

theorem historyWidth_pos (ratio : ℕ → ℕ) (s N : ℕ) (hr : ∀ j,0<ratio j) :
    0 < historyWidth ratio s N := by
  unfold historyWidth
  exact Finset.prod_pos (fun j _ => hr j)

theorem aliasMomentum_range (L : ℕ) (hL : 0 < L) (p : Momentum)
    (hp : ∀ μ,0<p μ ∧ p μ<2*Real.pi) (l : Fin 4 → Fin L) (μ : Fin 4) :
    0 < aliasMomentum L p l μ ∧ aliasMomentum L p l μ < 2*Real.pi := by
  unfold aliasMomentum
  have hLc : (0:ℝ) < L := by exact_mod_cast hL
  constructor
  · apply div_pos
    · have hnon : 0≤2*Real.pi*((l μ).val:ℝ) := by positivity
      linarith [(hp μ).1]
    · exact hLc
  · rw [div_lt_iff₀ hLc]
    have hv : ((l μ).val:ℝ)+1≤L := by exact_mod_cast (l μ).isLt
    nlinarith [(hp μ).2,mul_nonneg Real.pi_pos.le
      (show 0≤(L:ℝ)-((l μ).val:ℝ)-1 by linarith)]

/-- All actual cumulative aliases and recursive adjacent aliases on
the canonical AP mesh are valid nonzero Wilson graph arguments. -/
theorem actualHistoryAliasDenominator (ratio : ℕ → ℕ) (s N : ℕ)
    (hr : ∀ j,0<ratio j) (p : Momentum)
    (hp : ∀ μ,0<p μ ∧ p μ<2*Real.pi)
    (l : Fin 4 → Fin (historyWidth ratio s N)) :
    0 < Real.sqrt (wilsonOmegaSq (aliasMomentum (historyWidth ratio s N) p l))+
      wilsonK (aliasMomentum (historyWidth ratio s N) p l) := by
  have hM := historyWidth_pos ratio s N hr
  apply denominator_pos
  · exact fun μ => (aliasMomentum_range _ hM p hp l μ).1.le
  · exact fun μ => (aliasMomentum_range _ hM p hp l μ).2
  · exact ⟨0,ne_of_gt (aliasMomentum_range _ hM p hp l 0).1⟩

theorem actualAPHistoryAliasDenominator (ratio : ℕ → ℕ) (s N : ℕ)
    (hr : ∀ j,0<ratio j) {n : ℕ} (hn : 0<n) (x : Site n)
    (l : Fin 4 → Fin (historyWidth ratio s N)) :
    0 < Real.sqrt (wilsonOmegaSq (aliasMomentum (historyWidth ratio s N)
          (actualAPMomentum x) l))+
      wilsonK (aliasMomentum (historyWidth ratio s N) (actualAPMomentum x) l) :=
  actualHistoryAliasDenominator ratio s N hr _ (fun μ =>
    ⟨actualAPMomentum_pos hn x μ,actualAPMomentum_lt hn x μ⟩) l

/-- Lifted soft zero only: actual all-four AP physical mesh never
contains this point. Original centered probability box has one
principal alias in its exact continued soft graph. -/
theorem historyT_soft_principal (ratio order : ℕ → ℕ) (s : ℕ)
    (hr : 0 < ratio s) :
    historyT ratio order s (fun _ => 0) (zeroAlias (ratio s) hr) =
      (Real.sqrt ((ratio s : ℝ)⁻¹) : ℂ) := by
  simp [historyT, aliasMomentum, zeroAlias, centeredBox, centeredBoxRatio]

theorem historyT_soft_nonprincipal (ratio order : ℕ → ℕ) (s : ℕ)
    (hr : 0 < ratio s) (ho : 0 < order s)
    (l : Fin 4 → Fin (ratio s)) (hl : l ≠ zeroAlias (ratio s) hr) :
    historyT ratio order s (fun _ => 0) l = 0 := by
  have hne : ∃ μ, l μ ≠ zeroAlias (ratio s) hr μ := by
    by_contra! h
    exact hl (funext h)
  obtain ⟨μ,hμ⟩ := hne
  let L := ratio s
  let q := aliasMomentum L (fun _ => 0) l
  have hL : (0:ℝ)<L := by exact_mod_cast hr
  have hv : 0 < (l μ).val := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hμ
    exact Fin.ext h
  have hv' : ((l μ).val:ℝ)<L := by exact_mod_cast (l μ).isLt
  have hq : q μ / 2 = Real.pi * (l μ).val / (L:ℝ) := by
    dsimp [q,aliasMomentum]
    ring
  have hd : 0 < Real.sin (q μ/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hq]
      exact div_pos (mul_pos Real.pi_pos (by exact_mod_cast hv)) hL
    · rw [hq]
      apply (div_lt_iff₀ hL).mpr
      nlinarith [mul_lt_mul_of_pos_left hv' Real.pi_pos]
  have hn : Real.sin ((L:ℝ)*q μ/2)=0 := by
    rw [show (L:ℝ)*q μ/2=(L:ℝ)*(q μ/2) by ring,hq]
    have he : (L:ℝ)*(Real.pi*(l μ).val/(L:ℝ))=(l μ).val*Real.pi := by
      field_simp
    rw [he,Real.sin_nat_mul_pi]
  have hz : centeredBox L q = 0 := by
    unfold centeredBox
    apply Finset.prod_eq_zero (Finset.mem_univ μ)
    simp only [centeredBoxRatio, if_neg hd.ne', hn, zero_div]
  unfold historyT
  change ((Real.sqrt ((L:ℝ)⁻¹)*centeredBox L q^order s : ℝ):ℂ)=0
  rw [hz,zero_pow ho.ne',mul_zero,Complex.ofReal_zero]

/-- Literal scalar graph multiplier along the actual chosen canonical
principal alias, *including* the L^-1 physical uniform mass unit. -/
noncomputable def actualPrincipalFactor (ratio order : ℕ → ℕ) (s N : ℕ)
    (hr : ∀ j,0<ratio j) (p : Momentum) : ℝ :=
  let l := literalPrincipalAlias (ratio s) (hr s) p
  let q := aliasMomentum (ratio s) p l
  (ratio s : ℝ)⁻¹ *
    aliasGramFactor (historyVector ratio order (s+1) N q)
      (historyVector ratio order s N p) (historyT ratio order s p l)

theorem actualPrincipalFactor_nonneg (ratio order : ℕ → ℕ) (s N : ℕ)
    (hr : ∀ j,0<ratio j) (p : Momentum) :
    0 ≤ actualPrincipalFactor ratio order s N hr p := by
  unfold actualPrincipalFactor
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (aliasGramFactor_nonneg _ _ _)

/-- Actual finite principal coefficient product, not an abstract
product of unspecified positive subspace weights. -/
noncomputable def principalFactors (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j,0<ratio j) : ℕ → Momentum → List ℝ
  | 0,_ => []
  | k+1,p =>
    let s := N-(k+1)
    actualPrincipalFactor ratio order s N hr p ::
      principalFactors ratio order N hr k
        (aliasMomentum (ratio s) p (literalPrincipalAlias (ratio s) (hr s) p))

noncomputable def principalTerminalMomentum (ratio : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j,0<ratio j) : ℕ → Momentum → Momentum
  | 0,p => p
  | k+1,p =>
    let s := N-(k+1)
    principalTerminalMomentum ratio N hr k
      (aliasMomentum (ratio s) p (literalPrincipalAlias (ratio s) (hr s) p))

theorem actualPrincipalWeight_product (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j,0<ratio j) (k : ℕ) (p : Momentum) :
    actualPrincipalWeight ratio order N hr k p =
      (principalFactors ratio order N hr k p).prod *
       bareWeight (historyVector ratio order N N
         (principalTerminalMomentum ratio N hr k p)) := by
  induction k generalizing p with
  | zero => simp [actualPrincipalWeight,principalFactors,principalTerminalMomentum]
  | succ k ih =>
    rw [actualPrincipalWeight,principalFactors,principalTerminalMomentum,
      List.prod_cons,actualPrincipalFactor]
    rw [ih]
    ring

/-- Exact adjacent mixed-radix full actual alias roster. L is the
coarse-to-next ratio and M the remaining physical width. -/
def adjacentAliasEquiv (L M : ℕ) :
    ((Fin 4 → Fin L) × (Fin 4 → Fin M)) ≃ (Fin 4 → Fin (M*L)) where
  toFun u := fun μ => finProdFinEquiv (u.2 μ,u.1 μ)
  invFun z := (fun μ => (finProdFinEquiv.symm (z μ)).2,
    fun μ => (finProdFinEquiv.symm (z μ)).1)
  left_inv u := by
    apply Prod.ext <;> funext μ <;> simp
  right_inv z := by
    funext μ
    exact finProdFinEquiv.apply_symm_apply (z μ)

theorem actualAdjacentAlias (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(l:Fin 4→Fin L)(r:Fin 4→Fin M) :
    aliasMomentum M (aliasMomentum L p l) r =
      aliasMomentum (M*L) p (adjacentAliasEquiv L M (l,r)) := by
  funext μ
  unfold aliasMomentum
  change ( (p μ+2*Real.pi*(l μ).val)/(L:ℝ)+2*Real.pi*(r μ).val)/(M:ℝ) =
    (p μ+2*Real.pi*((l μ).val+L*(r μ).val:ℕ))/(M*L:ℕ)
  push_cast
  have hLc:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hMc:(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  field_simp
  ring

theorem actualAliasSumNest (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(f:Momentum→ℝ):
    (∑ u:Fin 4→Fin (M*L),f (aliasMomentum (M*L) p u)) =
      ∑ l:Fin 4→Fin L,∑ r:Fin 4→Fin M,f (aliasMomentum M (aliasMomentum L p l) r) := by
  calc
    _ = ∑ u:(Fin 4→Fin L)×(Fin 4→Fin M),f (aliasMomentum (M*L) p (adjacentAliasEquiv L M u)) :=
      ((adjacentAliasEquiv L M).sum_comp (fun u=>f (aliasMomentum (M*L) p u))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [←actualAdjacentAlias L M hL hM p]

theorem centeredBoxRatio_periodic_nat (L:ℕ)(ho:Odd L)(q:ℝ)(r:ℕ):
    centeredBoxRatio L (q+2*Real.pi*r)=centeredBoxRatio L q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show q+2*Real.pi*(r+1:ℕ)=(q+2*Real.pi*r)+2*Real.pi by push_cast; ring,
      centeredBoxRatio_periodic L ho,ih]

theorem actualFilter_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)(q:Momentum):
    historyFilter ratio order s N q =
      centeredBox (ratio s) (fun μ => (historyWidth ratio (s+1) N:ℝ)*q μ)^order s *
        historyFilter ratio order (s+1) N q := by
  unfold historyFilter
  rw [Finset.prod_eq_prod_Ico_succ_bot hs]

theorem actualWidth_step (ratio:ℕ→ℕ)(s N:ℕ)(hs:s<N):
    historyWidth ratio s N=historyWidth ratio (s+1) N*ratio s := by
  unfold historyWidth
  rw [Finset.prod_eq_prod_Ico_succ_bot hs,mul_comm]

theorem actualFilter_nested (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))
    (p:Momentum)(l:Fin 4→Fin (ratio s))
    (r:Fin 4→Fin (historyWidth ratio (s+1) N)):
    historyFilter ratio order s N
        (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) =
      centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s *
        historyFilter ratio order (s+1) N
          (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) := by
  rw [actualFilter_step ratio order s N hs]
  congr 2
  unfold centeredBox
  apply Finset.prod_congr rfl
  intro μ _
  have hM:(historyWidth ratio (s+1) N:ℝ)≠0:=by
    exact_mod_cast (historyWidth_pos ratio (s+1) N hr).ne'
  dsimp only
  rw [show (historyWidth ratio (s+1) N:ℝ) *
      aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r μ =
        aliasMomentum (ratio s) p l μ + 2*Real.pi*(r μ).val by
      unfold aliasMomentum
      field_simp, centeredBoxRatio_periodic_nat _ ho]

end OriginalActualFlatGraph





#print axioms OriginalActualFlatGraph.actualAdjacentAlias
#print axioms OriginalActualFlatGraph.actualAliasSumNest
#print axioms OriginalActualFlatGraph.centeredBoxRatio_periodic_nat
#print axioms OriginalActualFlatGraph.actualFilter_step
#print axioms OriginalActualFlatGraph.actualWidth_step
#print axioms OriginalActualFlatGraph.actualFilter_nested
