import SectorGap.Limits
import SectorGap.PointGram
import SectorGap.Running
import LatticeGap.Checks.Excited

/-!
# Mixed point tests for running

Only the functions of the original labels enter. There is no
quantification over theories, sectors, continuations or energy measures.
The four positions are the entries of LatticeGap.LogRunning.
-/

noncomputable section
open scoped Topology InnerProductSpace
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes

namespace SectorGap.Point

def mesh (r s : ℝ) : Fin 4 → ℝ := ![r,r,r,s]
def start (r : ℝ) : Fin 4 → ℝ := ![0,r,0,r]
def finish (r s : ℝ) : Fin 4 → ℝ := ![2*r,2*r,r+s,r+s]

def tag (d : ℝ) : Fin 6 → ℂ := ![Real.log (1 / d),Real.log (1 / d),1,1,1,1]
def weight (d : ℝ) (a b : Fin 6) := (d : ℂ)^6 * tag d a * tag d b

def pair (V : Fin 6 → Label) (i : Index) := ![V i.2.1,V i.2.2]
def coefficient (i : Index) (r s : ℝ) := weight (mesh r s i.1) i.2.1 i.2.2

def locations (i : Index) (r s : ℝ) := axis (start r i.1) (finish r s i.1)
def doubled (i : Index) (r s : ℝ) (t : ℕ) :=
  mirror (start r i.1) (finish r s i.1) (((t : ℝ) + 1) * mesh r s i.1)

def first (G : Profiles.Table) (V : Fin 6 → Label) (i : Index) (r s : ℝ) :=
  coefficient i r s * G 2 (locations i r s) (pair V i)

def second (G : Profiles.Table) (o : Label → Label) (V : Fin 6 → Label) (i : Index) (r s : ℝ) (t : ℕ) :=
  ‖coefficient i r s‖^2 * (G 4 (doubled i r s t) (twice o (pair V i))).re

def target (L : Six) (i : Index) := values L i.1 i.2.1 i.2.2

/-- A single real expression of normalized two- and four-point values.
The last term bounds the square of the sector two-point value.
Only the mixed expression has to be estimated. -/
def term (G : Profiles.Table) (o : Label → Label) (V : Fin 6 → Label) (L : Six)
    (r s : ℝ) (t : ℕ) (i : Index) : ℝ :=
  ‖target L i‖ ^ 2 - 2 * ⟪target L i, first G V i r s⟫_ℝ + second G o V i r s t

def price (G : Profiles.Table) (o : Label → Label) (V : Fin 6 → Label) (L : Six)
    (r s : ℝ) (t : ℕ) : ℝ :=
  ∑ i, term G o V L r s t i

/-- The two scales and the common normalization of all six fields. -/
structure Scales where
  V : Fin 6 → Label
  dim : ∀ i, V i ∈ Label.dim 6
  r : ℕ → ℝ
  s : ℕ → ℝ
  small_r : ∀ n, 0 < r n ∧ r n < 1
  small_s : ∀ n, 0 < s n ∧ s n < 1
  shrink : Tendsto r atTop (𝓝 0)
  smaller : Tendsto s atTop (𝓝 0)
  ratio : Tendsto (fun n => Real.log (1 / r n) / Real.log (1 / s n)) atTop (𝓝 (1 / 2))
  L : Six
  det : L.det ≠ 0
  block : ∀ b, twoFour b * L = L * twoFour b

/-- The reflection height need only be chosen once for all 144 entries
at each pair of scales. No rate or upper bound on it is used. -/
structure Tests (G : Profiles.Table) (o : Label → Label) extends Scales where
  t : ℕ → ℕ
  bound : ∀ q, price G o V L (r q) (s q) (t q) ≤ Profiles.width q

theorem later_time {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : Fin 4) :
    start r k < finish r s k := by
  fin_cases k <;> simp [start,finish] <;> linarith

theorem time_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (k : Fin 4) (t : ℕ) :
    0 < ((t : ℝ) + 1) * mesh r s k := by
  apply mul_pos (by positivity)
  fin_cases k <;> simp [mesh,hr,hs]

theorem tag_bound {d : ℝ} (p : 0 < d) (h : d < 1) (a : Fin 6) :
    ‖tag d a‖ ≤ 1 / d := by
  have h1 : 1 ≤ 1 / d := (le_div_iff₀ p).mpr (by linarith)
  have l : |Real.log (1 / d)| ≤ 1 / d := by
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / d)]
  have u : ‖(Real.log (1 / d) : ℂ)‖ ≤ 1 / d := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact l
  have v : ‖(1 : ℂ)‖ ≤ 1 / d := by rw [norm_one]; exact h1
  fin_cases a <;> first | exact u | exact v

theorem weight_bound {d : ℝ} (p : 0 < d) (h : d < 1) (a b : Fin 6) :
    ‖weight d a b‖ ≤ d^4 := by
  rw [weight,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  calc
    _ ≤ d ^ 6 * (1 / d) * (1 / d) := by
      gcongr
      · exact tag_bound p h a
      · exact tag_bound p h b
    _ = d ^ 4 := by field_simp; ring

variable (w : Scales)

theorem Scales.vanish (i : Index) :
    Tendsto (fun n => coefficient i (w.r n) (w.s n)) atTop (𝓝 0) := by
  let d := fun n => mesh (w.r n) (w.s n) i.1
  have p (n) : 0 < d n ∧ d n < 1 := by
    rcases i with ⟨k,a,b⟩
    fin_cases k <;> simp [d,mesh,w.small_r n,w.small_s n]
  have h : Tendsto d atTop (𝓝 0) := by
    rcases i with ⟨k,a,b⟩
    fin_cases k <;> first | exact w.shrink | exact w.smaller
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => d n ^ 4) atTop (𝓝 0) by simpa using h.pow 4)
    (fun _ => norm_nonneg _) (fun n => weight_bound (p n).1 (p n).2 _ _)

theorem entry (H : TwoKernels) (i : Index) (r s : ℝ) :
    readings H r s i.1 i.2.1 i.2.2 =
      coefficient i r s * H i.2.1 i.2.2 (euclid (locations i r s)) := by
  rcases i with ⟨k,a,b⟩
  fin_cases k <;>
    simp [readings,normalized,logFactor,twoFour,Matrix.mul_diagonal,Matrix.diagonal_mul,
      coefficient,mesh,weight,tag,locations,axis,start,finish] <;> ring

end SectorGap.Point

#print axioms SectorGap.Point.weight_bound
#print axioms SectorGap.Point.Scales.vanish
#print axioms SectorGap.Point.entry
