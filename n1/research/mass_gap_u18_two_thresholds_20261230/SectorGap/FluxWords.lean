import SectorGap.FluxFilter
import LatticeDag.Ordered.Bridge
import LatticeDag.Energy.Family

/-!
# The measurements used for the sign

All expectations are massless. The charge is read from the connected
two-point function. The reflection test uses the ordered words with
their specified scalar subtractions. No change of prescription is made.
-/

noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap LatticeDag BoundsSplit

namespace SectorGap.FluxTest
variable {tr : Trajectory}

/-- The labels and test functions are fixed across cutoffs. The two
diagonal spin entries both have time matrix coefficient one. -/
structure Box (tr : Trajectory) where
  D : Notes tr
  U : Fin 4 → Fin 2 → Label
  Ub : Fin 4 → Fin 2 → Label
  h : GoT.Test
  g : GoT.Test
  compact : HasCompactSupport g
  unit : (∫ x, g x) = 1
  around : Energy.Plateau h g

def Box.entry (X : Box tr) (i N : ℕ) (α : Fin 2) (ν : Fin 4) : ℂ :=
  X.D.R.corr i N ![X.Ub ν α, X.U 0 α] ![LatticeGap.Xi.partialT ν X.h, X.g]

def Box.charge (X : Box tr) (i N : ℕ) : ℝ :=
  - (∑ α, ∑ ν, X.entry i N α ν).re / 2

/-- The two polarizations use the same three smearings. Each is
expanded in a finite list of allowed one-letter words. A letter can
be reused in different sums only with the corresponding test. -/
structure Panel (X : Box tr) (i : ℕ) where
  m : ℕ
  f : Fin 3 → GoT.Test
  V : Fin 2 → Fin m → Label
  test : Fin 2 → Fin m → GoT.Test
  z : Fin 2 → Fin 3 → Fin m → ℂ
  tied : ∀ α j, ∑ u, z α j u • V α u = X.U 0 α
  same : ∀ α j u, z α j u ≠ 0 → test α u = f j
  d : ℝ
  pos : 0 < d
  allowed : ∀ α u, V α u ∈ X.D.G
  inside : ∀ α u, ∀ x ∈ tsupport (test α u), ∀ μ, |x μ| ≤ tr.side i / 2 - d
  forward : ∀ α u, ∀ x ∈ tsupport (test α u), d ≤ x 0

variable {X : Box tr} {i : ℕ}

/-- Four directions and two polarizations. This uses the full
connected function, without reflection positivity on small tori. -/
theorem charge_bound {N : ℕ} {B : ℝ} (h : ∀ α ν, ‖X.entry i N α ν‖ ≤ B) :
    |X.charge i N| ≤ 4 * B := by
  have b : ‖∑ α, ∑ ν, X.entry i N α ν‖ ≤ 8 * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _α : Fin 2, ∑ _ν : Fin 4, B := by
        exact Finset.sum_le_sum fun α _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => h α ν)
      _ = _ := by simp; ring
  unfold Box.charge
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [(Complex.abs_re_le_norm _).trans b]

namespace Panel

variable (P : Panel X i)

def letter (α : Fin 2) (u : Fin P.m) : Word := [(P.V α u, P.test α u)]

def pair (N : ℕ) (α : Fin 2) (u v : Fin P.m) : ℂ :=
  Ordered.wordO X.D.R X.D.z i N (reflW X.D.θ 0 (P.letter α u) ++ P.letter α v)

def matrix (N : ℕ) : Table :=
  ∑ α : Fin 2, ∑ u : Fin P.m, ∑ v : Fin P.m,
    (fun j k => (star (P.z α j u) * P.z α k v * P.pair N α u v).re : Table)

def signed (α : Fin 2) (u : Fin P.m) : ℂ := ∑ j, (w j : ℂ) * P.z α j u

def form (N : ℕ) (α : Fin 2) : ℂ :=
  ∑ u, ∑ v, star (P.signed α u) * P.signed α v * P.pair N α u v

theorem read_sum {ι : Type} [Fintype ι] (T : ι → Table) :
    read (∑ s, T s) = ∑ s, read (T s) := by
  unfold read
  simp only [Finset.sum_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem expand (a b : Fin 3 → ℂ) (p : ℂ) :
    read (fun j k => (star (a j) * b k * p).re) =
      (star (∑ j, (w j : ℂ) * a j) * (∑ k, (w k : ℂ) * b k) * p).re := by
  rw [star_sum, Finset.sum_mul_sum]
  simp only [read, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem read_matrix (N : ℕ) : read (P.matrix N) = ∑ α, (P.form N α).re := by
  simp only [matrix, read_sum, form, signed, Complex.re_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => expand (fun j => P.z α j u) (fun k => P.z α k v) _

/-- Only two scalar tests are needed. The sign conclusion uses no
uniformity in the cutoff over moving words or couplings. -/
def Positive : Prop :=
  ∀ α, ∀ η > 0, ∀ᶠ N in atTop, -η ≤ (P.form N α).re

theorem Positive.bound (h : P.Positive) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, -ε ≤ read (P.matrix N) := by
  filter_upwards [h 0 (ε/2) (by positivity), h 1 (ε/2) (by positivity)] with N h₀ h₁
  rw [P.read_matrix, Fin.sum_univ_two]
  linarith

end Panel

/-- At the periods where B4 holds, every panel built with that
prescription is eligible. The period threshold is for this D. -/
theorem from_reflection (D : Notes tr) (h : Ordered.ReflectionPositiveO D) :
    ∀ᶠ i in atTop, ∀ X : Box tr, X.D = D → ∀ P : Panel X i, P.Positive := by
  filter_upwards [h] with i rp
  intro X eq P α η hη
  subst D
  have ok (u : Fin P.m) :
      (∀ p ∈ P.letter α u, p.1 ∈ X.D.G) ∧ Inside tr i P.d (P.letter α u) ∧
      (∀ p ∈ P.letter α u, ∀ x ∈ tsupport p.2, P.d ≤ x 0) ∧
      (P.letter α u).Pairwise (Sep P.d) := by
    simp only [Panel.letter, Inside, List.mem_singleton, forall_eq, List.pairwise_singleton]
    exact ⟨P.allowed α u, P.inside α u, P.forward α u, trivial⟩
  filter_upwards [rp 0 P.d P.pos P.m (P.letter α) ok (P.signed α) η hη] with N hN
  obtain ⟨t, ht, et⟩ := hN
  change ‖P.form N α - (t : ℂ)‖ ≤ η at et
  have e := (Complex.re_le_norm ((t : ℂ) - P.form N α))
  rw [norm_sub_rev, Complex.sub_re, Complex.ofReal_re] at e
  linarith

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.Panel.read_sum
#print axioms SectorGap.FluxTest.Panel.expand
#print axioms SectorGap.FluxTest.Panel.read_matrix
#print axioms SectorGap.FluxTest.Panel.Positive.bound
#print axioms SectorGap.FluxTest.from_reflection
#print axioms SectorGap.FluxTest.charge_bound
