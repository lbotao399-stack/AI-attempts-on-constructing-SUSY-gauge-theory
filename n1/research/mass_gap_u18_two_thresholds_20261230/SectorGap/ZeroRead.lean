import SectorGap.ZeroCosts

/-!
# Real cells from the zero product and the unsubtracted P/A ratio

Only a difference of the ratios is taken. Both factors of the zero
product remain. The two physical bare couplings are read directly on
the original path. No derivative or analytic continuation of a quotient
at a zero is part of this test.
-/

noncomputable section
open Filter LatticeGap LatticeDag.Energy
namespace SectorGap.ZeroGrid.Listing
open EnergyGrid FromMoments

variable {fam : CouplingFamily} {d : Drive fam} (L : Listing d)

def rawRatio (f : CouplingFamily) (i N : ℕ) (x : ℝ) :=
  ratio ((f.tr x).size i N) ((f.tr x).β i N)

def sizeA (i N : ℕ) (x : ℝ) := ‖L.product i N x‖
def sizeP (i N : ℕ) (x : ℝ) := L.sizeA i N x * rawRatio fam i N x

def read (i N k : ℕ) : Reading :=
  let x := node fam.lo fam.hi N k
  let y := node fam.lo fam.hi N (k+1)
  ⟨x,L.sizeA i N x,L.sizeP i N x,-(3 / (4 * Real.pi^2)) *
    ((L.sizeA i N x * L.sizeA i N y * (rawRatio fam i N y - rawRatio fam i N x)) /
      ((fam.tr y).β i N - (fam.tr x).β i N)) / vol fam i⟩

variable {x : ℝ}

theorem ordinary_real (hx : x ∈ fam.I) (i N : ℕ) :
    EnergyGrid.a L.scalar.disk i N x = L.sizeA i N x := by
  have e : ‖L.scalar.disk.F i N x‖ = L.sizeA i N x :=
    (L.assemble i N).actual d.pos (inside L.scalar.disk hx)
  rw [L.scalar.disk.F_eq i N x hx,Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (ZA_eq fam x i N).1).le] at e
  exact (a_eq L.scalar.disk hx i N).trans e

theorem magnetic_real (hx : x ∈ fam.I) (i N : ℕ) :
    p L.scalar.disk i N x = L.sizeP i N x := by
  rw [sizeP,← L.ordinary_real hx,rawRatio,ratio_eq L.scalar.disk hx,
    mul_div_cancel₀ _ (a_pos L.scalar.disk hx i N).ne']

theorem secant (V A B r s u v x y : ℝ) (h : x < y) :
    EnergyGrid.cross V A (A*r) ((B-A)/(y-x)) ((B*s-A*r)/(y-x)) ((v-u)/(y-x)) =
      -(3 / (4 * Real.pi^2)) * (A * B * (s-r) / (v-u)) / V := by
  by_cases e : v-u = 0
  · simp [EnergyGrid.cross,e]
  unfold EnergyGrid.cross
  congr 2
  have p := (sub_pos.mpr h).ne'
  field_simp
  <;> ring

theorem read_eq (i N k : ℕ) (h : k ≤ N) :
    sample L.scalar.disk i N k = L.read i N k := by
  let x := node fam.lo fam.hi N k
  let y := node fam.lo fam.hi N (k+1)
  obtain ⟨a₀,hxy,b₀⟩ := cell fam.lt h
  have hx : x ∈ fam.I := ⟨a₀,hxy.le.trans b₀⟩
  have hy : y ∈ fam.I := ⟨a₀.trans hxy.le,b₀⟩
  have eb (z : ℝ) (hz : z ∈ fam.I) : (L.scalar.disk.b i N z).re = (fam.tr z).β i N := by
    rw [L.scalar.disk.b_eq i N z hz,Complex.ofReal_re]
  have ea (z : ℝ) (hz : z ∈ fam.I) :
      (L.scalar.disk.F i N z).re = L.sizeA i N z := L.ordinary_real hz i N
  have ep (z : ℝ) (hz : z ∈ fam.I) :
      (L.scalar.disk.FP i N z).re = L.sizeP i N z := L.magnetic_real hz i N
  simp only [sample,read,EnergyGrid.a,p,chord]
  rw [ea x hx,ea y hy,ep x hx,ep y hy,eb x hx,eb y hy]
  simp only [sizeP]
  rw [secant _ _ _ _ _ _ _ _ _ hxy]
  rfl

theorem statistic (i : ℕ) (F : Reading → ℝ) :
    VanishesAbove (fun N k => F (L.read i N k)) ↔
      VanishesAbove (fun N k => F (sample L.scalar.disk i N k)) := by
  constructor
  · intro t b hb
    filter_upwards [t b hb] with N h k hk
    rw [L.read_eq _ _ _ hk]
    exact h k hk
  · intro t b hb
    filter_upwards [t b hb] with N h k hk
    rw [← L.read_eq _ _ _ hk]
    exact h k hk

end SectorGap.ZeroGrid.Listing

#print axioms SectorGap.ZeroGrid.Listing.ordinary_real
#print axioms SectorGap.ZeroGrid.Listing.magnetic_real
#print axioms SectorGap.ZeroGrid.Listing.secant
#print axioms SectorGap.ZeroGrid.Listing.read_eq
#print axioms SectorGap.ZeroGrid.Listing.statistic
