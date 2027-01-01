import ChargeLimit.ForestOrder

/-! Actual two-link data, plaquettes and the relative group action at all periods. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
abbrev Links (N : ℕ+) (G : Type) := Lattice N × Fin 4 → G

variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

def gauge (t : Lattice N → G) (U : Links N G) : Links N G :=
  fun e => t e.1 * U e * (t (e.1+unitStep e.2))⁻¹

def Anchored (t : Paper.Lattice (N*2) → G) := ∀ x : Lattice N, t (fineSite x) = 1

def Fixed (U : Links (N*2) G) :=
  ∀ (x : Lattice N) (b : Bit) (i : Fin 4), Branch b i → U (node x b,i) = 1

def pair (U : Links N G) (y : Lattice N) (i : Fin 4) :=
  U (y,i) * U (y+unitStep i,i)

def coarse (U : Links (N*2) G) : Links N G :=
  fun e => pair U (fineSite e.1) e.2

def loop (U : Links N G) (y : Lattice N) (i j : Fin 4) :=
  U (y,i) * U (y+unitStep i,j) * (U (y,j) * U (y+unitStep j,i))⁻¹

lemma gauge_mul (t s : Lattice N → G) (U : Links N G) :
    gauge t (gauge s U) = gauge (t*s) U := by
  funext ⟨y,i⟩
  simp only [gauge,Pi.mul_apply]
  group

lemma gauge_one (U : Links N G) : gauge 1 U = U := by
  funext e
  simp [gauge]

theorem loop_gauge (t : Lattice N → G) (U : Links N G) (y : Lattice N) (i j : Fin 4) :
    loop (gauge t U) y i j = t y * loop U y i j * (t y)⁻¹ := by
  simp only [loop,gauge]
  rw [add_right_comm y (unitStep i) (unitStep j)]
  group

theorem pair_gauge (t : Lattice N → G) (U : Links N G) (y : Lattice N) (i : Fin 4) :
    pair (gauge t U) y i = t y * pair U y i * (t (y + unitStep i + unitStep i))⁻¹ := by
  simp only [pair,gauge]
  group

theorem Anchored.keep (h : Anchored t) (U : Links (N*2) G) :
    coarse (gauge t U) = coarse U := by
  funext ⟨x,i⟩
  simp only [coarse,pair_gauge,← site_twice,h x,h (x+unitStep i),one_mul,inv_one,mul_one]

lemma Anchored.mul (h : Anchored t) (k : Anchored s) : Anchored (t*s) := by
  intro x
  rw [Pi.mul_apply,h,k,one_mul]

lemma Anchored.inv (h : Anchored t) : Anchored t⁻¹ := by
  intro x
  rw [Pi.inv_apply,h,inv_one]

end ChargeLimit.Forest
