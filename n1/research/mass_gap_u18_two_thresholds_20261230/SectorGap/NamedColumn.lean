import SectorGap.CellWords
import LatticeSymm.Independent
import LatticeSymm.Names

/-!
# Reading the two current coefficients from one label

Use precisely the unbarred S,T basis of the quarter turns and the
reflected basis of the named list. One spin and direction suffice to
test the calibration, even modulo the free equations.
-/

noncomputable section
open LatticeGap LatticeDag LatticeDag.NameList ChargeCalibration LatticeSymm
namespace SectorGap.FiniteCell

def basis (j : Fin 2) (μ : Fin 4) (i : Fin 2) : Label :=
  ![currentS (μ - 1) (upper i), currentT (μ - 1) (upper i)] j

def barred (j : Fin 2) (μ : Fin 4) (i : Fin 2) : Label :=
  -(Action.sg μ • ρ (basis j μ i))

def adjoint (J : Fin 4 → Fin 2 → Label) (μ : Fin 4) (i : Fin 2) :=
  -(Action.sg μ • ρ (J μ i))

theorem sum_current (v : Fin 2 → ℂ) (μ : Fin 4) (i : Fin 2) :
    (∑ j, v j • basis j μ i) = current (v 0) (v 1) μ i := by
  rw [Fin.sum_univ_two]
  rfl

theorem sum_reflected (v : Fin 2 → ℂ) (μ : Fin 4) (i : Fin 2) :
    (∑ j, star (v j) • barred j μ i) = adjoint (current (v 0) (v 1)) μ i := by
  unfold adjoint
  rw [← sum_current,map_sum,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [barred,smul_neg,smul_comm,LinearMap.map_smulₛₗ]
  rfl

variable {tr : Trajectory} {X : FluxTest.Box tr} {p : Frame} {w : Direction}
    {s t : ℂ}

/-- No rescaling of the basis or change in the time-reflection sign. -/
def explicit (h : X.U = current s t) (k : X.Ub = adjoint X.U)
    (e : s = column p w 0 ∧ t = column p w 1) :
    Currents X p w where
  unbarred := basis
  barred := barred
  same μ i := by rw [sum_current,h,e.1,e.2]
  dual μ i := by rw [sum_reflected,k,h,e.1,e.2]

theorem one_read (h : X.U = current s t) (μ : Fin 4) (i : Fin 2) :
    X.U μ i - ∑ j, column p w j • basis j μ i ∈ freeNull ↔
      s = column p w 0 ∧ t = column p w 1 := by
  rw [h,sum_current,current_unique]

theorem identify (h : X.U = current s t) (k : X.Ub = adjoint X.U)
    (μ : Fin 4) (i : Fin 2) :
    (∃ C : Currents X p w, C.unbarred = basis ∧ C.barred = barred) ↔
      X.U μ i - ∑ j, column p w j • basis j μ i ∈ freeNull := by
  constructor
  · rintro ⟨C,e,_⟩
    rw [← e,C.same,sub_self]
    exact zero_mem _
  intro q
  exact ⟨explicit h k ((one_read h μ i).mp q),rfl,rfl⟩

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.sum_current
#print axioms SectorGap.FiniteCell.sum_reflected
#print axioms SectorGap.FiniteCell.one_read
#print axioms SectorGap.FiniteCell.identify
