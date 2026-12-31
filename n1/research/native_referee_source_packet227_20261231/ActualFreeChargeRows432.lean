import ActualFreeCliffordRows432

/-! The free anticommutator in the literal old spin frame.
All equations are exact coefficient identities before invoking field
equations; the residual coefficient matrices were computed and
checked over Q(i) from the explicitly listed gamma matrices. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

def plusSpin (a : Fin 2) : Fin 4 := ⟨a.val,by omega⟩
def minusSpin (b : Fin 2) : Fin 4 := ⟨b.val+2,by omega⟩

def oldT (μ : Fin 4) (a b : Fin 2) : ℂ :=
  (gammaSpin μ * (-chargeSpin)) (plusSpin a) (minusSpin b)

/-- Actual normalized c1=2, c2=−4 from PhysicalCharges Lemma1,
κ=κ′=1/π², and literal old C. -/
def qX (q β : Fin 4) (p : Fin 6) : ℂ :=
  if q.val / 2 = β.val / 2 then
    2 * (gammaSpin (planeFirst p) * gammaSpin (planeSecond p) *
      (-chargeSpin)) q β
  else 0

def qF (q : Fin 4) (p : Fin 6) (μ β : Fin 4) : ℂ :=
  (-4:ℂ) * ((if μ=planeFirst p then gammaSpin (planeSecond p) q β else 0) -
    (if μ=planeSecond p then gammaSpin (planeFirst p) q β else 0))

def curvAnti (a b : Fin 2) (p : Fin 6) (d : CurvDerivative) : ℂ :=
  ∑ μ : Fin 4, ∑ r : Fin 6, ∑ β : Fin 4,
    (qF (plusSpin a) p μ β * qX (minusSpin b) β r +
      qF (minusSpin b) p μ β * qX (plusSpin a) β r) * d μ r

def spinAnti (a b : Fin 2) (β : Fin 4) (d : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ∑ μ : Fin 4, ∑ r : Fin 6, ∑ γ : Fin 4,
    (qX (plusSpin a) β r * qF (minusSpin b) r μ γ +
      qX (minusSpin b) β r * qF (plusSpin a) r μ γ) * d μ γ

def diracRows (d : Fin 4 → Fin 4 → ℂ) (β : Fin 4) : ℂ :=
  ∑ μ : Fin 4, ∑ γ : Fin 4, gammaSpin μ β γ * d μ γ

def curvResidual : Fin 2 → Fin 2 → Fin 6 → Fin 4 → ℂ :=
  ![![![![0,0,0,0],![-16,0,0,0],![0,-16,0,0],![(16 * Complex.I),0,0,0],![0,(16 * Complex.I),0,0],![0,0,(16 * Complex.I),16]],![![(-16 * Complex.I),16,0,0],![0,0,16,0],![0,0,(16 * Complex.I),0],![0,0,0,16],![0,0,0,(16 * Complex.I)],![0,0,0,0]]],![![![(-16 * Complex.I),-16,0,0],![0,0,-16,0],![0,0,(16 * Complex.I),0],![0,0,0,-16],![0,0,0,(16 * Complex.I)],![0,0,0,0]],![![0,0,0,0],![-16,0,0,0],![0,-16,0,0],![(-16 * Complex.I),0,0,0],![0,(-16 * Complex.I),0,0],![0,0,(-16 * Complex.I),16]]]]

def spinResidual : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ :=
  ![![![![0,0,0,0],![0,0,8,0],![0,0,0,0],![-8,0,0,0]],![![0,0,0,0],![0,0,0,8],![8,0,0,0],![0,0,0,0]]],![![![0,0,-8,0],![0,0,0,0],![0,0,0,0],![0,-8,0,0]],![![0,0,0,-8],![0,0,0,0],![0,8,0,0],![0,0,0,0]]]]

/-- Exact factorization of the curvature anticommutator error
through the four Bianchi equations only. -/
theorem curvAnti_factor (a b : Fin 2) (p : Fin 6) (d : CurvDerivative) :
    curvAnti a b p d - 16 * (∑ μ, oldT μ a b * d μ p) =
      ∑ t, curvResidual a b p t * bianchiRows d t := by
  fin_cases a <;> fin_cases b <;> fin_cases p <;>
    norm_num [curvAnti,oldT,qX,qF,plusSpin,minusSpin,
      planeFirst,planeSecond,bianchiRows,curvResidual,
      gammaSpin,chargeSpin_literal,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.I_sq] <;> ring

/-- Exact factorization of the spinor anticommutator error through
the four Dirac rows, all chirality assignments retained. -/
theorem spinAnti_factor (a b : Fin 2) (β : Fin 4) (d : Fin 4 → Fin 4 → ℂ) :
    spinAnti a b β d - 16 * (∑ μ, oldT μ a b * d μ β) =
      ∑ t, spinResidual a b β t * diracRows d t := by
  fin_cases a <;> fin_cases b <;> fin_cases β <;>
    norm_num [spinAnti,oldT,qX,qF,plusSpin,minusSpin,
      planeFirst,planeSecond,diracRows,spinResidual,
      gammaSpin,chargeSpin_literal,Matrix.mul_apply,Fin.sum_univ_succ,
      Complex.I_sq] <;> ring

theorem literal_free_anticommutator_curv (a b : Fin 2) (p : Fin 6)
    (d : CurvDerivative) (h : ∀ t, bianchiRows d t = 0) :
    curvAnti a b p d = 16 * (∑ μ, oldT μ a b * d μ p) :=
  sub_eq_zero.mp (by rw [curvAnti_factor]; simp [h])

theorem literal_free_anticommutator_spin (a b : Fin 2) (β : Fin 4)
    (d : Fin 4 → Fin 4 → ℂ) (h : ∀ t, diracRows d t = 0) :
    spinAnti a b β d = 16 * (∑ μ, oldT μ a b * d μ β) :=
  sub_eq_zero.mp (by rw [spinAnti_factor]; simp [h])

end
end ChargeCalibration

#print axioms ChargeCalibration.curvAnti_factor
#print axioms ChargeCalibration.spinAnti_factor
#print axioms ChargeCalibration.literal_free_anticommutator_curv
#print axioms ChargeCalibration.literal_free_anticommutator_spin
