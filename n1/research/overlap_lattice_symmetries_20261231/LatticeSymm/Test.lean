import LatticeSymm.Pair

/-! Actual smooth tests in radial gauge. The potential is linear with a
single oriented field-strength plane and the gluino is constant. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

namespace LatticeSymm

open scoped ContDiff

def potential (a b ν : Fin 4) : R4 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun _ =>
    (if ν = b then (ContinuousLinearMap.proj a : R4 →L[ℝ] ℝ) else 0) -
    (if ν = a then (ContinuousLinearMap.proj b : R4 →L[ℝ] ℝ) else 0)

theorem potential_apply (a b ν : Fin 4) (x : R4) (c : Fin 3) :
    potential a b ν x c = (if ν = b then x a else 0) - (if ν = a then x b else 0) := by
  simp only [potential, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply]
  split_ifs <;> rfl

/-- Four independent Grassmann coefficients, one for each spin component. -/
def test (a b : Fin 4) : Smooth where
  A ν := potential a b ν
  A_smooth ν := (potential a b ν).contDiff
  size := 4
  ψ k i _ c := if i = k ∧ c = 0 then 1 else 0
  ψ_smooth _ _ := contDiff_const

theorem test_free (a b : Fin 4) : (test a b).Free where
  radial x c := by
    simp only [test, potential_apply, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
    simp [mul_comm]
  maxwell ν x := by
    have slope (i j) : partialD i ((test a b).A j) =
        fun _ => potential a b j (Pi.single i 1) := by
      funext y
      change fderiv ℝ (potential a b j) y (Pi.single i 1) = _
      rw [ContinuousLinearMap.fderiv]
    simp only [slope]
    simp [partialD]
  dirac k i x := by
    simp [test, partialD]

def delta (a b : Fin 4) : ℂ := if a = b then 1 else 0

theorem test_field (a b μ ν : Fin 4) (c : Fin 3) :
    (test a b).curvature μ ν 0 c =
      2 * (delta μ a * delta ν b - delta μ b * delta ν a) := by
  let P (j : Fin 4) : R4 →L[ℝ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun d => Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj d).comp (potential a b j))
  have slope (i j) : partialD i ((test a b).pot j) 0 c =
      delta i a * delta j b - delta i b * delta j a := by
    change fderiv ℝ (P j) 0 (Pi.single i 1) c = _
    rw [ContinuousLinearMap.fderiv]
    change ((potential a b j (Pi.single i 1) c : ℝ) : ℂ) = _
    rw [potential_apply]
    simp [Pi.single_apply, delta, eq_comm, ite_mul, mul_ite, apply_ite Complex.ofReal]
  have z (j : Fin 4) : (test a b).pot j 0 = 0 := by
    funext d
    simp [Smooth.pot, test]
  rw [Smooth.curvature, Pi.add_apply, Pi.sub_apply, slope, slope, z, z,
    show cross 0 0 = 0 by ext d; fin_cases d <;> simp [cross]]
  simp only [Pi.zero_apply]
  ring

end LatticeSymm

#print axioms LatticeSymm.potential_apply
#print axioms LatticeSymm.test_free
#print axioms LatticeSymm.test_field
