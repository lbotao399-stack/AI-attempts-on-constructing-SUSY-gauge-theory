import ChargeLimit.SectorAction
import ChargeLimit.SectorFourier

/-! The finite Fourier projections are linear maps on literal
observables. Function values are needed only on a finite interval
of integers. The size parameter here bounds absolute charge. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}

def projector (N : ℕ+) (k : ℕ) (j : ℤ) : Contact.Map N :=
  (count k:ℂ)⁻¹ • ∑ n ∈ Finset.range (count k),
    phase (angle (count k) n) (-j) • action N (angle (count k) n)

def calculus (N : ℕ+) (k : ℕ) (f : ℂ → ℂ) : Contact.Map N :=
  ∑ j ∈ Finset.Icc (-(2*(k:ℤ))) (2*(k:ℤ)), f j • projector N k j

lemma action_charged {A : Grassmann N} {q : ℤ} (ha : Homogeneous q A) (t : ℝ) :
    action N t (average N A) = phase t q • average N A := by
  rw [act,← wick_one,wick_left,ha t,map_smul]

lemma projector_charged {A : Grassmann N} {j q : ℤ} (ha : Homogeneous q A)
    (hj : |j| ≤ 2*(k:ℤ)) (hq : |q| ≤ 2*(k:ℤ)) :
    projector N k j (average N A) = pick j q • average N A := by
  simp only [projector,LinearMap.smul_apply,LinearMap.sum_apply,action_charged ha,
    smul_smul,← Finset.sum_smul]
  rw [orthogonal hj hq,pick]
  by_cases h : q=j
  · rw [h,if_pos rfl,if_pos rfl,inv_mul_cancel₀ (count_ne k)]
  simp [h]

lemma calculus_charged {A : Grassmann N} {q : ℤ} (ha : Homogeneous q A)
    (hq : |q| ≤ 2*(k:ℤ)) (f : ℂ → ℂ) :
    calculus N k f (average N A) = f q • average N A := by
  simp only [calculus,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_Icc.mpr (abs_le.mp hq))]
  · rw [projector_charged ha hq hq,pick,if_pos rfl,one_smul]
  intro j hj hn
  rw [projector_charged ha (abs_le.mpr (Finset.mem_Icc.mp hj)) hq]
  simp [pick,Ne.symm hn]

end ChargeLimit.Sector
