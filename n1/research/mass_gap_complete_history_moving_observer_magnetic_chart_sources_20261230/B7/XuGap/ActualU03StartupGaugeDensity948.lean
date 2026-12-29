import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Fin

/-! Literal U01/U02 gaugeDensity and original Startup(1) gauge
normalization, on the SAME original fundamental SU2 plaquettes and
Haar collar, no Wilson-only replacement. All six unoriented
plaquettes per actual four-dimensional equal-sided site. -/
noncomputable section
namespace XuGap.ActualU03StartupGaugeDensity948
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01

def startupScalar (β:ℝ):ℝ:=Real.exp β*collar (1:Mat2)
def startupGauge {n:ℕ}[NeZero n](β:ℝ)(U:Config n):ℝ:=
  ∏ x:Site n,∏ μ:Fin 4,∏ ν:Fin 4,
    if μ<ν then plaquetteWeight β (plaquette U x μ ν)/startupScalar β else 1

private theorem plaquette_power (s:ℝ):
    (∏ μ:Fin 4,∏ ν:Fin 4,if μ<ν then s else 1)=s^6:=by
  simp only [Fin.prod_univ_four,
    if_neg (show ¬ (0:Fin 4)<0 by decide),
    if_pos (show (0:Fin 4)<1 by decide),
    if_pos (show (0:Fin 4)<2 by decide),
    if_pos (show (0:Fin 4)<3 by decide),
    if_neg (show ¬ (1:Fin 4)<0 by decide),
    if_neg (show ¬ (1:Fin 4)<1 by decide),
    if_pos (show (1:Fin 4)<2 by decide),
    if_pos (show (1:Fin 4)<3 by decide),
    if_neg (show ¬ (2:Fin 4)<0 by decide),
    if_neg (show ¬ (2:Fin 4)<1 by decide),
    if_neg (show ¬ (2:Fin 4)<2 by decide),
    if_pos (show (2:Fin 4)<3 by decide),
    if_neg (show ¬ (3:Fin 4)<0 by decide),
    if_neg (show ¬ (3:Fin 4)<1 by decide),
    if_neg (show ¬ (3:Fin 4)<2 by decide),
    if_neg (show ¬ (3:Fin 4)<3 by decide),mul_one,one_mul]
  ring

theorem literal_startup_gauge {n:ℕ}[NeZero n](β:ℝ)(U:Config n)
    (hc:startupScalar β≠0):
    gaugeDensity β U=(startupScalar β)^(6*n^4)*startupGauge β U:=by
  unfold gaugeDensity startupGauge
  have h:∀ x:Site n,∀ μ ν:Fin 4,
    (if μ<ν then plaquetteWeight β (plaquette U x μ ν) else 1)=
    (if μ<ν then startupScalar β else 1)*
    (if μ<ν then plaquetteWeight β (plaquette U x μ ν)/startupScalar β else 1):=by
    intro x μ ν
    by_cases hp:μ<ν
    · simp only [if_pos hp]
      field_simp [hc]
    · simp [hp]
  simp_rw [h,Finset.prod_mul_distrib,plaquette_power]
  simp only [Finset.prod_const,Finset.card_univ,Site,Fintype.card_prod,Fintype.card_fin]
  rw [←pow_mul]
  congr 2
  ring

theorem literal_startup_zero {n:ℕ}[NeZero n](β:ℝ)(U:Config n)
    (hc:startupScalar β≠0)(h:gaugeDensity β U=0):startupGauge β U=0:=by
  rw [literal_startup_gauge β U hc] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)

end XuGap.ActualU03StartupGaugeDensity948
end
#print axioms XuGap.ActualU03StartupGaugeDensity948.literal_startup_gauge
#print axioms XuGap.ActualU03StartupGaugeDensity948.literal_startup_zero
