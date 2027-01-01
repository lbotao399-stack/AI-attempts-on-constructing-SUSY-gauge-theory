import AxialCurrent.Data

/-! Reflection of just the dotted supercurrent equation. Based on the last calculation in LatticeDag.Split.Charges.Half. The trace and the law of the axial current are not inputs. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

theorem mirrored (hf : Fields T) (inj : FieldInjective T) (m : MirrorT T)
    (h : TwoT T) (ss : ∀ V, T.star (T.star V) = V)
    (par_J : ∀ μ α, T.par (T.J μ α) = -T.J μ α) (par_star : ∀ V, T.par (T.star V) = T.star (T.par V))
    (sv : ∀ α V, T.star (T.δ α V) = T.δb α (T.star (T.par V))) (α μ α') :
    T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' •
      (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) := by
  have pp : ∀ V, T.par (T.par V) = V := Xi.par_par
  have svb (α V) : T.star (T.δb α V) = T.δ α (T.star (T.par V)) := by
    have := congrArg T.star (sv α (T.star (T.par V)))
    rw [ss, par_star, ss, pp, ← par_star] at this
    rw [← this, par_star]
  have e := congrArg T.star (h.δbJ α μ α')
  rw [svb, par_J, map_neg, m.J, neg_neg, map_smul] at e
  have e := congrArg (fun V => sg μ • V) e
  simp only [smul_smul, sg_sq, one_smul] at e
  change T.δ α (T.Jb μ α') = (T.a : ℂ) • ∑ ν, tm ν α α' • (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)
  rw [e, LinearMap.map_smulₛₗ, Complex.conj_ofReal, smul_comm]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [LinearMap.map_smulₛₗ, map_add, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, m.Θ, star_C1 hf inj m, star_C3 hf inj m, tm_conj]
  simp only [map_div₀, map_one, Complex.conj_ofNat]
  have q : sg μ * (sg ν * tm ν α α' * (sg μ * sg ν)) = tm ν α α' := by
    linear_combination tm ν α α' * (sg ν * sg ν) * sg_sq μ + tm ν α α' * sg_sq ν
  simp only [smul_add, smul_sub, smul_neg, smul_smul]
  rw [show sg μ * (sg ν * tm ν α α' * (1 / 2 * (sg μ * sg ν))) = tm ν α α' * (1 / 2) by linear_combination (1 / 2 : ℂ) * q,
    show sg μ * (sg ν * tm ν α α' * (1 / 4 * (sg μ * sg ν))) = tm ν α α' * (1 / 4) by linear_combination (1 / 4 : ℂ) * q, q, sub_eq_add_neg]

end AxialCurrent

#print axioms AxialCurrent.mirrored
