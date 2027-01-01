import TargetShortDistance.Basis
import TargetShortDistance.GramLimit

/-! The two physical readings are computed at each good cutoff before taking any limits. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {s : Scales}

def means (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (a : Running s) (p n : ℕ) : Array2 :=
  raw2 G j a n (pack s n (hi p)) (pack s n (lo p))

def doubles (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (a : Running s) (p k n : ℕ) : Array4 :=
  raw4 o G j a n (gap s 2 k n) (pack s n (hi p)) (pack s n (lo p))

theorem mean_eq (h : Away G) (a : Running s) (j : (Field → ℂ) →ₗ[ℂ] V)
    (p n : ℕ) (e : a.β n ≠ 0 ∧ (a.C n).det ≠ 0) :
    value G (physical j s p n) = contraction (a.coeff n) (means G j a p n) := by
  let f := pack s n (hi p)
  let g := pack s n (lo p)
  have lay : Layout (2 * s.r n) ![f,g] :=
    Layout.two (pack_sep s n (pair_sep p)) ((hi_bound p).pack s n) ((lo_bound p).pack s n)
  have hm := expand_pair (smear h lay) (a.coeff n) (normalized a j n false)
    (normalized a j n true)
  rw [recover_left a e j,recover_right a e j,← balanced] at hm
  exact hm

theorem double_eq (h : Away G) (o : Ops V) (a : Running s)
    (j : (Field → ℂ) →ₗ[ℂ] V) (p k n : ℕ) (e : a.β n ≠ 0 ∧ (a.C n).det ≠ 0) :
    value G (echo o s 2 (physical j s p) k n) =
      both (a.coeff n) (doubles o G j a p k n) := by
  have hD := echo_order (o := o) (physical_slab j s p n) (gap_gt s 2 k n)
  rw [physical,full,echo_pair] at hD
  obtain ⟨R,lay⟩ := of_order hD
  have hm := expand_cross o (smear h lay) (a.coeff n) (normalized a j n false)
    (normalized a j n true)
  rw [recover_left a e j,recover_right a e j,← balanced_cross] at hm
  rw [echo,physical,full,echo_pair]
  exact hm

end
end TargetReconstruction.ShortTest
