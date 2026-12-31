import ChargeLimit.ShellBreaking
import ChargeLimit.ShellMeasure

/-! Exact difference on the support seen by a joint probe, once
the physical gap is larger than one spacing. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Cubes (sample degree Controls)
open Finite (MatrixZ)
open Center (product read ext)
variable {Z : MatrixZ} {l : Fin k → Paper.Field} {β : ℝ} {κ : SU2 → ℝ}
  {K : Set (Points (k+1))} {e : Option Bool} {w : Fin (k+1) → Lattice N}

open LatticeWard (Current Admissible)
variable {J : Current N} {g : 𝓢(Points (k+1),ℂ)}

def measure (a : ℝ) (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (Z : MatrixZ) (J : Current N) (α : Fin 4) (r : Fin (k+1)) (l : Fin k → Paper.Field)
    (g : Points (k+1) → ℂ) :=
  ward β a * Cubes.sum a fun w =>
    g (sample a w) * read β κ
      (product (ext Z l (rest r w)) (breaking u v e β hc J (w r) α))

theorem difference (hj : Admissible J) (hl : Local J) (u v : ℂ)
    (β : ℝ) (hc : IsCutoff κ) (hp : Permitted N κ e) (α : Fin 4) (r : Fin (k+1))
    (ha : 0 < a) (hr : 4*R < (N:ℝ)*a) (ho : K ⊆ chamber (k+1))
    (hb : ∀ x ∈ K, ∀ i, |x i 3| ≤ R) (hd : a < δ) (hg : SpaceGap K δ)
    (hs : tsupport g ⊆ K) :
    measure a u v e β hc Z J α r l g =
      ward β a * smear N a u v e β hc Z l α r g + Equation.reading u v β hc a Z J α r l g := by
  rw [measure,smear,grid ha,← mul_add,Cubes.sum,Cubes.sum,Cubes.sum,← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun w _ => ?_)
  by_cases h : g (sample a w) = 0
  · simp only [h,zero_mul,mul_zero,add_zero]
  have hw := hs (subset_tsupport g h)
  have hm : 1 < radius a δ := by rwa [radius,Nat.lt_ceil,Nat.cast_one,one_lt_div ha]
  rw [← mul_add,← mul_add,
    (comparison (Z:=Z) (l:=l) hj hl u v e β hc hp (distinct_rest ho hw r) (far ha hr hb hg hw r) hm α).2]
  rfl

end ChargeLimit.Separated
