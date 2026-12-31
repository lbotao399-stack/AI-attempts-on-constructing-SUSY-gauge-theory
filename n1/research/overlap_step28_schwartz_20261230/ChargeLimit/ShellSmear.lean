import ChargeLimit.ShellSample
import ChargeLimit.ShellResponse

/-! Joint tests at any marked slot. Smearing retains the exponential
reserve without a count of lattice sites, uniformly on bounded test sets. -/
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

def entry (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (α : Fin 4) (r : Fin (k+1))
    (w : Fin (k+1) → Lattice N) :=
  read β κ (product (ext Z l (rest r w)) (response u v e β hc (w r) α))

def smear (N : ℕ+) (a : ℝ) (u v : ℂ) (e : Option Bool) (β : ℝ) (hc : IsCutoff κ)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (α : Fin 4) (r : Fin (k+1))
    (g : Points (k+1) → ℂ) :=
  Cubes.sum (N:=N) a fun w => g (sample a w) * entry u v e β hc Z l α r w

theorem smear_bound (u v : ℂ) (β : ℝ) (hc : IsCutoff κ) (hp : Permitted N κ e)
    (α : Fin 4) (r : Fin (k+1)) (ha : 0 < a) (ha' : a ≤ 1) (hr : 4*R < (N:ℝ)*a)
    (ho : K ⊆ chamber (k+1)) (hb : ∀ x ∈ K, ∀ i, |x i 3| ≤ R)
    (hd : 0 < δ) (hg : SpaceGap K δ)
    {g : 𝓢(Points (k+1),ℂ)} {C : ℝ}
    (hs : tsupport g ⊆ K) (ht : Controls (degree (k+1)) 0 g C) :
    ‖smear N a u v e β hc Z l α r g‖ ≤
      (3 ^ degree (k+1) * C * Cubes.mass (k+1)) *
        (amount u v N β κ Z l α * Tail.ray (radius a δ)) := by
  have hn := mul_nonneg (amount_nonneg u v N β hc Z l α) (Tail.ray_pos (radius a δ)).le
  refine (Ultraviolet.localized ha ha' hn ht ?_).trans_eq (by ring)
  intro w hw
  have h : sample a w ∈ K := hs (subset_tsupport g hw)
  exact (bound (Z:=Z) (l:=l) u v e β hc hp (distinct_rest ho h r)
    (far ha hr hb hg h r) (radius_pos ha hd) α).bound

end ChargeLimit.Separated
