import ChargeLimit.FastMVT
import ChargeLimit.FastRate
import ChargeLimit.FastCellError
import ChargeLimit.FastMissing

/-! Arbitrary order in the lattice spacing and an independently
specified order in the inverse physical period. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

theorem high_order {T : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (hK : Controls (degree k+j) m f K) (hT : 0 ≤ T)
    (ht : Tail N a j f (R+2*m) T) :
    ‖offset N a f u - ∫ x, f x‖ ≤ factor k j m R * (a^m+T) * K * mass k := by
  induction m generalizing R K f u with
  | zero =>
    have hR := (norm_nonneg u).trans hu
    have h := initial N ha ha' hu hK
    have hk := hK.nonneg
    have hm := mass_nonneg k
    rw [factor,pow_zero]
    refine h.trans ?_
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  | succ m ih =>
    have hR := (norm_nonneg u).trans hu
    have hk := hK.nonneg
    have hm := mass_nonneg k
    let C := factor k j m (R+2) * (a^m+T) * K * mass k
    have hc : 0 ≤ C := by
      have := factor_nonneg k j m (R:=R+2) (by positivity)
      unfold C
      positivity
    have hd (y : Points k) (hy : ‖y‖ ≤ R+2) (v : Points k) :
        ‖offset N a (slope f v) y‖ ≤ C * ‖v‖ := by
      have hs : Tail N a j (slope f v) (R+2+2*m) T := by
        refine (ht.slope v).mono ?_
        push_cast
        linarith
      have he := ih hy (hK.slope v) hs
      rw [slope_integral,sub_zero] at he
      exact he.trans_eq (by unfold C; ring)
    have he := mesh_le ha (scan_distance hc ha ha' hu hd)
    have hv := missing ha ha' hu hK hT (ht.mono (le_add_of_nonneg_right (by positivity)))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add he hv).trans (rate_step k j m hR ha ha' hT hk hm))

end ChargeLimit.Cubes
