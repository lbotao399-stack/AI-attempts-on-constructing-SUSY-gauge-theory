import VcEnd

/-!
# The second moment as a translated local polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι}

variable {A D : Module.End ℂ T.U.smooth}

theorem second (d : IsAdj A D) (v : T.U.smooth) (x : E4) :
    (⟪(v : T.H),(shifted T (D*A) x v : T.H)⟫_ℂ).re =
      ‖(shifted T A x v : T.H)‖ ^ 2 := by
  let u := T.U.move (-x) v
  change (⟪(v : T.H),T.U.trans x (D (A u) : T.H)⟫_ℂ).re =
    ‖T.U.trans x (A u : T.H)‖ ^ 2
  rw [Move.inner_trans,LinearIsometryEquiv.norm_map]
  change (⟪(u : T.H),(D (A u) : T.H)⟫_ℂ).re = _
  rw [d.symm,← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]

theorem defect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : ι → H} {u : H} {b : ℝ}
    (m : Tendsto (fun i => ‖f i‖ ^ 2) F (𝓝 b))
    (r : Tendsto (fun i => ⟪u,f i⟫_ℂ) F (𝓝 ⟪u,u⟫_ℂ)) :
    Tendsto (fun i => ‖f i-u‖ ^ 2) F (𝓝 (b-‖u‖ ^ 2)) := by
  have t := Complex.continuous_re.continuousAt.tendsto.comp r
  change Tendsto (fun i => (⟪u,f i⟫_ℂ).re) F (𝓝 (⟪u,u⟫_ℂ).re) at t
  have w : (⟪u,u⟫_ℂ).re = ‖u‖ ^ 2 := by rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
  rw [w] at t
  have z := (tendsto_const_nhds (x := ‖u‖ ^ 2)).sub (t.const_mul 2)
  have q := z.add m
  rw [show ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 + b = b - ‖u‖ ^ 2 by ring] at q
  refine q.congr (fun i => ?_)
  rw [norm_sub_rev,@norm_sub_sq ℂ,RCLike.re_eq_complex_re]

#print axioms SectorLimit.second
#print axioms SectorLimit.defect
end SectorLimit
