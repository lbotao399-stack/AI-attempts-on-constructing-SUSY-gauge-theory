import LocalBounds.RawProduct
/-! Fixed positive separation. For N we cannot assume a frame,
since the two prescribed basis spinors need not be orthogonal
to the given separation. Use the ordered products directly. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
variable {σ : ℝ} {x₀ : ℕ → ℝ → physicalSite q z w}


theorem Compose.raw_mean_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x₀)
    (he : 0 < e) (t : ℝ) :
    Tendsto (fun j => cutAt s e (rawU q ℓ v w t j)) atTop (𝓝 (inwardU x₀ e t)) := by
  have h := raw_product_limit loc hw hu hx he
  simpa only [rawU,map_add,inwardU] using (h 4 t).add (h 5 t)

theorem Compose.raw_even_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x₀)
    (he : 0 < e) (t : ℝ) :
    Tendsto (fun j => cutAt s e (rawM q ℓ v w t j)) atTop (𝓝 (inwardM x₀ e t)) := by
  have h := raw_product_limit loc hw hu hx he
  have lin {E : Type} [AddCommGroup E] [Module ℂ E] (L : E →ₗ[ℂ] Op H) (a b c d : E) (f : ℝ) :
      f • (L a - L b + (L c + L d)) = L ((f:ℂ) • (a - b + (c + d))) := by
    rw [map_smul,map_add,map_add,map_sub,Complex.coe_smul]
  refine ((((h 0 t).sub (h 1 t)).add ((h 2 t).add (h 3 t))).const_smul
    (halfDistance (-t))).congr fun j => ?_
  exact lin (cutAt s e) (rawProduct q ℓ v w 0 t j) (rawProduct q ℓ v w 1 t j)
    (rawProduct q ℓ v w 2 t j) (rawProduct q ℓ v w 3 t j) _

theorem Compose.basis_ordered_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (he : 0 < e)
    (i : Fin 8) (hr : 0 < σ) :
    ∃ X, Tendsto (fun j => cutAt s e
      (orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) w σ j))
      atTop (𝓝 X) := by
  obtain ⟨k,hk⟩ := rayFloor_small hr
  obtain ⟨d,hd⟩ := inward_order g q.positive loc hw hu ℓ
  obtain ⟨K,hK⟩ := hd k
  let W := orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) w σ
  have a : Tendsto (fun j => cutAt s e (W (k+j))) atTop
      (𝓝 (wordValue s (fun j => W (k+j)) e)) := cauchy_lim ((hK i σ hk).2 e he).1
  exact ⟨_,(tendsto_add_atTop_iff_nat k).mp (by simpa only [add_comm] using a)⟩

theorem Compose.raw_offset_limit (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) (v : ℂ) (he : 0 < e) (t : ℝ) :
    ∃ X, Tendsto (fun j => cutAt s e (rawN q ℓ v w t j)) atTop (𝓝 X) := by
  let r := Real.exp (-t)
  let B (i : Fin 8) := orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) w r
  let C (b : Bool) (j : ℕ) := siteRead g q.positive (F.point (ℓ 2)) j (sitePosition w r b)
  obtain ⟨X,hX⟩ := basis_ordered_limit (q:=q) loc hw hu ℓ he 6 (Real.exp_pos (-t))
  obtain ⟨Y,hY⟩ := basis_ordered_limit (q:=q) loc hw hu ℓ he 7 (Real.exp_pos (-t))
  have hC (b : Bool) := site_cut_limit g q.positive (F.point (ℓ 2)) he (sitePosition w r b)
  have lim := ((hX.add ((hC false).const_smul v)).sub
    (hY.add ((hC true).const_smul v))).const_smul (halfDistance (-t) : ℂ)
  refine ⟨_,lim.congr fun j => ?_⟩
  let s0 (b : Bool) := siteRead g q.positive (F.point (ℓ 0)) j (sitePosition w r b)
  have neg : coordinates (-(halfDistance (-t)) • w) = sitePosition w r true := by
    rw [neg_smul]
    rfl
  have h6 : rawProduct q ℓ v w 6 t j = B 6 j + v • C false j := by
    have alg {E : Type} [Ring E] [Algebra ℂ E] (x y : E) : x * (y + v • 1) = x*y + v • x := by
      rw [mul_add,mul_smul_comm,mul_one]
    change C false j * (siteRead g q.positive (F.point (ℓ 0)) j
      (coordinates (-(halfDistance (-t)) • w)) + v • 1) = _
    rw [neg]
    exact alg (C false j) (s0 true)
  have h7 : rawProduct q ℓ v w 7 t j = B 7 j + v • C true j := by
    have alg {E : Type} [Ring E] [Algebra ℂ E] (x y : E) : (x + v • 1) * y = x*y + v • y := by
      rw [add_mul,smul_mul_assoc,one_mul]
    change (s0 false + v • 1) * (siteRead g q.positive (F.point (ℓ 2)) j
      (coordinates (-(halfDistance (-t)) • w))) = _
    rw [neg]
    exact alg (s0 false) (C true j)
  rw [rawN,h6,h7]
  have lin {E : Type} [AddCommGroup E] [Module ℂ E] (L : E →ₗ[ℂ] Op H) (a b c d : E) (f : ℂ) :
      f • (L a + v • L b - (L c + v • L d)) = L (f • (a + v • b - (c + v • d))) := by
    rw [map_smul,map_sub,map_add,map_add,map_smul,map_smul]
  exact lin (cutAt s e) (B 6 j) (C false j) (B 7 j) (C true j) (halfDistance (-t) : ℂ)

theorem Compose.raw_offset_pair (M : PointMultiplet q.physical V τ)
    (label : Bool → V → Λ) (a one : V) (R : SU2 →* (V ≃ₗ[ℂ] V))
    (v : ℂ) (z : Z) (w : Momentum) (e t : ℝ) (j : ℕ) :
    cutAt s e (rawN q (frameLabels M label a one R v z w) v w t j) =
    offsetPair M label (label false (a - v • one)) w v z e t j := by
  rw [rawN,map_smul,Complex.coe_smul]
  rfl

#print axioms XuGap.Compose.raw_mean_limit
#print axioms XuGap.Compose.raw_even_limit
#print axioms XuGap.Compose.basis_ordered_limit
#print axioms XuGap.Compose.raw_offset_limit
#print axioms XuGap.Compose.raw_offset_pair
end XuGap
