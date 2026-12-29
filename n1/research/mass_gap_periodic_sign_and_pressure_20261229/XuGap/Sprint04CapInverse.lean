import XuGap.Sprint04PairedComparison

/-! Existence of the true charged transition for a fixed four-line test.
The input rank is the complex occupied rank on the same lattice.
Only detection on its plus-null subspace is needed for invertibility. -/
noncomputable section
open scoped InnerProduct
open ContinuousLinearMap
namespace XuGap.Sprint04
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {V G : Op E}

theorem build_transition (hV : V * V = V) (hG : G * G = G)
    (hdim : Module.finrank ℂ (LinearMap.range V.toLinearMap) =
      Module.finrank ℂ (LinearMap.range G.toLinearMap))
    (hinj : ∀ x, V x = x → G x = 0 → x = 0) :
    ∃! D : Op E, Transition V G D := by
  let L := LinearMap.range V.toLinearMap
  let R := LinearMap.range G.toLinearMap
  let f : L →ₗ[ℂ] R := G.toLinearMap.rangeRestrict.comp L.subtype
  have fixed (x : L) : V x = x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := hx
    change (V * V) y = V y
    rw [hV]
  have hf : Function.Injective f := by
    intro x y h
    have e : G x = G y := congrArg (fun r : R => (r : E)) h
    exact Subtype.ext (sub_eq_zero.mp (hinj (x - y)
      (by rw [map_sub, fixed, fixed]) (by rw [map_sub, e, sub_self])))
  let e := LinearMap.linearEquivOfInjective f hf hdim
  let D : Op E := (L.subtype.comp
    (e.symm.toLinearMap.comp G.toLinearMap.rangeRestrict)).toContinuousLinearMap
  have eval (x : E) : D x = (e.symm (G.toLinearMap.rangeRestrict x) : E) := rfl
  have hD : Transition V G D := by
    constructor
    · ext x
      exact fixed (e.symm (G.toLinearMap.rangeRestrict x))
    · ext x
      let w : L := ⟨V x, x, rfl⟩
      exact congrArg (fun r : L => (r : E)) (e.symm_apply_apply w)
    · ext x
      exact congrArg (fun r : R => (r : E)) (e.apply_symm_apply (G.toLinearMap.rangeRestrict x))
    · ext x
      rw [mul_apply, eval, eval]
      have eq : G.toLinearMap.rangeRestrict (G x) = G.toLinearMap.rangeRestrict x := by
        apply Subtype.ext
        change (G * G) x = G x
        rw [hG]
      rw [eq]
  refine ⟨D, hD, fun A hA => ?_⟩
  calc
    A = A * D := by
      calc
        _ = A * (G * D) := by rw [hD.reads, hA.factors]
        _ = _ := by rw [← mul_assoc, hA.factors]
    _ = D := by
      calc
        _ = A * V * D := by rw [mul_assoc, hD.range]
        _ = _ := by rw [hA.fixes, hD.range]

variable [CompleteSpace E] {n : ℕ} (b : OrthonormalBasis (Slot n) ℂ E)
  (s : Finset (Line n))

omit [FiniteDimensional ℂ E] in
theorem capped_idem : capped b s * capped b s = capped b s := by
  have hp : (plus b)† = plus b := mask_self b _
  have hg : (capped b s)† = capped b s := by rw [capped, map_add, hp, mask_self]
  have hpg : plus b * capped b s = plus b := cap_nested b _
  have hgp := congrArg (fun A : Op E => A†) hpg
  change (plus b * capped b s)† = (plus b)† at hgp
  rw [show (plus b * capped b s)† = (capped b s)† * (plus b)† from adjoint_comp _ _,
    hg, hp] at hgp
  have hd : mask b (detector (partners s)) = capped b s - plus b := by
    rw [capped, add_sub_cancel_left]
  have hm := mask_idem b (detector (partners s))
  rw [hd, sub_mul, mul_sub, mul_sub, hgp, hpg, show plus b * plus b = plus b
    from mask_idem b _, sub_self, sub_zero] at hm
  exact sub_left_inj.mp hm

theorem cap_inverse (hs : s.card = 4) (hV : V * V = V)
    (hrank : Module.finrank ℂ (LinearMap.range V.toLinearMap) = 6 * n ^ 4 + 8)
    {B : ℝ} (hdet : ∀ z, V z = z → plus b z = 0 → ‖z‖ ≤ B * ‖capped b s z‖) :
    ∃! D : Op E, Transition V (capped b s) D := by
  have hi := capped_idem b s
  have ht : Transition (capped b s) (capped b s) (capped b s) := ⟨hi, hi, hi, hi⟩
  have hp : Transition (plus b) (plus b) (plus b) := by
    have h : plus b * plus b = plus b := mask_idem b _
    exact ⟨h, h, h, h⟩
  have hdim := (occupied_ranks b _ (partners_count _ hs) hp ht).2
  refine build_transition hV hi (hrank.trans hdim.symm) (fun x hx hz => ?_)
  have hpx : plus b x = 0 := by
    have nest : plus b * capped b s = plus b := cap_nested b _
    rw [← nest, mul_apply, hz, map_zero]
  have h := hdet x hx hpx
  rw [hz, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- Construct the charged covariance before applying the pressure theorem.
There is no preselected answer for the charged linear system. -/
theorem matched_from_rank {W C : Op E} {c t B d : ℝ}
    (hn : 0 < n) (hs : s.card = 4)
    (h : Transition W (plus b) C)
    (hW : W† = W) (hV : V† = V) (hi : V * V = V)
    (hrank : Module.finrank ℂ (LinearMap.range V.toLinearMap) = 6 * n ^ 4 + 8)
    (hC : Columns b C c)
    (horb : ∀ i, ∃ S : Finset (Slot n), S.card = n ^ 4 ∧
      ∀ j ∈ S, ‖(C†) (b j)‖ = ‖(C†) (b i)‖)
    (hcost : 0 ≤ c ∧ 0 ≤ t ∧ 0 ≤ B)
    (hfloor : ∀ u, ‖W (plus b u)‖ ≤ t * ‖V (plus b u)‖)
    (hdet : ∀ z, V z = z → plus b z = 0 → ‖z‖ ≤ B * ‖capped b s z‖)
    (hloc : LocalDefect b (V - W) d) :
    ∃! D : Op E, Matched b s W C V D c t B d := by
  obtain ⟨D, k, unique⟩ := cap_inverse b s hs hi hrank hdet
  exact ⟨D, ⟨hn, hs, h, k, hW, hV, hC, horb, hcost, hfloor, hdet, hloc⟩,
    fun D' hD' => unique D' hD'.charged⟩

end XuGap.Sprint04

#print axioms XuGap.Sprint04.build_transition
#print axioms XuGap.Sprint04.capped_idem
#print axioms XuGap.Sprint04.cap_inverse
#print axioms XuGap.Sprint04.matched_from_rank
