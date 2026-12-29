import XuGap.Sprint04FermionSlots

/-! Relative floor and excess detection give the charged input columns
without using a norm of the global inverse of either compression. -/
noncomputable section
open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace XuGap.Sprint04
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {W P C V G D : Op E}

theorem Transition.contract (k : Transition V G D) (hG : G† = G) (x : E) :
    ‖G x‖ ≤ ‖x‖ := by
  have hid : G * G = G := by
    calc
      _ = G * D * G := by rw [k.reads]
      _ = _ := by rw [mul_assoc, k.factors, k.reads]
  have h : ‖G† * G‖ = ‖G‖ * ‖G‖ := norm_adjoint_comp_self _
  rw [hG, hid] at h
  have hl : ‖G‖ ≤ 1 := by nlinarith
  exact (G.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- Match plus coordinates between the two oblique solutions. -/
theorem compare_plus (h : Transition W P C) (k : Transition V G D)
    (hP : P† = P) (hV : V† = V) (hW : W† = W) (hPG : P * G = P)
    (x u : E) :
    ⟪D x, V (P u)⟫_ℂ = ⟪C x, W (P u)⟫_ℂ := by
  have hd : P * D = P := by
    calc
      _ = P * G * D := by rw [hPG]
      _ = _ := by rw [mul_assoc, k.reads, hPG]
  calc
    _ = ⟪P (V (D x)), u⟫_ℂ := by
      rw [← adjoint_inner_right P, hP, ← adjoint_inner_right V, hV]
    _ = ⟪P (W (C x)), u⟫_ℂ := by
      rw [← mul_apply V D, ← mul_apply W C, k.range, h.range,
        ← mul_apply P D, ← mul_apply P C, hd, h.reads]
    _ = _ := by rw [← adjoint_inner_right P, hP, ← adjoint_inner_right W, hW]

variable [Fintype ι] (b : OrthonormalBasis ι ℂ E)

/-- t = γ⁻¹ᐟ² for the relative compression floor. The detector inequality
is required only on the excess space ran(V) ∩ ker(P). -/
theorem columns_from_floor [FiniteDimensional ℂ E]
    (h : Transition W P C) (k : Transition V G D)
    (hP : P† = P) (hV : V† = V) (hW : W† = W) (hG : G† = G)
    (hPG : P * G = P) {c t B : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hC : Columns b C c)
    (hfloor : ∀ u, ‖W (P u)‖ ≤ t * ‖V (P u)‖)
    (hdet : ∀ z, V z = z → P z = 0 → ‖z‖ ≤ B * ‖G z‖) :
    Columns b D (c * t + B * (1 + c * t)) := by
  intro i
  let x := b i
  let L := LinearMap.range (V * P).toLinearMap
  let y : E := L.orthogonalProjection (D x)
  let z := D x - y
  have hy : y ∈ L := (L.orthogonalProjection (D x)).property
  obtain ⟨u, hu⟩ := hy
  change V (P u) = y at hu
  have orth (w : E) (hw : w ∈ L) : ⟪z, w⟫_ℂ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero (K := L) _ _ hw
  have hv : V z = z := by
    have hvv : V * V = V := by
      calc
        _ = V * (D * V) := by rw [k.fixes]
        _ = _ := by rw [← mul_assoc, k.range, k.fixes]
    change V (D x - y) = D x - y
    rw [map_sub, ← mul_apply V D, k.range, ← hu, ← mul_apply V V, hvv]
  have hp : P z = 0 := by
    apply ext_inner_right ℂ
    intro w
    rw [inner_zero_left, ← hv, ← adjoint_inner_right P, hP,
      ← adjoint_inner_right V, hV]
    exact orth _ ⟨w, rfl⟩
  have hybound : ‖y‖ ≤ c * t := by
    have he : ⟪D x, y⟫_ℂ = ⟪y, y⟫_ℂ := by
      have hz := orth y ⟨u, hu⟩
      unfold z at hz
      rw [inner_sub_left, sub_eq_zero] at hz
      exact hz
    have hs : ‖y‖ ^ 2 ≤ c * t * ‖y‖ := by
      calc
        _ = ‖⟪y, y⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
        _ = ‖⟪C x, W (P u)⟫_ℂ‖ := by
          rw [← he, ← hu, compare_plus h k hP hV hW hPG]
        _ ≤ ‖C x‖ * ‖W (P u)‖ := norm_inner_le_norm _ _
        _ ≤ c * (t * ‖V (P u)‖) := mul_le_mul (hC i) (hfloor u) (norm_nonneg _) hc
        _ = _ := by rw [hu, mul_assoc]
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]
      exact mul_nonneg hc ht
    exact le_of_mul_le_mul_right (by simpa only [sq] using hs) (lt_of_le_of_ne
      (norm_nonneg _) (Ne.symm hy0))
  have hzbound : ‖z‖ ≤ B * (1 + c * t) := by
    refine (hdet z hv hp).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [show z = D x - y from rfl, map_sub, ← mul_apply G D, k.reads, ← map_sub]
    exact (k.contract hG _).trans ((norm_sub_le _ _).trans
      (add_le_add (b.norm_eq_one i).le hybound))
  change ‖D x‖ ≤ _
  calc
    _ = ‖y + z‖ := by rw [show z = D x - y from rfl, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hybound hzbound)

/-- One row at each of N sites has the same norm, as for a fixed internal
slot under signed translations. This argument needs no Fourier derivatives. -/
theorem rows_of_orbits {c : ℝ} {N : ℕ} (hN : 0 < N)
    (hcard : Fintype.card ι = 12 * N) (hc : 0 ≤ c)
    (hC : Columns b C c)
    (orbit : ∀ i, ∃ S : Finset ι, S.card = N ∧
      ∀ j ∈ S, ‖(C†) (b j)‖ = ‖(C†) (b i)‖) :
    Columns b (C†) (Real.sqrt 12 * c) := by
  intro i
  obtain ⟨S, hS, horb⟩ := orbit i
  have hh (A : Op E) : (hs b A)^2 = ∑ j, ‖A (b j)‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ _j ∈ S, ‖(C†) (b i)‖^2 := by simp [hS]
    _ = ∑ j ∈ S, ‖(C†) (b j)‖^2 :=
      Finset.sum_congr rfl fun j hj => by rw [horb j hj]
    _ ≤ ∑ j, ‖(C†) (b j)‖^2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ j, ‖C (b j)‖^2 := by rw [← hh, ← hh, hs_adjoint]
    _ ≤ ∑ _j : ι, c^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hC j) 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      simp [hcard]
      ring

end XuGap.Sprint04

#print axioms XuGap.Sprint04.Transition.contract
#print axioms XuGap.Sprint04.compare_plus
#print axioms XuGap.Sprint04.columns_from_floor
#print axioms XuGap.Sprint04.rows_of_orbits
