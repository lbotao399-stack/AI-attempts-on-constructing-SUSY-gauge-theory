import Su2Exchange.FixedMean

/-! The exact derivative of radial projection at a unit vector and its uniform quadratic error. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def tangentLink (a : SU2) (v : Four) : Four :=
  v - (@inner ℝ Four _ (asFour a) v) • asFour a

theorem radial_difference (a : SU2) (x : Four) :
    ‖asFour (direction x) - asFour a‖ ≤ 2 * ‖x-asFour a‖ := by
  have hd := abs_norm_sub_norm_le x (asFour a)
  rw [asFour_norm] at hd
  have hx : x - asFour (direction x) = (‖x‖ - 1) • asFour (direction x) := by
    rw [sub_smul,one_smul,direction_vector]
  apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
  rw [norm_sub_rev _ x,hx,norm_smul,Real.norm_eq_abs,asFour_norm,mul_one]
  linarith

theorem scalar_error (a : SU2) (v : Four) :
    |@inner ℝ Four _ (asFour a) v - (‖asFour a+v‖-1)| ≤ ‖v‖^2 / 2 := by
  have hs := norm_add_sq_real (asFour a) v
  have hd := abs_norm_sub_norm_le (asFour a + v) (asFour a)
  rw [asFour_norm] at hs
  rw [asFour_norm,add_sub_cancel_left] at hd
  have hq := sq_le_sq.mpr (hd.trans (le_abs_self ‖v‖))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (‖asFour a+v‖-1)]

theorem radial_error (a : SU2) (v : Four) :
    ‖asFour (direction (asFour a + v)) - asFour a - tangentLink a v‖ ≤ 5/2 * ‖v‖^2 := by
  let x := asFour a + v
  let y := asFour (direction x)
  let r := ‖x‖-1
  let d : ℝ := @inner ℝ Four _ (asFour a) v
  have hr : |r| ≤ ‖v‖ := by
    simpa only [asFour_norm,add_sub_cancel_left] using abs_norm_sub_norm_le (asFour a + v) (asFour a)
  have hy : ‖asFour a - y‖ ≤ 2 * ‖v‖ := by
    rw [norm_sub_rev]
    simpa only [add_sub_cancel_left] using radial_difference a (asFour a + v)
  have hi : r • y = asFour a + v - y := by
    dsimp only [r,y]
    rw [sub_smul,direction_vector,one_smul]
  have he : y - asFour a - tangentLink a v = (d-r) • asFour a + r • (asFour a-y) := by
    rw [sub_smul,smul_sub,hi]
    unfold tangentLink d
    abel
  change ‖y-asFour a-tangentLink a v‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,asFour_norm,mul_one]
  exact (add_le_add (scalar_error a v) (mul_le_mul hr hy (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)

theorem link_error (a : SU2) {v : Four} (hv : ‖v‖ ≤ 1/2) :
    ‖fundamental (chartLink a (asFour a + v)) - fundamental a - pack (tangentLink a v)‖ ≤
      5/2 * ‖v‖^2 := by
  rw [chartLink,projection_same (by simpa only [add_sub_cancel_left] using hv),
    ← asFour_matrix,← asFour_matrix a]
  have he (x y : Four) : pack x - pack y = pack (x-y) := (toMatrix.map_sub _ _).symm
  rw [he,he,pack_norm]
  exact radial_error a v

end XuGap.Su2Construction.Exchange
end

/-! Uniform expansion at arbitrary unitary base links, with all product terms retained. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


/-- First-order expansion for a product of k unitary links. The last
bound tracks the quadratic error including all noncommuting cross terms. -/
structure Expansion (u v : SU2) (A : Mat2) (k r : ℝ) : Prop where
  linear : ‖A‖ ≤ 2*k*r
  actual : chordTwo v u ≤ 2*k*r
  rest : ‖fundamental v - fundamental u - A‖ ≤ (2*k^2+k/2)*r^2

variable {a b c e : SU2} {A B : Mat2} {k l r : ℝ}

theorem tangent_norm (u : SU2) (v : Four) : ‖tangentLink u v‖ ≤ 2*‖v‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,asFour_norm,mul_one]
  have hp := abs_real_inner_le_norm (asFour u) v
  rw [asFour_norm,one_mul] at hp
  linarith

theorem expand_link (u : SU2) {v : Four} (hv : ‖v‖ ≤ r) (hr : r ≤ 1/2) :
    Expansion u (chartLink u (asFour u + v)) (pack (tangentLink u v)) 1 r where
  linear := by rw [pack_norm,mul_one]; exact (tangent_norm u v).trans (by linarith)
  actual := by
    have h : ‖asFour u + v - asFour u‖ ≤ 1/2 := by rw [add_sub_cancel_left]; exact hv.trans hr
    rw [chordTwo,chartLink,projection_same h,← asFour_matrix,← asFour_matrix u,dist_pack]
    simpa only [add_sub_cancel_left,mul_one] using
      (radial_difference u (asFour u+v)).trans (mul_le_mul_of_nonneg_left
        (show ‖asFour u+v-asFour u‖ ≤ r by simpa using hv) (by norm_num))
  rest := (link_error _ (hv.trans hr)).trans
    (mul_le_mul (by norm_num) (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by norm_num))

theorem expand_constant (u : SU2) (hr : 0 ≤ r) : Expansion u u 0 1 r := by
  constructor <;> simp only [chordTwo,sub_self,norm_zero] <;> positivity

theorem expand_reverse (h : Expansion a b A k r) : Expansion a⁻¹ b⁻¹ (star A) k r where
  linear := by rw [norm_star]; exact h.linear
  actual := by rw [chord_inverse]; exact h.actual
  rest := by rw [fund_inv,fund_inv,← star_sub,← star_sub,norm_star]; exact h.rest

theorem expand_product (h : Expansion a b A k r) (h' : Expansion c e B l r) :
    Expansion (a*c) (b*e) (A*fundamental c + fundamental a*B) (k+l) r where
  linear := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    rw [fund_norm_one,fund_norm_one,mul_one,one_mul]
    exact (add_le_add h.linear h'.linear).trans_eq (by ring)
  actual := (chord_mul _ _ _ _).trans ((add_le_add h.actual h'.actual).trans_eq (by ring))
  rest := by
    have he : fundamental (b*e) - fundamental (a*c) - (A*fundamental c + fundamental a*B) =
        (fundamental b - fundamental a - A)*fundamental c +
        fundamental a*(fundamental e - fundamental c - B) +
        (fundamental b - fundamental a)*(fundamental e - fundamental c) := by
      simp only [fund_mul,Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _)).trans
    rw [fund_norm_one,fund_norm_one,mul_one,one_mul]
    have hp := mul_le_mul h.actual h'.actual (norm_nonneg _) ((norm_nonneg _).trans h.actual)
    exact (add_le_add (add_le_add h.rest h'.rest) hp).trans_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! The first variation on all links and each of the four ordered factors of every actual plaquette. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def centeredField (V : Config n) (v : Remaining n → Four) :=
  chartField V (fun l => asFour (baseFree V l) + v l)

def tangentAt (V : Config n) (v : Remaining n → Four) (e : Link (n*3)) : Mat2 :=
  ∑ l : Remaining n, if l.val.val = e then pack (tangentLink (baseFree V l) (v l)) else 0

omit [NeZero n] in
theorem tangent_entry (V : Config n) (v : Remaining n → Four) (e : Remaining n) :
    tangentAt V v e.val.val = pack (tangentLink (baseFree V e) (v e)) := by
  unfold tangentAt
  rw [sum_eq_single e,if_pos rfl]
  · intro l _ hl
    exact if_neg (fun h => hl (Subtype.ext (Subtype.ext h)))
  · exact fun h => (h (mem_univ e)).elim

omit [NeZero n] in
theorem fine_expansion (V : Config n) (v : Remaining n → Four) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/2) (e : Link (n*3)) (hv : ∀ l : Remaining n, l.val.val = e → ‖v l‖ ≤ r) :
    Expansion (baseLink V e) (slice V (centeredField V v) e) (tangentAt V v e) 1 r := by
  by_cases ht : ∃ l : Remaining n, l.val.val = e
  · obtain ⟨l,rfl⟩ := ht
    rw [slice_entry,tangent_entry]
    exact expand_link (baseFree V l) (hv l rfl) hr'
  have he : tangentAt V v e = 0 := sum_eq_zero fun l _ => if_neg (fun h => ht ⟨l,h⟩)
  rw [same_link V _ (baseFree V) e (fun l h => (ht ⟨l,h⟩).elim),base_field,he]
  exact expand_constant _ hr

def derivativeFace (U : Config n) (A : Link n → Mat2) (x : Site n) (μ ν : Fin 4) :=
  ((A (x,μ)*fundamental (U (advance x μ,ν)) + fundamental (U (x,μ))*A (advance x μ,ν)) *
      fundamental (U (advance x ν,μ))⁻¹ +
    fundamental (U (x,μ)*U (advance x μ,ν)) * star (A (advance x ν,μ))) *
    fundamental (U (x,ν))⁻¹ +
    fundamental (U (x,μ)*U (advance x μ,ν)*(U (advance x ν,μ))⁻¹) * star (A (x,ν))

theorem expansion_face {U W : Config n} {A : Link n → Mat2} {r : ℝ}
    (x : Site n) (μ ν : Fin 4)
    (h : ∀ e ∈ perimeter x μ ν, Expansion (U e) (W e) (A e) 1 r) :
    Expansion (plaquetteGroup U x μ ν) (plaquetteGroup W x μ ν)
      (derivativeFace U A x μ ν) 4 r := by
  rw [show (4:ℝ) = 1+1+1+1 by norm_num]
  exact expand_product (expand_product
    (expand_product (h (x,μ) (by simp [perimeter])) (h (advance x μ,ν) (by simp [perimeter])))
    (expand_reverse (h (advance x ν,μ) (by simp [perimeter]))))
    (expand_reverse (h (x,ν) (by simp [perimeter])))

theorem physical_face (V : Config n) (v : Remaining n → Four) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/2) (x : Site (n*3)) (μ ν : Fin 4)
    (hv : ∀ l : Remaining n, l.val.val ∈ perimeter x μ ν → ‖v l‖ ≤ r) :
    Expansion (plaquetteGroup (baseLink V) x μ ν)
      (plaquetteGroup (slice V (centeredField V v)) x μ ν)
      (derivativeFace (baseLink V) (tangentAt V v) x μ ν) 4 r :=
  expansion_face x μ ν (fun e he => fine_expansion V v hr hr' e
    (fun l hl => hv l (hl.symm ▸ he)))

end XuGap.Su2Construction.Exchange
end

/-! A genuine real linear map for each face. The uniform error is cubic at zero curvature and retains the curvature cost elsewhere. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def linearFace (V : Config n) (x : Site (n*3)) (μ ν : Fin 4)
    (v : Remaining n → Four) :=
  derivativeFace (baseLink V) (tangentAt V v) x μ ν

theorem tangent_add (a : SU2) (v w : Four) :
    tangentLink a (v+w) = tangentLink a v + tangentLink a w := by
  unfold tangentLink
  rw [inner_add_right,add_smul]
  abel

theorem tangent_scale (a : SU2) (v : Four) (t : ℝ) :
    tangentLink a (t • v) = t • tangentLink a v := by
  unfold tangentLink
  rw [inner_smul_right,smul_sub,smul_smul]

omit [NeZero n] in
theorem at_add (V : Config n) (v w : Remaining n → Four) (e : Link (n*3)) :
    tangentAt V (v+w) e = tangentAt V v e + tangentAt V w e := by
  simp only [tangentAt,← sum_add_distrib,Pi.add_apply,tangent_add]
  apply sum_congr rfl
  intro i _
  split_ifs
  · exact toMatrix.map_add _ _
  simp

omit [NeZero n] in
theorem at_scale (V : Config n) (v : Remaining n → Four) (t : ℝ) (e : Link (n*3)) :
    tangentAt V (t • v) e = t • tangentAt V v e := by
  simp only [tangentAt,smul_sum,Pi.smul_apply,tangent_scale]
  apply sum_congr rfl
  intro i _
  split_ifs
  · exact toMatrix.map_smul _ _
  simp

def faceLinear (V : Config n) (x : Site (n*3)) (μ ν : Fin 4) :
    (Remaining n → Four) →ₗ[ℝ] Mat2 where
  toFun := linearFace V x μ ν
  map_add' := by
    intro v w
    simp only [linearFace,derivativeFace,at_add,Matrix.add_mul,Matrix.mul_add,star_add]
    abel
  map_smul' := by
    intro t v
    simp only [linearFace,derivativeFace,at_scale,Matrix.smul_mul,Matrix.mul_smul,
      star_smul,star_trivial,← smul_add,RingHom.id_apply]

theorem energy_remainder {a b : SU2} {A : Mat2} {r : ℝ} (h : Expansion a b A 4 r) :
    |2 * ‖1 - fundamental b‖^2 - 2 * ‖1 - fundamental a - A‖^2| ≤
      (136 * ‖1 - fundamental a‖ + 1088*r)*r^2 := by
  let X := 1 - fundamental b
  let Y := 1 - fundamental a - A
  have hq : |‖X‖-‖Y‖| ≤ 34*r^2 := by
    have he : X - Y = -(fundamental b - fundamental a - A) := by
      unfold X Y
      abel
    apply (abs_norm_sub_norm_le X Y).trans
    rw [he,norm_neg]
    exact h.rest.trans_eq (by ring)
  have hb : ‖X‖ ≤ ‖1 - fundamental a‖ + 8*r := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (fundamental a) _).trans
    rw [norm_sub_rev (fundamental a)]
    apply add_le_add_left
    exact h.actual.trans_eq (by ring)
  have ha : ‖Y‖ ≤ ‖1 - fundamental a‖ + 8*r :=
    (norm_sub_le _ _).trans (add_le_add_left (h.linear.trans_eq (show 2 * (4:ℝ) * r = 8*r by ring)) _)
  change |2*‖X‖^2 - 2*‖Y‖^2| ≤ _
  rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add hb ha) hq (abs_nonneg _) ((add_nonneg (norm_nonneg X) (norm_nonneg Y)).trans (add_le_add hb ha))) (by norm_num : (0:ℝ)≤2))
  exact le_of_eq (by ring)

theorem physical_energy (V : Config n) (v : Remaining n → Four) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/2) (x : Site (n*3)) {μ ν : Fin 4} (hlt : μ < ν)
    (hv : ∀ l : Remaining n, l.val.val ∈ perimeter x μ ν → ‖v l‖ ≤ r) :
    |actionAt (slice V (centeredField V v)) x μ ν -
        2 * ‖1 - plaquette (baseLink V) x μ ν - faceLinear V x μ ν v‖^2| ≤
      (136 * faceSize (baseLink V) x μ ν + 1088*r)*r^2 := by
  have h := energy_remainder (physical_face V v hr hr' x μ ν hv)
  rw [plaquette_group_matrix,plaquette_group_matrix] at h
  rw [actionAt_eq _ _ hlt]
  exact h

end XuGap.Su2Construction.Exchange
end
