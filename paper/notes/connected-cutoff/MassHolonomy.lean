import MassLow

/-! # A sufficient event in gauge links for the low-count criterion

A controlled return along one antiperiodic axis supplies a covariant
Poincaré estimate. The plaquette estimate is needed only on the same event.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Lat MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section

section Frame
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem gram_norm_bound (A : Op n) {c : ℝ} (hc : ‖A‖ ≤ c) :
    star A * A ≤ (c^2) • (1:Op n) := by
  refine (op_le_norm_one (IsSelfAdjoint.of_nonneg (star_mul_self_nonneg A))).trans ?_
  refine smul_le_smul_of_nonneg_right ?_ zero_le_one
  rw [CStarRing.norm_star_mul_self,←sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hc _

private theorem return_lower (A : Op n) (ha : ‖1+A‖ ≤ 1) :
    1 ≤ star (1-A) * (1-A) := by
  have h : star (1+A)*(1+A) ≤ (1:Op n) := by
    simpa only [one_pow,one_smul] using gram_norm_bound _ ha
  have hx := star_mul_self_nonneg A
  calc
    (1:Op n) ≤ 1 + star A*A + star A*A :=
      (le_add_of_nonneg_right hx).trans (le_add_of_nonneg_right hx)
    _ = star (1-A)*(1-A) + star (1+A)*(1+A) - 1 := by
      simp only [star_sub,star_add,star_one,sub_mul,mul_sub,mul_add,add_mul,one_mul,mul_one]
      abel
    _ ≤ _ := sub_le_iff_le_add.mpr (add_le_add le_rfl h)

variable [Nonempty n]

private theorem return_laplacian (W : WilsonFrame n) (i : Fin 4) (l : ℕ)
    (hl : 0 < l) (ha : ‖1 + W.T i^l‖ ≤ 1) :
    ((l:ℝ)^2)⁻¹ • (1:Op n) ≤ star (1-W.T i) * (1-W.T i) := by
  let S := ∑ j ∈ Finset.range l, W.T i ^ j
  have hs : ‖S‖ ≤ (l:ℝ) := by
    refine (norm_sum_le ..).trans ?_
    have he (j : ℕ) : ‖W.T i ^ j‖ ≤ 1 := by
      simpa only [W.shift_norm,one_pow] using norm_pow_le (W.T i) j
    simpa using Finset.sum_le_sum (s:=Finset.range l) (fun j _ => he j)
  have hb := star_left_conjugate_le_conjugate (gram_norm_bound S hs) (1 - W.T i)
  rw [←mul_assoc _ (star S),← star_mul,mul_assoc,show S*(1-W.T i) = 1 - W.T i ^ l from geom_sum_mul_neg _ _,
    Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc] at hb
  have hh := smul_le_smul_of_nonneg_left ((return_lower _ ha).trans hb)
    (show 0 ≤ ((l:ℝ)^2)⁻¹ by positivity)
  rwa [inv_smul_smul₀ (by positivity : (l:ℝ)^2 ≠ 0)] at hh

private theorem modulus_bounds (W : WilsonFrame n) (h : Safe W.H) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hg : (1-r/4) • (1:Op n) ≤ W.H^2) :
    let Y := polarity W.H * W.H
    IsSelfAdjoint Y ∧ (1-r/4) • (1:Op n) ≤ Y ∧ star Y*Y ≤ (169:ℝ) • (1:Op n) := by
  intro Y
  have hy : star Y*Y ≤ (169:ℝ) • (1:Op n) := by
    unfold Y
    rw [star_mul,h.polar_star,mul_assoc,← mul_assoc (polarity W.H),h.polar_square,one_mul]
    simpa only [show (13:ℝ)^2=169 by norm_num] using gram_norm_bound _ W.bounded
  refine ⟨?_,?_,hy⟩
  · obtain ⟨U,d,hx⟩ := spectral_exists W.H h.self
    unfold Y
    rw [hx,polarity_spectral _ _ (by rwa [←hx]),spectral_mul]
    exact spectral_adjoint ..
  · obtain ⟨U,d,hx⟩ := spectral_exists W.H h.self
    rw [hx,spectral_pow,← spectral_one U,spectral_smul,spectral_le] at hg
    unfold Y
    rw [hx,polarity_spectral _ _ (by rwa [←hx]),spectral_mul,
      ← spectral_one U,spectral_smul,spectral_le]
    intro i
    have hi := hg i
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.pow_apply] at hi
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.mul_apply,signRoles]
    split_ifs with hd <;> nlinarith only [hr,hr1,hi,hd]

private theorem frame_hermitian_part (W : WilsonFrame n) (h : Safe W.H) :
    let Y := polarity W.H * W.H
    W.overlap * Y + star (W.overlap * Y) = Y - 1 + ∑ i, W.lap i := by
  intro Y
  have hs : IsSelfAdjoint Y := by
    obtain ⟨U,d,hx⟩ := spectral_exists W.H h.self
    unfold Y
    rw [hx,polarity_spectral _ _ (by rwa [←hx]),spectral_mul]
    exact spectral_adjoint ..
  have he : W.overlap * Y = (1/2:ℝ) • (Y + W.H0) := by
    rw [WilsonFrame.overlap,Algebra.smul_mul_assoc,add_mul,one_mul]
    have h1 : polarity W.H * Y = W.H := by
      unfold Y
      rw [← mul_assoc,h.polar_square,one_mul]
    rw [mul_assoc,h1,show W.chir * W.H = W.H0 by
      rw [WilsonFrame.H,←mul_assoc,W.chirSq,one_mul]]
  have hp : W.H0 + star W.H0 = -1 + -1 + ((∑ i, W.lap i) + ∑ i, W.lap i) := by
    rw [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,add_add_add_comm,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [W.star_inc,WilsonFrame.inc]
    abel
  rw [he,star_smul,star_trivial,star_add,hs,← smul_add,add_add_add_comm Y,hp]
  module


private theorem overlap_normal (W : WilsonFrame n) (h : Safe W.H) :
    W.overlap * star W.overlap = star W.overlap * W.overlap := by
  let V := W.chir * polarity W.H
  have hv : star V * V = 1 := by
    unfold V
    rw [star_mul,h.polar_star,W.chirSA,mul_assoc,← mul_assoc W.chir,W.chirSq,one_mul,h.polar_square]
  have hu : V * star V = 1 := by
    unfold V
    rw [star_mul,h.polar_star,W.chirSA,mul_assoc,← mul_assoc (polarity W.H),h.polar_square,
      one_mul,W.chirSq]
  let D := (1/2:ℝ) • ((1:Op n)+V)
  change D * star D = star D * D
  simp only [D,star_smul,star_trivial,star_add,star_one,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,add_mul,mul_add,one_mul,mul_one,hv,hu]
  module

omit [Nonempty n] in
private theorem complete_square (D Y : Op n) (hn : D * star D = star D * D)
    (hY : star Y * Y ≤ (169:ℝ) • (1:Op n)) {r : ℝ} (hr : 0 ≤ r)
    (hpart : (r/4) • (1:Op n) ≤ D*Y + star (D*Y)) :
    (r^2/10816) • (1:Op n) ≤ star D * D := by
  let t := r/1352
  have ht : 0 ≤ t := by unfold t; positivity
  have hp := star_mul_self_nonneg (star D - t • Y)
  rw [star_sub,star_star,star_smul,star_trivial,sub_mul,mul_sub,mul_sub,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,hn] at hp
  calc
    _ = t • ((r/4) • (1:Op n)) - t • (t • ((169:ℝ) • (1:Op n))) := by
      unfold t
      module
    _ ≤ t • (D*Y + star (D*Y)) - t • (t • (star Y*Y)) :=
      sub_le_sub (smul_le_smul_of_nonneg_left hpart ht)
        (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left hY ht) ht)
    _ ≤ _ := by
      rw [star_mul,smul_add,← sub_nonneg]
      convert hp using 1
      abel

private theorem frame_bound (W : WilsonFrame n) (h : Safe W.H)
    (l : ℕ) (hl : 0 < l) (i : Fin 4) (ha : ‖1+W.T i^l‖ ≤ 1)
    (hs : ∀ j k, j < k → Switch (W.T j) (W.T k) (((l:ℝ)^2)⁻¹/120)) :
    ((((l:ℝ)^2)⁻¹)^2/10816) • (1:Op n) ≤ star W.overlap * W.overlap := by
  let r := ((l:ℝ)^2)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hl))
  have hg : (1-r/4) • (1:Op n) ≤ W.H^2 := by
    rw [show 1-r/4 = 1-30*(r/120) by ring]
    exact W.gap hs
  obtain ⟨_,hy,hb⟩ := modulus_bounds W h hr hr1 hg
  refine complete_square _ _ (overlap_normal W h) hb hr ?_
  rw [frame_hermitian_part W h]
  have hL : (1/2:ℝ) • (r • (1:Op n)) ≤ W.lap i := by
    rw [W.lap_factor]
    exact smul_le_smul_of_nonneg_left (return_laplacian W i l hl ha) (by norm_num)
  have hls := hL.trans (Finset.single_le_sum (f:=W.lap)
    (fun j _ => W.lap_nonneg j) (Finset.mem_univ i))
  refine le_trans ?_ (add_le_add (sub_le_sub hy (le_refl 1)) hls)
  exact le_of_eq (by module)


end Frame

variable {N : ℕ+}

/-- One controlled antiperiodic return and small adjoint curvature imply
an explicit massless singular-value estimate. -/
theorem overlap_gram_of_return (cut : Lattice N) (U : GaugeField N)
    (i : Fin 4) (ha : ‖1 + hopping cut U i ^ N.val‖ ≤ 1)
    (hp : ∀ x j k, j ≠ k →
      ‖adjoint (plaquette U x j k)-1‖ ≤ ((N.val:ℝ)^2)⁻¹/120) :
    ((((N.val:ℝ)^2)⁻¹)^2/10816) • (1:FieldOp N) ≤
      star (overlap cut U) * overlap cut U := by
  have h : Regular U := by
    intro x j k hjk
    have h1 : ((N.val:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast N.pos))
    linarith only [h1,hp x j k hjk]
  have hw : PlaqBound adjointHom U (((N.val:ℝ)^2)⁻¹/120) := by
    intro x j k hjk
    convert hp x j k hjk using 3
    change adjoint _=adjoint _
    congr 1
    simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
    rw [show x+YM.Lattice.step j+YM.Lattice.step k-YM.Lattice.step j=x+YM.Lattice.step k by abel,
      show x+YM.Lattice.step j+YM.Lattice.step k+-YM.Lattice.step j-YM.Lattice.step k=x by abel]
    simp only [plaquette,_root_.mul_inv_rev,mul_assoc]; rfl
  rw [← overlap_is cut U h]
  refine frame_bound _ (band adjointHom U cut (plaq_regular U h)) _ N.pos i ?_
    (fun j k hjk => shiftNear adjointHom U cut j k hjk.ne (by positivity) hw)
  rwa [← shift_is] at ha

open Matrix in
theorem free_return (cut : Lattice N) (i : Fin 4) :
    hopping cut (trivialField N) i ^ N.val = -1 := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  let T := hopping cut (trivialField N) i
  have act (l : ℕ) (v : Component N → ℂ) (x : Lattice N) s a :
      (T ^ l *ᵥ v) (x,s,a) =
        (∏ j ∈ Finset.range l, if (x + j • unitStep i : Lattice N) i = cut i then (-1:ℂ) else 1) *
          v (x + l • unitStep i,s,a) := by
    induction l generalizing v with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, Finset.prod_range_succ, succ_nsmul, ← add_assoc]
      unfold T
      rw [hop_trivial,mul_assoc]
  have ht (v : Component N → ℂ) : T ^ N.val *ᵥ v = (-1:FieldOp N) *ᵥ v := by
    funext ⟨x,s,a⟩
    let j := (cut i - x i).val
    have hj : j ∈ Finset.range N.val := Finset.mem_range.mpr (ZMod.val_lt _)
    have hi (l : ℕ) : (x + l • unitStep i : Lattice N) i = x i + (l:ZMod N.val) := by
      rw [Pi.add_apply,Pi.smul_apply,step_self,nsmul_eq_mul,mul_one]
    have hj' : (x+j • unitStep i : Lattice N) i = cut i := by
      rw [hi,show (j:ZMod N.val) = cut i - x i from ZMod.natCast_zmod_val _,add_sub_cancel]
    have h0 : x + N.val • unitStep i = x := by funext k; simp
    rw [act,Matrix.neg_mulVec,Matrix.one_mulVec,Pi.neg_apply,h0,Finset.prod_eq_single_of_mem j hj,
      if_pos hj',neg_one_mul]
    intro l hl hne
    apply if_neg
    rw [hi]
    intro he
    have he' : (l:ZMod N.val) = cut i - x i := by rw [← he,add_sub_cancel_left]
    exact hne ((ZMod.val_natCast_of_lt (Finset.mem_range.mp hl)).symm.trans (congrArg ZMod.val he'))
  exact Matrix.ext_of_mulVec_single (fun _ => ht _)

theorem hop_dist (cut : Lattice N) (U : GaugeField N) (i : Fin 4) {ε : ℝ}
    (he : 0 ≤ ε) (hu : ∀ x, ‖adjoint (U (x,i)) - 1‖ ≤ ε) :
    ‖hopping cut U i - hopping cut (trivialField N) i‖ ≤ ε := by
  rw [← shift_is,← shift_is,YM.CF.Lat.shift,YM.CF.Lat.shift,← jump_sub]
  apply jump_bound _ _ he
  intro x
  simp only [Pi.sub_apply,hop, ← smul_sub,norm_smul,seam_norm,one_mul]
  refine (color_comm_cost adjointHom).trans ?_
  simp only [trivialField,inv_one,mul_one]
  exact hu x


private theorem adj_dist (g h : SU2) :
    ‖adjoint (g*h) - 1‖ ≤ ‖adjoint g - 1‖ + ‖adjoint h - 1‖ := by
  rw [adjoint_mul,show adjoint g * adjoint h - 1 =
    (adjoint g - 1) + adjoint g * (adjoint h - 1) by rw [mul_sub,mul_one]; abel]
  refine (norm_add_le ..).trans (add_le_add le_rfl ((norm_mul_le ..).trans ?_))
  rw [CStarRing.norm_of_mem_unitary (adjoint_unitary g),one_mul]

private theorem adj_dist_inv (g : SU2) :
    ‖adjoint g⁻¹ - 1‖ = ‖adjoint g - 1‖ := by
  change ‖(adjointHom g⁻¹).val - 1‖ = _
  rw [map_inv]
  change ‖star (adjoint g) - 1‖ = _
  rw [show star (adjoint g) - 1 = star (adjoint g - 1) by rw [star_sub,star_one],norm_star]

private theorem norm_pow_dist {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (A B : Op n)
    (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (l : ℕ) :
    ‖A^l - B^l‖ ≤ (l:ℝ) * ‖A-B‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,pow_succ,show A^l*A - B^l*B = (A^l-B^l)*A + B^l*(A-B) by
      rw [sub_mul,mul_sub]; abel]
    have he : ‖B^l‖ ≤ 1 := by simpa only [hb,one_pow] using norm_pow_le B l
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    rw [ha,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (mul_le_of_le_one_left (norm_nonneg _) he)

/-- An explicit open neighbourhood of the trivial field is covered, in
every volume. The bound uses the coarse adjoint links, permitting center twists. -/
theorem overlap_gram_near (cut : Lattice N) (U : GaugeField N)
    (hu : ∀ e, ‖adjoint (U e) - 1‖ ≤ ((N.val:ℝ)^2)⁻¹/480) :
    ((((N.val:ℝ)^2)⁻¹)^2/10816) • (1:FieldOp N) ≤
      star (overlap cut U) * overlap cut U := by
  refine overlap_gram_of_return cut U 3 ?_ ?_
  · have hn (V : GaugeField N) : ‖hopping cut V 3‖ = 1 :=
      CStarRing.norm_of_mem_unitary (hop_unitary cut V 3)
    have he := norm_pow_dist _ _ (hn U) (hn (trivialField N)) N.val
    rw [free_return,sub_neg_eq_add,add_comm] at he
    have hp : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
    refine he.trans ((mul_le_mul_of_nonneg_left (hop_dist cut U 3 (by positivity)
      (fun x => hu (x,3))) (Nat.cast_nonneg _)).trans ?_)
    field_simp
    linarith only [hp]
  intro x j k _
  rw [plaquette]
  refine (adj_dist _ _).trans ?_
  rw [adj_dist_inv]
  refine (add_le_add (adj_dist _ _) (adj_dist _ _)).trans ?_
  linarith only [hu (x,j),hu (x+unitStep j,k),hu (x,k),hu (x+unitStep k,j)]


/-- The unblocked link radius, with the original two-link transport. -/
theorem overlap_gram_fine (cut : Lattice N) (U : GaugeField (N*2))
    (hu : ∀ e, ‖adjoint (U e) - 1‖ ≤ ((N.val:ℝ)^2)⁻¹/960) :
    ((((N.val:ℝ)^2)⁻¹)^2/10816) • (1:FieldOp N) ≤
      star (overlap cut (fermionLinks U)) * overlap cut (fermionLinks U) := by
  apply overlap_gram_near
  intro e
  unfold fermionLinks
  refine (adj_dist _ _).trans ?_
  linarith only [hu (fineSite e.1,e.2),hu (fineSite e.1+unitStep e.2,e.2)]

theorem lowCount_of_return (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (hn : 50000 ≤ N.val) (i : Fin 4) (ha : ‖1 + hopping cut U i ^ N.val‖ ≤ 1)
    (hp : ∀ x j k, j ≠ k →
      ‖adjoint (plaquette U x j k)-1‖ ≤ ((N.val:ℝ)^2)⁻¹/120) :
    lowCount cut U (N.val^6) ≤ 1/2 := by
  refine lowCount_of_gram cut U h ?_ (overlap_gram_of_return cut U i ha hp)
  have hn' : (50000:ℝ) ≤ N.val := by exact_mod_cast hn
  have hpos : (0:ℝ) < N.val := by linarith only [hn']
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_pow]
  have hx : (N.val:ℝ)^6 * ((((N.val:ℝ)^2)⁻¹)^2/10816) = (N.val:ℝ)^2/10816 := by
    field_simp
  rw [hx]
  norm_num
  nlinarith only [hn',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24),
    Real.log_le_sub_one_of_pos hpos]

end
end Paper.Occupied

namespace Paper.Reflection
open MeasureTheory Occupied
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- A sufficient local curvature and single direction return event. The
massive probability of the event remains a separate statistical estimate. -/
theorem strip_slope_of_return (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (q : ℕ) (hn : 50000 ≤ N.val) (E : Set (GaugeField (N*2))) :
    let μ := stripPath (weightLaw (wilsonFamily N β hw)) 1
    let Z := massPartition (opposite N) μ
    let m := ((N.val:ℝ)^6)⁻¹
    let t := ((N.val:ℝ)^(q+7))⁻¹
    (∀ᵐ U ∂μ.restrict E, ∃ i : Fin 4,
      ‖1 + hopping (opposite N) (fermionLinks U) i ^ N.val‖ ≤ 1 ∧
      ∀ x j k, j ≠ k → ‖adjoint (plaquette (fermionLinks U) x j k)-1‖ ≤ ((N.val:ℝ)^2)⁻¹/120) →
    ((N.val:ℝ)^q)⁻¹ * Z m ≤
      (∫ U in E, ‖gluinoIntegral (opposite N) (fermionLinks U) m 0‖ ∂μ) →
    2*t*_root_.deriv Z t ≤ Z t := by
  intro μ Z m t he hp
  have hr := (stripPath_ae _ 1 _).mpr (weightLaw_regular (wilsonFamily N β hw))
  unfold t
  rw [show q+7 = 3+q+4 by omega]
  refine strip_slope_of_event β hw 3 q (by omega) E ?_ hp
  filter_upwards [he,ae_restrict_of_ae hr] with U hu hU
  obtain ⟨i,ha,hb⟩ := hu
  exact lowCount_of_return (opposite N) _ hU hn i ha hb

end
end Paper.Reflection
