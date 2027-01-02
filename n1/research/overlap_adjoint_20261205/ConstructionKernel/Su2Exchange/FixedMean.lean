import Su2Exchange.Base
import Su2Exchange.Transport

/-! Local good regions require only the four incident fine links and the actual coarse plaquette. -/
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

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

def chordTwo (u v : SU2) := ‖fundamental u - fundamental v‖

theorem chord_mul (a b c d : SU2) :
    chordTwo (a*b) (c*d) ≤ chordTwo a c + chordTwo b d := by
  rw [chordTwo,fund_mul,fund_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fundamental c * fundamental b) _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [fund_norm_one,fund_norm_one,mul_one,one_mul]
  exact le_rfl

theorem chord_inverse (a b : SU2) : chordTwo a⁻¹ b⁻¹ = chordTwo a b := by
  rw [chordTwo,chordTwo,fund_inv,fund_inv,← star_sub,norm_star]

theorem ad_chord (a b : SU2) : ‖adMatrix a - adMatrix b‖ ≤ 3 * chordTwo a b := by
  have he : (adMatrix (a*b⁻¹)-1)*adMatrix b = adMatrix a - adMatrix b := by
    rw [Matrix.sub_mul,← adjoint_mul,inv_mul_cancel_right,Matrix.one_mul]
  have hf : fundamental (a*b⁻¹)-1 = (fundamental a - fundamental b)*fundamental b⁻¹ := by
    rw [Matrix.sub_mul,← fund_mul,← fund_mul,mul_inv_cancel,fund_one]
  rw [← he]
  apply (norm_mul_le _ _).trans
  rw [color_unit,mul_one]
  apply (ActualU1AdjointChordU01.adjoint_chord_le _).trans
  rw [norm_sub_rev,hf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_mul_le _ _).trans
  rw [fund_norm_one,mul_one]
  exact le_rfl

def perimeter (x : Site n) (μ ν : Fin 4) : Finset (Link n) :=
  {(x,μ),(advance x μ,ν),(advance x ν,μ),(x,ν)}

theorem face_difference {U W : Config n} (x : Site n) (μ ν : Fin 4)
    (h : ∀ l ∈ perimeter x μ ν, chordTwo (U l) (W l) ≤ ε) :
    ‖plaquette U x μ ν - plaquette W x μ ν‖ ≤ 4*ε := by
  rw [← plaquette_group_matrix,← plaquette_group_matrix]
  have h₁ := h (x,μ) (by simp [perimeter])
  have h₂ := h (advance x μ,ν) (by simp [perimeter])
  have h₃ := h (advance x ν,μ) (by simp [perimeter])
  have h₄ := h (x,ν) (by simp [perimeter])
  rw [← chord_inverse] at h₃ h₄
  apply (chord_mul _ _ _ _).trans
  apply (add_le_add ((chord_mul _ _ _ _).trans
    (add_le_add ((chord_mul _ _ _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq
  ring

def GoodFace (V : Config n) (z : Remaining n → SU2) (ε : ℝ)
    (x : Site n) (u : Site 3) (μ ν : Fin 4) : Prop :=
  faceSize V x μ ν ≤ ε ∧ ∀ e : Remaining n, e.val.val ∈ perimeter (cells n (x,u)) μ ν →
    chordTwo (baseFree V e) (z e) ≤ ε

theorem small_face (he : 0 ≤ ε) (hne : μ ≠ ν) (h : GoodFace V z ε x u μ ν) :
    faceSize (slice V z) (cells n (x,u)) μ ν ≤ 5*ε := by
  have hc := face_difference (U:=slice V (baseFree V)) (W:=slice V z)
    (cells n (x,u)) μ ν (fun l hl =>
      compare_link V (baseFree V) z l he (fun e h' => h.2 e (h'.symm ▸ hl)))
  rw [base_field] at hc
  apply (norm_sub_le_norm_sub_add_norm_sub _ (plaquette (baseLink V) (cells n (x,u)) μ ν) _).trans
  exact (add_le_add ((base_size V x u hne).trans h.1) hc).trans_eq (by ring)

end XuGap.Su2Construction.Exchange
end

/-! An open radius independent of volume and coupling, with a positive lower bound for every physical collar. -/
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

variable {x : Site n} {u : Site 3} {μ ν : Fin 4} {ε : ℝ}

def InteriorRadius (ε : ℝ) := 0 < ε ∧ ε ≤ 1/10 ∧ ∀ A : Mat2, ‖(1:Mat2)-A‖ ≤ 5*ε →
  collar 1 / 2 ≤ collar A ∧ collar A ≤ 2 * collar 1

theorem interior_radius : ∃ ε, InteriorRadius ε := by
  have h := ActualU1GaugeContinuityU01.collar_continuous.continuousAt (x:=1)
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp h (collar 1 / 2) (half_pos collar_at_one)
  refine ⟨min (r/10) (1/10), by positivity, min_le_right _ _,?_⟩
  intro A hA
  have hl : dist A 1 < r := by
    rw [dist_eq_norm_sub,norm_sub_rev]
    linarith [min_le_left (r/10) (1/10)]
  have ht := hb hl
  rw [Real.dist_eq,abs_lt] at ht
  constructor <;> linarith [collar_at_one]

theorem protected_face (he : InteriorRadius ε) (hne : μ ≠ ν) (h : GoodFace V z ε x u μ ν) :
    collar 1 / 2 ≤ collar (plaquette (slice V z) (cells n (x,u)) μ ν) ∧
    collar (plaquette (slice V z) (cells n (x,u)) μ ν) ≤ 2 * collar 1 :=
  he.2.2 _ (small_face he.1.le hne h)

def SmallCoarse (V : Config n) (ε : ℝ) : Prop :=
  ∀ x μ ν, μ < ν → faceSize V x μ ν ≤ ε

theorem admitted_near (he : InteriorRadius ε) (hV : SmallCoarse V ε)
    (hz : ∀ e, chordTwo (baseFree V e) (z e) ≤ ε) (β : ℝ) :
    0 < gaugeDensity β (slice V z) := by
  refine prod_pos fun y _ => prod_pos fun μ _ => prod_pos fun ν _ => ?_
  split_ifs with h
  · obtain ⟨⟨x,u⟩,rfl⟩ := (cells n).surjective y
    have hk := protected_face (V:=V) (z:=z) (x:=x) (u:=u) he h.ne
      ⟨hV x μ ν h,fun e _ => hz e⟩
    exact mul_pos (Real.exp_pos _) ((half_pos collar_at_one).trans_le hk.1)
  exact one_pos

theorem positive_near (he : InteriorRadius ε) (hV : SmallCoarse V ε)
    (hn : Even n) (hm : 0 ≤ m) (β : ℝ) : 0 < partition β m V := by
  have h (e) : chordTwo (baseFree V e) (baseFree V e) ≤ ε := by
    rw [chordTwo,sub_self,norm_zero]
    exact he.1.le
  exact (partition_pos hn hm β V).mpr
    ⟨attach (baseFree V),(admitted_near he hV h β).ne'⟩

omit [NeZero n] in
theorem center_link (u : SU2) : chartLink u (asFour u) = u := by
  rw [chartLink,projection_same (by simp)]
  simpa using direction_scaled u (show (0:ℝ) < 1 by norm_num)

omit [NeZero n] in
theorem chart_small (u : SU2) (y : Four) :
    chordTwo u (chartLink u y) ≤ 8*‖y-asFour u‖ := by
  have h := chartLink_lip u y (asFour u)
  rw [center_link,norm_sub_rev (fundamental _)] at h
  exact h

theorem admit_ball (he : InteriorRadius ε) (hV : SmallCoarse V ε)
    {w : Remaining n → Four} (hw : ∀ e, ‖w e-asFour (baseFree V e)‖ ≤ ε/8) (β : ℝ) :
    0 < gaugeDensity β (slice V (chartField V w)) :=
  admitted_near he hV (fun e => (chart_small _ _).trans (by linarith [hw e])) β

end XuGap.Su2Construction.Exchange
end

/-! The exact averaging correction is a frame rotation. Every fixed-slice average is the same signed linear map. -/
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


omit [NeZero n] in
theorem block_leg (V : Config n) (z : Remaining n → SU2) (x : Site n)
    (u : Site 3) (μ : Fin 4) (i : Fin 3) :
    leg (slice V z) x μ (cursor u μ) i = 1 := by
  have he (j : Fin 3) (hj : j ≠ 2) :
      slice V z (cells n (x,cursor u μ j),μ) = 1 := by
    change rebuild V (attach z) (twig x u μ j hj).val = 1
    rw [rebuild_free,attach_unit _ (on_forest _ _ _ _ _)]
  simp [leg,he 0 (by decide),he 1 (by decide)]

omit [NeZero n] in
theorem identity_transport (V : Config n) (z : Remaining n → SU2) :
    transport (slice V z) = 1 := by
  funext y
  obtain ⟨⟨x,u⟩,rfl⟩ := (cells n).surjective y
  rw [transport_tree]
  change leg _ x 0 (cursor u 0) u.1 * leg _ x 1 (cursor u 1) u.2.1 *
    leg _ x 2 (cursor u 2) u.2.2.1 * leg _ x 3 (cursor u 3) u.2.2.2 = _
  simp only [block_leg,one_mul,Pi.one_apply]

omit [NeZero n] in
theorem exact_mean (V : Config n) (z : Remaining n → SU2) :
    mean (slice V z) = ((Real.sqrt 3:ℝ):ℂ)⁻¹ • collapse n := by
  rw [mean,average,identity_transport,unit_frame,Matrix.mul_one]

omit [NeZero n] in
theorem all_mean (V : Config n) (w : Block.Fiber n) :
    mean (rebuild V w) * star (frame (transport (rebuild V w))) =
      ((Real.sqrt 3:ℝ):ℂ)⁻¹ • collapse n := by
  rw [mean,average,Matrix.smul_mul,Matrix.mul_assoc,cancel_right,Matrix.mul_one]

omit [NeZero n] in
theorem chart_path (V : Config n) (w : Remaining n → Four) :
    path (slice V (chartField V w)) = V := rebuild_path V _

omit [NeZero n] in
theorem chart_inverse {V : Config n} {z : Remaining n → SU2}
    (h : ∀ e, chordTwo (baseFree V e) (z e) ≤ 1/2) :
    chartField V (fun e => asFour (z e)) = z := by
  funext e
  have he := h e
  rw [chordTwo,← asFour_matrix,← asFour_matrix (z e),dist_pack,norm_sub_rev] at he
  rw [chartField,chartLink,projection_same he]
  simpa using direction_scaled (z e) (by norm_num : (0:ℝ) < 1)

end XuGap.Su2Construction.Exchange
end
