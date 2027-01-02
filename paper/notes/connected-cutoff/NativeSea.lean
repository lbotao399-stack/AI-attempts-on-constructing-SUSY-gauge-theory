import SeaScalar
import NativePhase
import YM.CF.Brace.Quartz
import YM.CF.Mir.Border

/-! The paired state for the adjoint SU(2) Wilson projector already has norm one. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
noncomputable section
namespace Paper.ConnectedCutoff
open YM YM.CF YM.Lattice
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant
open scoped Matrix.Norms.L2Operator Matrix BigOperators InnerProductSpace
attribute [local instance] opCStarAlgebra

variable {N m B L : Side} {j : ℕ}

lemma shift_pairing (U : Bkg N) (cut : Site N) (i : Axis) (v : Site N → Vect) :
    shift matter U cut i * Cfield v = Cfield v * cc (shift matter U cut i) := by
  unfold Cfield shift
  rw [jump_cc, jump_mul, jump_mul, Equiv.refl_trans, Equiv.trans_refl]
  apply congrArg
  funext x
  change hop matter U cut i x * localPair (v (x + step i)) =
    localPair (v x) * cc (hop matter U cut i x)
  rw [hop_mult]
  rfl

lemma projector_pairing (U : Bkg N) (cut : Site N) (h : PlaqBound matter U (1/60)) :
    occP cut U * Cfield (uniqueR N) = Cfield (uniqueR N) * cc (occP cut U) := by
  let v := uniqueR N
  let W := frame matter U cut
  let G : UNI (Tx N Slot) := ⟨Cfield v, C_unit v (unique_r N)⟩
  have hi (i) : skewError G (W.inc i) (0+0) := by
    have ht : skewError G (W.T i) 0 := by
      change ‖shift matter U cut i * Cfield v - Cfield v * cc (shift matter U cut i)‖ ≤ 0
      rw [shift_pairing, sub_self, norm_zero]
    have hx := (skewError.one G).diff (skewError.half (ht.add ht.orth))
    rw [zero_add] at hx
    apply skewError.add hx
    exact (skewError.half (ht.diff ht.orth)).times (inter_spin v _ (spinJ_inter i)) (W.gamma_norm _)
  have hb := (skewError.one G).neg.add (skewError.collect _ hi)
  rw [zero_add] at hb
  have he : skewError G W.H (4*(0+0)) := hb.times (inter_spin v _ spinJ_grading) W.chir_norm
  have hf := ((band _ _ _ h).antiunitary G).trans
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 16400 by norm_num))
  rw [zero_add, mul_zero, mul_zero] at hf
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hf)

lemma norm_filled_of_pairing {ι : Type*} [Fintype ι] [LinearOrder ι] {A C : Op ι}
    (h : IsStarProjection A) (s : Cᵀ = -C) (u : C ∈ unitary _) (a : A*C = C*cc A) :
    ‖filled A C‖ = 1 := by
  apply Paper.Occupied.filled_norm h _ u s
  rw [cc,h.isSelfAdjoint] at a
  exact a

lemma occP_filled_norm (U : Bkg N) (cut : Site N) (h : PlaqBound matter U (1/60)) :
    ‖filled (occP cut U) (Cfield (uniqueR N))‖ = 1 :=
  norm_filled_of_pairing (occProj cut U h) (C_skew _ (unique_r N)) (C_unit _ (unique_r N))
    (projector_pairing U cut h)

variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {e : ℝ}
variable (P : Grasp Y B e)

theorem changeM_eq_filled (U : Skin m B) (k : P.roundZ ≤ (CSide m B).val) (g : Guard U e) :
    changeM P U firstM =
      cartsL (helix _).symm (filled (lens m B (northZ m B) U) (Cfield (uniqueR (CSide m B)))) := by
  rw [changeM_eq_sized, frame_init P.topB P.baseY (P.couture k _) g, spotC,
    relabelF _ (C_skew _ (unique_r _)) (lensP _ P.baseY g), sized, carts_n]
  rw [lens, occP_filled_norm _ _ (plaq_lens P.baseY g)]
  simp

open YM.CF.Mir

lemma cut_pairing (U : Bkg N) (c d : Site N) (h : PlaqBound matter U (1/60)) :
    inner ℂ (linearB N) (filled (occP c U) (Cfield (uniqueR N))) =
      inner ℂ (linearB N) (filled (occP d U) (Cfield (uniqueR N))) := by
  let T := fringe c d
  have hf : acts (quantU T).val (linearB N) = linearB N := by
    have v : filled (cutM (upperP N)) (Cfield (uniqueR N)) = linearB N := by
      rw [filled, cutLine, cut_oneAct]
      rfl
    rw [← v, ← filled_twist, plane_diag, view_fringe, grade_fringe]
  have hp : twist T (occP c U) = occP d U := by
    rw [occP, occP, projector_twist (band _ _ _ h), swingFringe]
  rw [← act_unit_inner (quantU T) (linearB N) (filled (occP c U) (Cfield (uniqueR N))),
      hf, ← filled_twist, hp, grade_fringe]

/-- The native bra-ket at the starting scale, with any placement of the fermion cut. -/
theorem changeM_vacuum (U : Skin m B) (k : P.roundZ ≤ (CSide m B).val) (g : Guard U e)
    (cut : Site (CSide m B)) :
    inner ℂ (mateK (CSide m B)) (changeM P U firstM) =
      inner ℂ (linearB (CSide m B))
        (filled (occP cut (links U)) (Cfield (uniqueR (CSide m B)))) := by
  rw [changeM_eq_filled P U k g, mateK]
  exact (sigh _ _ (shelfG (helix _).symm) _ _).trans
    (cut_pairing (links U) (northZ m B) cut (plaq_lens P.baseY g))

end Paper.ConnectedCutoff
