import Cutoff.Seams
import YM.CF.Tulip.Cloud
import YM.CF.Dial.Cheek
import Cutoff.Planes
import Paper.Step03

/-! # The matter basis on the spin and colour matrix at every site -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open YM.CF.SU YM.CF.Cube
variable {N : ℕ+}

lemma inverse_basis (g : E) : (adE g).val * basis'ᴴ = basis'ᴴ * (matter g).val := by
  calc
    _ = basis'ᴴ * (basis' * (adE g).val) * basis'ᴴ := by
      rw [← Matrix.mul_assoc,basis_iso,Matrix.one_mul]
    _ = _ := by rw [← basis_turn, Matrix.mul_assoc, Matrix.mul_assoc, basis_co, Matrix.mul_one]

lemma basis_chord (g : E) : ‖(matter g).val - 1‖ = ‖(adE g).val - 1‖ :=
  le_antisymm (part_near _ _ _ (by rw [conjTranspose_conjTranspose,basis_co]) (inverse_basis g))
    (part_near _ _ _ basis_iso (basis_turn g))

lemma same_guard (W : Bkg N) :
    PlaqBound matter W (1/60) ↔ Regular (fun e => ofE (W e)) := by
  constructor
  · intro h
    apply regular_of
    exact fun x i j a => (basis_chord _).symm.le.trans (h x i j a)
  intro h x i j a
  rw [basis_chord]
  have u := h x i j a
  rw [← around_of] at u
  exact u

lemma color_carry (k : Lattice N) (W : Bkg N) (h : Regular (fun e => ofE (W e))) :
    Carry (Index.Section.spread N basis') (projector (frame matter W k).H)
      (positivePart k (fun e => ofE (W e))) := by
  have t : PlaqBound adE W (1/60) := by
    intro x i j a
    have u := h x i j a
    rw [← around_of] at u
    exact u
  exact (carry_frame matter adE basis' basis_turn k W).projector
    (band matter W k ((same_guard W).mpr h)) (band adE W k t)

end Paper.CutComparison
end

/-! ## A two-sided unitary between the two one-particle spaces -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open YM.CF.SU YM.CF.Cube YM.CF.Tulip
variable {N : ℕ+} (k : Lattice N)

/-- The two inverse identities use all three adjoint components. -/
def bridge : Matrix (Model N) (Component N) ℂ := Index.Section.spread N basis' * move k

lemma move_adj : (move k)ᴴ = move k := move_star k

theorem bridge_left : (bridge k)ᴴ * bridge k = 1 := by
  rw [bridge,conjTranspose_mul,move_adj,spread_star,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Index.Section.spread N basis'),spread_mul,basis_iso,
    spread_one,Matrix.one_mul,move_sq]

theorem bridge_right : bridge k * (bridge k)ᴴ = 1 := by
  rw [bridge,conjTranspose_mul,move_adj,spread_star,Matrix.mul_assoc,
    ← Matrix.mul_assoc (move k),move_sq,Matrix.one_mul,spread_mul,basis_co,spread_one]

theorem bridge_plane (W : Bkg N) (h : Regular (fun e => ofE (W e))) :
    projector (frame matter W (anticut N)).H * bridge k =
      bridge k * positivePart k (fun e => ofE (W e)) := by
  have f := color_carry (anticut N) W h
  have g := move_plane k h
  unfold Carry at f g
  rw [bridge,← Matrix.mul_assoc,f,Matrix.mul_assoc,g,Matrix.mul_assoc]

def convert (M : FieldOp N) : Op (Single N) :=
  love N (bridge k * M * (bridge k)ᴴ)

lemma convert_one : convert k 1 = 1 := by
  rw [convert, Matrix.mul_one,bridge_right,map_one]

lemma convert_mul (M L : FieldOp N) : convert k (M * L) = convert k M * convert k L := by
  rw [convert,convert,convert,← map_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bridge k)ᴴ,bridge_left,Matrix.one_mul]

lemma convert_star (M : FieldOp N) : convert k (star M) = star (convert k M) := by
  rw [convert,convert,← map_star,star_eq_conjTranspose,star_eq_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma convert_injective : Function.Injective (convert k) := by
  intro M L h
  have j := (love N).injective h
  have e (X : FieldOp N) : (bridge k)ᴴ * (bridge k * X * (bridge k)ᴴ) * bridge k = X := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,bridge_left,Matrix.one_mul,
      Matrix.mul_assoc,bridge_left,Matrix.mul_one]
  exact (e M).symm.trans ((congrArg (fun X => (bridge k)ᴴ * X * bridge k) j).trans (e L))

end Paper.CutComparison
end

/-! ## The actual occupied plane of the single-step flow in the article basis -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open YM.CF.SU YM.CF.Cube YM.CF.Tulip YM.CF.Dial YM.CF.Fock
variable {N : ℕ+} (k : Lattice N)

theorem convert_positive (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) :
    convert k (positivePart k (fermionLinks U)) = spar j M (fun e => toE (U e)) := by
  let V := fun e => toE (U e)
  have v : Regular (fun e => ofE (links V e)) := (links_is U).symm ▸ h
  have g := bridge_plane k (links V) v
  rw [convert,← links_is U,← g,Matrix.mul_assoc,bridge_right,Matrix.mul_one]
  rw [spar,funde,if_pos m,dome_kernel,oriented_love (band _ _ _ ((same_guard _).mpr v))]

theorem convert_spin (A : Op SpinIdx) :
    convert k (onSpin A) = love N (spin N Slot A) := by
  have u := carry_spin (N:=N) basis' A
  have v := move_spin k A
  unfold Carry at u v
  rw [spin_is] at u
  have z : Carry (bridge k) (spin N Slot A) (onSpin A) := by
    unfold Carry
    rw [bridge,← Matrix.mul_assoc,u,Matrix.mul_assoc,v,Matrix.mul_assoc]
  unfold Carry at z
  rw [convert,←z,Matrix.mul_assoc,bridge_right,Matrix.mul_one]

theorem convert_plus : convert k (onSpin (Fock.cutM plusHalf)) = tickA N := by
  rw [convert_spin,← plane_diag]
  rfl

lemma convert_det (A : FieldOp N) : det (convert k A) = det A := by
  have j := det_one_add_mul_comm (bridge k) ((A-1) * (bridge k)ᴴ)
  rw [Matrix.mul_assoc (A-1),bridge_left,Matrix.mul_one,← Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,bridge_right,add_sub_cancel,add_sub_cancel] at j
  rw [convert]
  exact (det_reindex_self (helix N).symm _).trans j

end Paper.CutComparison
end

/-! ## The overlap is the map matching the two occupied planes and their complements -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open YM.CF.Fock YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+} (k : Lattice N)

lemma plus_matrix : onSpin (N:=N) (cutM plusHalf) = (1/2:ℝ) • (1 + onSpin gammaFive) := by
  rw [raising]
  change onSpin (N:=N) ((1/2:ℂ) • (1 + gammaFive)) = _
  conv_rhs => rw [← spin_one]
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  simp only [onSpin,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  split <;> ring

lemma overlap_planes {U : GaugeField N} (h : Regular U) :
    overlap k U = overlapPair (onSpin (cutM plusHalf)) (positivePart k U) := by
  rw [← overlap_is _ _ h,overlap_split,overlapPair,plus_matrix]
  unfold positivePart
  simp only [sub_mul,one_mul,add_mul,smul_mul_assoc,mul_sub,mul_one]
  module

lemma convert_pair (Q P : FieldOp N) :
    convert k (overlapPair Q P) = overlapPair (convert k Q) (convert k P) := by
  have a (M L : FieldOp N) : convert k (M+L) = convert k M + convert k L := by
    rw [convert,convert,convert,Matrix.mul_add,Matrix.add_mul,map_add]
  have e (M : FieldOp N) : convert k (1-M) = 1 - convert k M := by
    rw [convert,convert,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,bridge_right,map_sub,map_one]
  rw [overlapPair,overlapPair,a,convert_mul,convert_mul,e,e]

theorem single_identity (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) :
    convert k (overlap k (fermionLinks U)) =
      overlapPair (tickA N) (spar j M (fun e => toE (U e))) := by
  rw [overlap_planes k h,convert_pair,convert_plus,convert_positive k j M m U h]

end Paper.CutComparison
end

/-! ## Magnitude of the Fock vacuum coefficient including configurations with zero modes -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Lat YM.CF.Index.Section
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker

open YM.CF.Fock YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.SU
variable {N : ℕ+}

lemma reference_plane : IsStarProjection (tickA N) :=
  (cutM_idp (upperP N)).map (love N)

lemma occupied_plane (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) :
    IsStarProjection (spar j M (fun e => toE (U e))) := by
  let V := fun e => toE (U e)
  have v : Regular (fun e => ofE (links V e)) := (links_is U).symm ▸ h
  have a := band matter (links V) (anticut N) ((same_guard _).mpr v)
  rw [spar,funde,if_pos m,dome_kernel,oriented_love a]
  exact a.projection.map (love N)

theorem determinant (k : Lattice N) (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    {v : Wave (Single N)} (b : Sea (spar j M (fun e => toE (U e))) v) :
    det (overlap k (fermionLinks U)) = (‖inner ℂ (mateK N) v‖:ℂ)^2 := by
  rw [← convert_det k,single_identity k j M m U h]
  exact sea_det reference_plane (occupied_plane j M m U h) (tickB N) b

theorem amplitude (k : Lattice N) (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U))
    {v : Wave (Single N)} (b : Sea (spar j M (fun e => toE (U e))) v) :
    gluinoIntegral k (fermionLinks U) 0 0 = (‖inner ℂ (mateK N) v‖:ℂ) := by
  have q := gluino_sq k _ h 0
  rw [massless,determinant k j M m U h b] at q
  have e := Complex.conj_eq_iff_re.mp (gluino_real k _ h 0)
  have p : 0 ≤ (gluinoIntegral k (fermionLinks U) 0 0).re := (Complex.le_def.mp (gluino_nonneg k _ h)).1
  rw [← e] at q ⊢
  exact congrArg Complex.ofReal ((sq_eq_sq₀ p (norm_nonneg _)).mp
    (Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using q)))

end Paper.CutComparison
end
