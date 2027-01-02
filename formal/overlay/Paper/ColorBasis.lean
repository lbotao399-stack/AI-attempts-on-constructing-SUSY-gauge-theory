import Paper.Index

/-! # The occupied projection in the two color bases

The library pairs the symmetric square with an invariant symmetric
matrix. The Pauli basis intertwines the two link representations.
For ordered fermion insertions the congruence of the pair matrices
also matters. The factor i below makes that congruence exact. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section

theorem basis_det : (Complex.I • basis).det = 1 := by
  rw [det_fin_three]
  simp [basis]
  ring_nf
  norm_num [Complex.I_sq,show rt^2 = 2 by rw [pow_two,rt_sq]]

theorem basis_bilinear : basis * basisᵀ = -Pair.pairing := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis,Pair.pairing,Matrix.mul_apply,Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [Complex.I_sq,show rt^2 = 2 by rw [pow_two,rt_sq]]

theorem color_pair (x : Lat.Vect) :
    (Complex.I • basis') * (Complex.I • basis')ᵀ = Pair.fullM x := by
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  ext ⟨a,i⟩ ⟨b,j⟩
  have h := congrFun (congrFun basis_bilinear i) j
  fin_cases a
  fin_cases b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.neg_apply] at h
  simp [basis',Matrix.mul_apply,Pair.fullM,Pair.pairM,h]

theorem color_action (g : E) :
    (matter g).val * (Complex.I • basis') = (Complex.I • basis') * (adE g).val := by
  rw [Matrix.mul_smul,Matrix.smul_mul,basis_turn]

variable {N : ℕ+}

theorem coordinates (N : ℕ+) :
    let W := spread N (Complex.I • basis')
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  intro W
  unfold W
  rw [spread_star,spread_mul,spread_mul,conjTranspose_smul]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    smul_smul,smul_smul,basis_iso,basis_co]
  simp [Complex.I_mul_I,spread_one]

theorem spin_pair (v : Lattice N → Lat.Vect) :
    let W := spread N (Complex.I • basis')
    W * onSpin (N:=N) realForm * Wᵀ = Cfield v := by
  intro W
  have t : Wᵀ = spread N (Complex.I • basis')ᵀ := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases e : x=y
    · subst e
      simp [W,spread,Matrix.one_apply,eq_comm]
    simp [W,spread,e,Ne.symm e]
  have h : spin N Slot spinJ * W = W * onSpin (N:=N) realForm := by
    rw [← spin_is]
    exact carry_spin _ _
  rw [← h,Matrix.mul_assoc,t,spread_mul]
  unfold spin Cfield
  rw [jump_spread]
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [jump_apply,Matrix.of_apply,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    color_pair (v x)]
  rfl

theorem wilson_kernel (cut : Lattice N) (V : Bkg N) :
    let W := spread N (Complex.I • basis')
    (Lat.frame matter V cut).H * W =
      W * hermitianWilson cut (fun e => ofE (V e)) := by
  rw [← hermitian_is]
  exact carry_frame matter adE _ color_action cut V

theorem occupied (cut : Lattice N) (V : Bkg N)
    (h : PlaqBound matter V (1/60)) (g : PlaqBound adE V (1/60)) :
    let W := spread N (Complex.I • basis')
    occP cut V = W * positivePart cut (fun e => ofE (V e)) * Wᴴ := by
  intro W
  have p := (carry_frame matter adE _ color_action cut V).projector
    (band matter V cut h) (band adE V cut g)
  change occP cut V * W = W * positivePart cut (fun e => ofE (V e)) at p
  rw [← p,Matrix.mul_assoc,(coordinates N).2,Matrix.mul_one]

end
end Paper.Occupied

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
variable {N : ℕ+}

theorem same_distance (g : E) : ‖(matter g).val - 1‖ = ‖(adE g).val - 1‖ := by
  refine le_antisymm (part_near _ _ basis'ᴴ ?_ ?_)
    (part_near _ _ _ basis_iso (basis_turn g))
  · rw [conjTranspose_conjTranspose,basis_co]
  calc
    (adE g).val * basis'ᴴ = basis'ᴴ * (basis' * (adE g).val) * basis'ᴴ := by
      rw [← Matrix.mul_assoc,basis_iso,Matrix.one_mul]
    _ = basis'ᴴ * (matter g).val := by
      rw [← basis_turn,Matrix.mul_assoc,Matrix.mul_assoc,basis_co,Matrix.mul_one]

theorem same_band (V : Bkg N) :
    PlaqBound matter V (1/60) ↔ Regular (fun e => ofE (V e)) := by
  constructor
  · intro h
    apply regular_of
    intro x i j hij
    rw [← same_distance]
    exact h x i j hij
  · intro h x i j hij
    rw [same_distance]
    change ‖adjoint (ofE _) - 1‖ ≤ _
    rw [around_of]
    exact h x i j hij

/-- On the actual two-link gauge field the flow fills the positive
eigenspace of the same Hermitian Wilson operator. -/
theorem fine_occupied (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) :
    let V := Cube.links (fun e => toE (U e))
    let W := spread N (Complex.I • basis')
    (Lat.frame matter V cut).H * W = W * hermitianWilson cut (fermionLinks U) ∧
    occP cut V = W * positivePart cut (fermionLinks U) * Wᴴ := by
  intro V W
  have e : (fun z => ofE (V z)) = fermionLinks U := links_is U
  have r : Regular (fun z => ofE (V z)) := e.symm ▸ h
  have p : PlaqBound adE V (1/60) := by
    intro x i j hij
    change ‖adjoint (ofE _) - 1‖ ≤ _
    rw [around_of]
    exact r x i j hij
  rw [← e]
  exact ⟨wilson_kernel cut V,occupied cut V ((same_band V).mpr r) p⟩

/-- The eigenvalue selector, including the sign of the inequality. -/
theorem positive_modes (cut : Lattice N) (V : Bkg N) (h : PlaqBound matter V (1/60)) :
    ∃ (S : UNI (Model N)) (d : Model N → ℝ),
      (Lat.frame matter V cut).H = spectral S d ∧
      occP cut V = spectral S (fun i => if 0 < d i then 1 else 0) := by
  have b := band matter V cut h
  have e := Matrix.isHermitian_iff_isSelfAdjoint.mpr b.self
  have s : (Lat.frame matter V cut).H = spectral e.eigenvectorUnitary e.eigenvalues :=
    e.spectral_theorem
  refine ⟨_,_,s,?_⟩
  unfold occP
  refine (congrArg projector s).trans ?_
  exact projector_spectral _ _ (by rw [← s]; exact b)
end
end Paper.Occupied
