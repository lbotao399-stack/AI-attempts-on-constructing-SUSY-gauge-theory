import Paper.OddRow
import Paper.PolarEnergy

/-! # A gap for the centered fermion constraint of Step 6

No location of the seam is excluded. The gap is measured on the original
fundamental-link domain. The hypothesis is much stronger than the
one needed merely to define the overlap operator. -/

namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
variable {N : ℕ+} (c : Lattice (N*3)) (U : GaugeField (N*3*2))

private lemma spin_row (v : Component (N*3) → ℂ) (s : Fin 4) (x : Lattice N) :
    spinPart (blockGluino U *ᵥ v) s x =
      (1/9 : ℝ) • ∑ d, turn (transport (fermionLinks U) (cellSite x 0) (toCell 1 d))
        (spinPart v s (cellSite x d)) := by
  ext i
  change (blockGluino U *ᵥ v) (x,s,i) = _
  rw [row]
  simp only [paths,turn,MonoidHom.comp_apply]
  simp [rotation_apply,spinPart,mulVec,dotProduct,adjointHom]

set_option maxRecDepth 4000 in
private lemma cell (v : Component (N*3) → ℂ) (s : Fin 4) (x : Lattice N) :
    ∑ d, ‖spinPart v s (cellSite x d)‖^2 ≤
      180000 * ‖spinPart (blockGluino U *ᵥ v) s x‖^2 +
      7200 * 4 * ∑ d, cost c (fermionLinks U) (spinPart v s) (cellSite x 0) (toCell 1 d) := by
  let f := spinPart v s
  let W := fermionLinks U
  let y := cellSite x 0
  let a := fun d => turn (transport W y (toCell 1 d)) (f (cellSite x d))
  have t (d : Fin 4 → Fin 3) : ∃ z : ℤ, (z=1 ∨ z= -1) ∧
      ‖a d-(z:ℝ) • f y‖^2 ≤ 4*cost c W f y (toCell 1 d) := by
    obtain ⟨z,h,e⟩ := walk c W f y (toCell 1 d)
    refine ⟨z,h,?_⟩
    unfold y at e
    rw [end_site] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hops d) (cost_nonneg _ _ _ _ _))
  choose z hz b using t
  have r := odd_row a (f y) z hz
  have m (d) : ‖a d‖=‖spinPart v s (cellSite x d)‖ := LinearIsometryEquiv.norm_map _ _
  simp only [m] at r
  simp only [a,y,W,f] at r
  rw [spin_row]
  refine r.trans ?_
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun d _ => b d)
  rw [← Finset.mul_sum] at p
  rw [mul_assoc (7200:ℝ)]
  simp only [a,y,W,f] at p
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left p (by norm_num))
  exact le_rfl

private lemma component (v : Component (N*3) → ℂ) (s : Fin 4) :
    ∑ y, ‖spinPart v s y‖^2 ≤
      180000 * ∑ x, ‖spinPart (blockGluino U *ᵥ v) s x‖^2 +
      2332800 * ∑ i, ∑ y, ‖spinPart (hopping c (fermionLinks U) i *ᵥ v-v) s y‖^2 := by
  have m (i y) : ‖spinPart (hopping c (fermionLinks U) i *ᵥ v-v) s y‖ =
      error c (fermionLinks U) (spinPart v s) y i := by
    rw [error,← hopping_apply]; rfl
  simp only [m]
  rw [sum]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun x _ => cell c U v s x
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [Finset.sum_comm]
  have p := Finset.sum_le_sum (s:=Finset.univ) fun d _ => centers c (fermionLinks U) (spinPart v s) d
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul] at p
  apply (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤7200*4)).trans
  push_cast
  exact le_of_eq (by ring)

private lemma split_sq {M : ℕ+} (v : Component M → ℂ) :
    sq v=∑ s, ∑ y, ‖spinPart v s y‖^2 := by
  simp only [sq,EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

/-- Volume-independent estimate for the actual unsigned average
and the actual signed differences, with an arbitrary seam. -/
theorem poincare (v : Component (N*3) → ℂ) :
    sq v ≤ 180000 * sq (blockGluino U *ᵥ v) +
      2332800 * ∑ i, sq (hopping c (fermionLinks U) i *ᵥ v-v) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun s _ => component c U v s
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  simp only [split_sq]
  rw [Finset.sum_comm (f:=fun i s => ∑ y, ‖spinPart (hopping c (fermionLinks U) i *ᵥ v-v) s y‖^2)]
  exact h

private lemma gradients {M : ℕ+} (cut : Lattice M) (V : GaugeField M) (v : Component M → ℂ)
    (p : ∀ y i j, i≠j → ‖adjoint (plaquette V y i j)-1‖ ≤ (1/2^27:ℝ)) :
    form' (overlap cut V) v=sq (overlap cut V *ᵥ v) ∧
    ∑ i, sq (hopping cut V i *ᵥ v-v) ≤
      (124/3)*(1/2^27)*sq v+80*sq (overlap cut V *ᵥ v) := by
  have r : Regular V := fun y i j n => (p y i j n).trans (by norm_num)
  letI : CStarAlgebra (FieldOp M) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom V cut (plaq_regular V r)
  have w : YM.CF.Lat.PlaqBound adjointHom V (1/2^27) := by
    intro x i j n
    have a := p x i j n
    convert a using 3
    change adjoint _=adjoint _
    congr 1
    simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
      YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
    rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
      show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
    simp only [plaquette,_root_.mul_inv_rev,mul_assoc]
    rfl
  let W := YM.CF.Lat.frame adjointHom V cut
  have g := W.gap (e:=1/2^27)
    (fun i j hij => YM.CF.Lat.shiftNear adjointHom V cut i j hij.ne (by norm_num) w)
  have l : ((1-31/2*(1/2^27):ℝ)^2) • (1 : FieldOp M) ≤ W.H^2 := by
    apply le_trans _ g
    exact smul_le_smul_of_nonneg_right (by norm_num) (by exact zero_le_one)
  have d := polar_energy W v s (by norm_num : (0:ℝ) ≤ 1-31/2*(1/2^27)) l
  unfold W at d
  rw [show (8/3:ℝ)*(1-(1-31/2*(1/2^27))) = 124/3*(1/2^27) by norm_num] at d
  have o := overlap_real (YM.CF.Lat.frame adjointHom V cut) s
  rw [overlap_is cut V r] at d o
  constructor
  · have a := congrArg (fun A => form' A v) o
    simp only [form'_add,form_smul,form_star,form_square] at a
    linarith
  · refine le_trans (le_of_eq ?_) d
    refine Finset.sum_congr rfl fun i _ => ?_
    change _=sq ((1-YM.CF.Lat.shift adjointHom V cut i) *ᵥ v)
    rw [shift_is,sub_mulVec,one_mulVec]
    simp only [sq,Pi.sub_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [norm_sub_rev]

private lemma scalar {X D Q : ℝ} (d : 0≤D) (q : 0≤Q)
    (e : X ≤ 180000*Q+2332800*(124/3*(1/2^27)*X+80*D)) :
    (1/2^30)*X ≤ D+Q := by
  linarith

/-- The two-link conversion uses a factor four for the loop and
a factor two for the adjoint representation. -/
lemma small (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    ∀ y i j, i≠j → ‖adjoint (plaquette (fermionLinks U) y i j)-1‖ ≤ 1/2^27 := by
  intro y i j n
  have a := adjoint_near (plaquette (fermionLinks U) y i j)
  change _ ≤ 2*size _ at a
  linarith [loop_size U h y n]

/-- On the kernel of the average, drop the last summand. The same
estimate controls the average-penalized fluctuation matrix. -/
theorem joint_gap (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30)
    (v : Component (N*3) → ℂ) :
    (1/2^30)*sq v ≤ form' (overlap c (fermionLinks U)) v + sq (blockGluino U *ᵥ v) := by
  obtain ⟨a,b⟩ := gradients c (fermionLinks U) v (small U h)
  rw [a]
  refine scalar (sq_nonneg' _) (sq_nonneg' _) ((poincare c U v).trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num))

lemma rect_square {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Q : Matrix m n ℂ) (v : n → ℂ) : form' (Qᴴ*Q) v=sq (Q *ᵥ v) := by
  rw [form',← mulVec_mulVec,dotProduct_mulVec,sq_eq,star_mulVec]

theorem penalty_gap (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    HasGap (1/2^30) (overlap c (fermionLinks U)+(blockGluino U)ᵀ*blockGluino U) := by
  intro v
  change _*sq v ≤ form' _ v
  rw [form'_add,← real,rect_square]
  exact joint_gap c U h v

end
end Paper.Center
