import Paper.Step01
import YM.CF.Lattice.Overlap
import YM.CF.Lattice.Local

/-! # Step 2: the overlap operator of the adjoint field

The definitions use only Mathlib and step 1. The proof uses the library in `YM/CF/Lattice`. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

/-- Sites of the periodic lattice with `N` points in each of four directions. -/
abbrev Lattice (N : ℕ+) := Fin 4 → ZMod N.val
/-- The unit step in direction `i`. -/
def unitStep {N : ℕ+} (i : Fin 4) : Lattice N := Pi.single i 1
/-- A lattice gauge field; `U (x,i)` belongs to the link from `x` to `x + unitStep i`. -/
abbrev GaugeField (N : ℕ+) := Lattice N × Fin 4 → SU2
/-- The product of the links around the square at `x` in the directions `i`, `j`. -/
def plaquette {N : ℕ+} (U : GaugeField N) (x : Lattice N) (i j : Fin 4) : SU2 :=
  U (x,i) * U (x+unitStep i,j) * (U (x,j) * U (x+unitStep j,i))⁻¹
/-- Every plaquette is close to one in the adjoint representation (operator norm). -/
def Regular {N : ℕ+} (U : GaugeField N) : Prop :=
  ∀ x i j, i ≠ j → ‖adjoint (plaquette U x i j) - 1‖ ≤ 1/60

/-- The hermitian Euclidean gamma matrices. -/
def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0,0,0,-I; 0,0,-I,0; 0,I,0,0; I,0,0,0], !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0],
    !![0,0,-I,0; 0,0,0,I; I,0,0,0; 0,-I,0,0], !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]]
/-- The chirality matrix. -/
def gammaFive : Matrix (Fin 4) (Fin 4) ℂ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
/-- Index of a field component: site, spin, colour. -/
abbrev Component (N : ℕ+) := Lattice N × Fin 4 × Fin 3
/-- Operators on lattice fields. -/
abbrev FieldOp (N : ℕ+) := Matrix (Component N) (Component N) ℂ
/-- A spin matrix acting at every site. -/
def onSpin {N : ℕ+} (S : Matrix (Fin 4) (Fin 4) ℂ) : FieldOp N :=
  of fun p q => if p.1 = q.1 then S p.2.1 q.2.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) p.2.2 q.2.2 else 0
/-- Covariant translation. Hops that leave the hyperplane `x i = cut i` have a minus sign, so the
field is antiperiodic. -/
noncomputable def hopping {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (i : Fin 4) : FieldOp N :=
  of fun p q => if p.1 + unitStep i = q.1 then
    (if p.1 i = cut i then -1 else 1) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (U (p.1,i)) p.2.2 q.2.2)
    else 0
/-- The Wilson operator with mass `-1`. -/
noncomputable def wilson {N : ℕ+} (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  -1 + ∑ i, ((1 - (1/2:ℝ) • (hopping cut U i + star (hopping cut U i))) +
    onSpin (gamma i) * ((1/2:ℝ) • (hopping cut U i - star (hopping cut U i))))
/-- The hermitian Wilson operator. -/
noncomputable def hermitianWilson {N : ℕ+} (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  onSpin gammaFive * wilson cut U
/-- The overlap operator `(1 + γ₅ sign H)/2`; `cfc` is the functional calculus of a hermitian matrix. -/
noncomputable def overlap {N : ℕ+} (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  (1/2:ℝ) • (1 + onSpin gammaFive * cfc Real.sign (hermitianWilson cut U))
/-- The largest coordinate distance on the periodic lattice. -/
def distance {N : ℕ+} (x y : Lattice N) : ℕ := Finset.univ.sup fun i => ((x-y) i).valMinAbs.natAbs

noncomputable section
open YM.CF YM.CF.Lat
attribute [local instance] opCStarAlgebra

/-- The adjoint representation as a homomorphism. -/
def adjointHom : SU2 →* UNI (Fin 3) where
  toFun g := ⟨adjoint g,adjoint_unitary g⟩
  map_one' := Subtype.ext adjoint_one
  map_mul' g h := Subtype.ext (adjoint_mul g h)

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

lemma plaq_regular (h : Regular U) : PlaqBound adjointHom U (1/60) := by
  intro x i j hij
  have := h x i j hij
  convert this using 3
  change adjoint _=adjoint _
  congr 1
  simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
    YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
  rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
    show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
  simp only [plaquette,_root_.mul_inv_rev,mul_assoc]; rfl

lemma spin_is (S : Op SpinIdx) : spin N (Fin 3) S=onSpin S := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp [spin,jump_apply,onSpin,Matrix.kroneckerMap_apply]
lemma shift_is (i : Fin 4) : shift adjointHom U cut i=hopping cut U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  change (if x+YM.Lattice.step i=y then (seam cut x i • color adjointHom (U (x,i))) (s,a) (t,b) else 0)=
    if x+unitStep i=y then _ else 0
  rfl
lemma wilson_is : (frame adjointHom U cut).H0=wilson cut U := by
  unfold WilsonFrame.H0 wilson WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
  change -1+∑ i, (1-(1/2:ℝ)•(shift adjointHom U cut i+star (shift adjointHom U cut i))+
    spin N (Fin 3) (gammaOp i)*((1/2:ℝ)•(shift adjointHom U cut i-star (shift adjointHom U cut i))))=_
  simp only [shift_is,spin_is]; rfl
lemma hermitian_is : (frame adjointHom U cut).H=hermitianWilson cut U := by
  unfold WilsonFrame.H hermitianWilson
  rw [wilson_is]
  change spin N (Fin 3) grading*_=_
  rw [spin_is]; rfl

lemma polarity_is {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Op n} (h : Safe A) :
    polarity A=cfc Real.sign A := by
  have e : A.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr h.self
  have s : A=spectral e.eigenvectorUnitary e.eigenvalues := e.spectral_theorem
  rw [e.cfc_eq]
  have p : polarity (spectral e.eigenvectorUnitary e.eigenvalues)=
      spectral e.eigenvectorUnitary (signRoles e.eigenvalues) := polarity_spectral _ _ (by rw [← s]; exact h)
  rw [← s] at p
  rw [p]
  have q : signRoles e.eigenvalues=Real.sign ∘ e.eigenvalues := by
    funext i
    have hi := h.eig_lower s i
    change (if 0<e.eigenvalues i then (1:ℝ) else -1)=Real.sign (e.eigenvalues i)
    split_ifs with g
    · rw [Real.sign_of_pos g]
    rw [Real.sign_of_neg]
    exact lt_of_le_of_ne (not_lt.mp g) (by intro z; rw [z] at hi; norm_num at hi)
  rw [q]; rfl
lemma overlap_is (h : Regular U) : (frame adjointHom U cut).overlap=overlap cut U := by
  unfold WilsonFrame.overlap overlap
  rw [polarity_is (band adjointHom U cut (plaq_regular U h)),hermitian_is]
  change (1/2:ℝ)•(1+spin N (Fin 3) grading*_)=_
  rw [spin_is]; rfl

lemma chirality_mul (A : FieldOp N) (p q) : ‖(onSpin gammaFive*A : FieldOp N) p q‖=‖A p q‖ := by
  have e : (onSpin gammaFive*A : FieldOp N) p q=gammaFive p.2.1 p.2.1*A p q := by
    rw [Matrix.mul_apply,Finset.sum_eq_single p]
    · simp [onSpin]
    · rintro ⟨y,t,b⟩ _ hn
      obtain ⟨x,s,a⟩ := p
      by_cases hx : x=y
      · by_cases ha : a=b
        · have hs : s≠t := by rintro rfl; exact hn (by rw [hx,ha])
          have : gammaFive s t=0 := by revert hs; fin_cases s <;> fin_cases t <;> simp [gammaFive]
          simp [onSpin,this]
        simp [onSpin,Matrix.one_apply_ne ha]
      simp [onSpin,hx]
    simp
  rw [e,norm_mul]
  have : ‖gammaFive p.2.1 p.2.1‖=1 := by
    generalize p.2.1=s; fin_cases s <;> simp [gammaFive]
  rw [this,one_mul]
lemma overlap_split : (frame adjointHom U cut).overlap=
    (1/2:ℝ)•(1-onSpin gammaFive)+onSpin gammaFive*projector (frame adjointHom U cut).H := by
  unfold WilsonFrame.overlap projector
  change (1/2:ℝ)•(1+spin N (Fin 3) grading*_)=_
  rw [spin_is]
  change (1/2:ℝ)•(1+onSpin gammaFive*_)=_
  rw [Matrix.mul_smul,mul_add,mul_one]; module
lemma entry_far (h : Regular U) (p q : Component N) (hd : 2 ≤ distance p.1 q.1) :
    ‖overlap cut U p q‖ ≤ 256*(511/512:ℝ)^(distance p.1 q.1/2-1) := by
  have hx : p.1≠q.1 := by
    intro e; rw [e] at hd; simp [distance] at hd
  have z : ((1/2:ℝ)•(1-onSpin gammaFive) : FieldOp N) p q=0 := by
    have : p≠q := fun e => hx (by rw [e])
    simp [onSpin,hx,Matrix.one_apply_ne this]
  rw [← overlap_is cut U h,overlap_split,Matrix.add_apply,z,zero_add,chirality_mul]
  refine (locality adjointHom cut U (plaq_regular U h) p q (distance p.1 q.1/2-1)).1 ?_
  change _<distance p.1 q.1
  omega
lemma entry_near (h : Regular U) (p q : Component N) : ‖overlap cut U p q‖ ≤ 2 := by
  rw [← overlap_is cut U h,overlap_split,Matrix.add_apply]
  have s := band adjointHom U cut (plaq_regular U h)
  have a : ‖((1/2:ℝ)•(1-onSpin gammaFive) : FieldOp N) p q‖ ≤ 1 := by
    obtain ⟨x,s,a⟩ := p; obtain ⟨y,t,b⟩ := q
    by_cases hx : x=y
    · subst hx
      by_cases ha : a=b
      · subst ha
        fin_cases s <;> fin_cases t <;> simp [onSpin,gammaFive,Matrix.one_apply] <;> norm_num
      simp [onSpin,Matrix.one_apply,ha]
    simp [onSpin,Matrix.one_apply,hx]
  have b : ‖projector (frame adjointHom U cut).H p q‖ ≤ 1 :=
    (norm_entry _ p q).trans (IsStarProjection.norm_le _ s.projection)
  refine (norm_add_le _ _).trans ?_
  rw [chirality_mul]; linarith
end

/-- **Step 2.** On a regular gauge field the hermitian Wilson operator is hermitian with
`‖H‖ ≤ 13` and `H² ≥ 1/2`, the overlap operator satisfies the exact chiral relation, and its entries decay exponentially.
The constants depend neither on the lattice size nor on the gauge field. -/
theorem step02 {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    (hermitianWilson cut U).IsHermitian ∧ ‖hermitianWilson cut U‖ ≤ 13 ∧
    (hermitianWilson cut U ^ 2 - (1/2:ℝ) • 1).PosSemidef ∧
    onSpin gammaFive * overlap cut U + overlap cut U * onSpin gammaFive =
      2 • (overlap cut U * onSpin gammaFive * overlap cut U) ∧
    ∀ p q, ‖overlap cut U p q‖ ≤ 300 * (511/512:ℝ) ^ (distance p.1 q.1 / 2) := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  have g := (YM.CF.Lat.frame adjointHom U cut).gw s
  have m := s.margin
  have a := s.self
  rw [overlap_is cut U h] at g
  have b := (YM.CF.Lat.frame adjointHom U cut).bounded
  rw [hermitian_is] at m a b
  have c : (YM.CF.Lat.frame adjointHom U cut).chir=onSpin gammaFive := spin_is YM.CF.grading
  rw [c] at g
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr a,b,Matrix.le_iff.mp m,by rw [g,two_smul],fun p q => ?_⟩
  by_cases hd : 2 ≤ distance p.1 q.1
  · refine (entry_far cut U h p q hd).trans ?_
    obtain ⟨k,hk⟩ : ∃ k, distance p.1 q.1/2=k+1 := ⟨distance p.1 q.1/2-1,by omega⟩
    rw [hk,Nat.add_sub_cancel,pow_succ]
    have : (0:ℝ)<(511/512)^k := by positivity
    linarith
  have : distance p.1 q.1/2=0 := by omega
  rw [this,pow_zero]
  linarith [entry_near cut U h p q]
end Paper
