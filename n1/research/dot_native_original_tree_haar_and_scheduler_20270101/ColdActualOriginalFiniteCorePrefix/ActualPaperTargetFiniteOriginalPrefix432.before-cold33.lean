import ActualPortTargetCFCMarkedCorrelation432
import ActualPortMarkedBilinearLiteral432
import Mathlib.Data.Real.Sign

/-! Exact literal definitions from the original pinned Paper.Step01,
Step02, Symmetry, Functional, Haar and Target sources. This separate
native declaration-prefix module intentionally does NOT coimport the
full original Paper modules, which have a heavy unrelated proof closure.
All physical finite definitions keep their original names and bodies. -/
namespace Paper
open Matrix Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap InnerProductSpace Matrix.Norms.L2Operator Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
/-- The gauge group. -/
abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ
/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]
/-- The adjoint representation in the basis of the Pauli matrices: `g σ_b g⁻¹ = ∑ a, Ad(g)_{ab} σ_a`. -/
noncomputable def adjoint (g : SU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun a b => (1/2) * trace (pauli a * (g.val * pauli b * star g.val))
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
/-- The charge conjugation matrix. -/
def chargeConj : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]
/-- The site `2x+1` of the lattice with twice as many points in each direction. -/
def fineSite {N : ℕ+} (x : Lattice N) : Lattice (N*2) := fun i => ((2*(x i).val+1 : ℕ) : ZMod (N*2 : ℕ+).val)
/-- The link of the fermion: the product of the two gauge links from `2x+1` to `2x+3`. -/
def fermionLinks {N : ℕ+} (U : GaugeField (N*2)) : GaugeField N :=
  fun e => U (fineSite e.1,e.2) * U (fineSite e.1+unitStep e.2,e.2)
instance : ContinuousInv SU2 := ⟨by
  have : Continuous fun g : SU2 => star g.val := continuous_subtype_val.star
  exact this.subtype_mk _⟩
instance : IsTopologicalGroup SU2 where
instance : CompactSpace SU2 := by
  refine isCompact_iff_compactSpace.mp ?_
  have k : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, A i j ∈ Metric.closedBall (0:ℂ) 1} := by
    have := isCompact_univ_pi (X:=fun _ : Fin 2 => Fin 2 → ℂ) (s:=fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 1)
      fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine Eq.mp (congrArg IsCompact ?_) this
    ext A
    exact ⟨fun h i j => h i trivial j trivial,fun h i _ j _ => h i j⟩
  refine k.of_isClosed_subset ?_ ?_
  · have e : (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))={A | A*star A=1} ∩ {A | A.det=1} := by
      ext A; simp [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
    rw [e]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  · intro A hA i j
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp hA).1 i j
instance : SecondCountableTopology SU2 :=
  inferInstanceAs (SecondCountableTopology {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))})
noncomputable instance : MeasurableSpace SU2 := borel _
instance : BorelSpace SU2 := ⟨rfl⟩

/-- The normalized invariant measure on `SU(2)`. -/
noncomputable def haar : Measure SU2 := Measure.haarMeasure ⊤
instance : haar.IsHaarMeasure := by unfold haar; infer_instance
instance : IsProbabilityMeasure haar := ⟨by
  have := Measure.haarMeasure_self (K₀:=(⊤ : TopologicalSpace.PositiveCompacts SU2))
  simpa [haar] using this⟩
/-- The product of the invariant measures on the links. -/
noncomputable def gaugeMeasure (N : ℕ+) : Measure (GaugeField N) := Measure.pi fun _ => haar
instance (N : ℕ+) : NeZero N.val := ⟨N.pos.ne'⟩
instance (N : ℕ+) : IsProbabilityMeasure (gaugeMeasure N) := by unfold gaugeMeasure; infer_instance
instance (N : ℕ+) : (gaugeMeasure N).IsOpenPosMeasure := by unfold gaugeMeasure; infer_instance
/-- The Grassmann algebra generated by the gluino components. -/
abbrev Grassmann (N : ℕ+) := ExteriorAlgebra ℂ (Component N → ℂ)
/-- The generator that belongs to one component of the gluino field. -/
def gluino {N : ℕ+} (p : Component N) : Grassmann N := ExteriorAlgebra.ι ℂ (Pi.single p 1)
/-- The Berezin integral: the coefficient of the product of all generators. -/
def berezin {N : ℕ+} : Grassmann N →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun k => if h : Fintype.card (Component N) = k then
    (Pi.basisFun ℂ (Component N)).det.domDomCongr ((Fintype.equivFin (Component N)).trans (finCongr h)) else 0
/-- `exp (½ λᵀ M λ)`. The series is finite. -/
def gaussian {N : ℕ+} (M : FieldOp N) : Grassmann N :=
  ∑ k ∈ Finset.range (Fintype.card (Component N) + 1), (k.factorial : ℂ)⁻¹ •
    ((1/2 : ℂ) • ∑ p, ∑ q, M p q • (gluino p * gluino q)) ^ k
/-- A factor for each plaquette that vanishes when the plaquette is not close to one. It is a smooth function of the
trace, hence invariant under conjugation. -/
structure IsCutoff (c : SU2 → ℝ) : Prop where
  smooth : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ g, c g = k (trace g.val).re
  nonneg : ∀ g, 0 ≤ c g
  one : 0 < c 1
  small : ∀ g, c g ≠ 0 → ‖g.val - 1‖ ≤ 1/1000
/-- The Wilson weight `∏ₚ exp (β/2 · tr Uₚ) c(Uₚ)` with `β = 4/g²`. -/
def wilsonWeight {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) : ℝ :=
  ∏ p : Lattice N × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (plaquette U p.1 p.2.1 p.2.2).val).re) * c (plaquette U p.1 p.2.1 p.2.2) else 1
/-- The integral over the gauge field and the massless gluino. The gluino changes sign across the hyperplanes `xᵢ = N/2`,
which are opposite to the origin. -/
def latticeIntegral {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (F : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U, wilsonWeight β c U *
    berezin (gaussian (onSpin chargeConj * overlap (fun _ => ((N.val/2 : ℕ) : ZMod N.val)) (fermionLinks U)) * F U) ∂gaugeMeasure (N*2)
/-- The normalized expectation value. -/
def expectation {N : ℕ+} (β : ℝ) (c : SU2 → ℝ) (F : GaugeField (N*2) → Grassmann N) : ℂ :=
  latticeIntegral β c F / latticeIntegral (N:=N) β c fun _ => 1

/-- The local fields of the theorem: the two chiral gluino bilinears `λᵀ C P λ`, with `P = (1 ± γ₅)/2`, and the products
`F_{ρσ} λ_α` of field strength and gluino. The supercurrent is a combination of the latter. -/
inductive Field
  | bilinear (upper : Bool)
  | strength (ρ σ α : Fin 4)
  deriving DecidableEq, Fintype
/-- `F λ` is fermionic. -/
def Field.fermionic : Field → Prop
  | bilinear _ => False
  | strength _ _ _ => True
/-- Color component `a` of the field strength at a gluino site, from one plaquette. -/
def fieldStrength {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (ρ σ : Fin 4) (a : Fin 3) : ℂ :=
  trace (pauli a * (plaquette U (fineSite x) ρ σ).val) / (2*I)
/-- The lattice version of each field. The constant `6` comes from the average over the auxiliary Gaussian field.
With it subtracted, the lattice expectation value of each bilinear is zero, for the periods and gauge fields of
`Paper.step11`. -/
def latticeField {N : ℕ+} (x : Lattice N) (U : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => ∑ α, ∑ β, ∑ a,
      (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β • (gluino (x,α,a) * gluino (x,β,a)) - 6 • 1
  | .strength ρ σ α => ∑ a, fieldStrength U x ρ σ a • gluino (x,α,a)

/-- Space-time. -/
abbrev Space := EuclideanSpace ℝ (Fin 4)
/-- The point of space-time that belongs to a site, for lattice spacing `a`. The origin is in the middle. -/
def position {N : ℕ+} (a : ℝ) (x : Lattice N) : Space := WithLp.toLp 2 fun i => a * ((x i).valMinAbs : ℝ)
/-- The correlation of `k` lattice fields with renormalization matrix `Z`, integrated against `f`. -/
def latticeCorrelation {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field)
    (f : (Fin k → Space) → ℂ) : ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
    expectation β c fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod

end
noncomputable section
open YM.CF YM.CF.Lat
attribute [local instance] opCStarAlgebra
theorem adjoint_unitary (g:SU2):adjoint g∈unitaryGroup (Fin 3) ℂ:=by
  have h:=actualPortTargetMatrixAdjointLiteral432 g
  change (actualPortTargetMatrixAdjointHom432 g).val=adjoint g at h
  rw [←h]
  exact (actualPortTargetMatrixAdjointHom432 g).property
theorem adjoint_one:adjoint 1=1:=by
  have h:=actualPortTargetMatrixAdjointLiteral432 (1:SU2)
  change (actualPortTargetMatrixAdjointHom432 1).val=adjoint 1 at h
  rw [←h,map_one]
  rfl
theorem adjoint_mul (g h:SU2):adjoint (g*h)=adjoint g*adjoint h:=by
  have h1:=actualPortTargetMatrixAdjointLiteral432 g
  have h2:=actualPortTargetMatrixAdjointLiteral432 h
  have h3:=actualPortTargetMatrixAdjointLiteral432 (g*h)
  change (actualPortTargetMatrixAdjointHom432 g).val=adjoint g at h1
  change (actualPortTargetMatrixAdjointHom432 h).val=adjoint h at h2
  change (actualPortTargetMatrixAdjointHom432 (g*h)).val=adjoint (g*h) at h3
  rw [←h3,←h1,←h2,map_mul]
  rfl
/-- The adjoint representation as a homomorphism. -/
def adjointHom : SU2 →* UNI (Fin 3) where
  toFun g := ⟨adjoint g,adjoint_unitary g⟩
  map_one' := Subtype.ext adjoint_one
  map_mul' g h := Subtype.ext (adjoint_mul g h)

section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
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

end
end
end Paper

namespace Paper
open YM YM.CF YM.CF.Lat Matrix MeasureTheory
noncomputable section
theorem actualPaperPauliDefEq432 : actualPortTargetPauli432=pauli := rfl
theorem actualPaperAdjointDefEq432 (g:SU2):actualPortTargetAdjoint432 g=adjoint g:=rfl
theorem actualPaperHaarDefEq432 : actualPortTargetHaarLight432=haar:=rfl
theorem actualPaperGaugeMeasureDefEq432 (N:ℕ+):actualPortTargetGaugeMeasureLight432 N=gaugeMeasure N:=rfl
theorem actualPaperFineLinksDefEq432 {N:ℕ+}(U:GaugeField (N*2)):actualPortTargetFineLink432 U=fermionLinks U:=rfl
theorem actualPaperWilsonWeightDefEq432 {N:ℕ+}(β:ℝ)(c:SU2→ℝ)(U:GaugeField N):actualPortTargetWilsonWeight432 β c U=wilsonWeight β c U:=rfl
end
end Paper
#print axioms Paper.adjoint_unitary
#print axioms Paper.adjoint_one
#print axioms Paper.adjoint_mul
#print axioms Paper.hermitian_is
#print axioms Paper.actualPaperGaugeMeasureDefEq432


/-! Direct original Paper.Step02 names, not a prefix, for the matrix
CFC overlap already proved on the exact physical frame. This is a
small original alias module, separate from the heavy marked source. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPaperTargetMatrixAdjointHom432:
    actualPortTargetMatrixAdjointHom432=adjointHom:=by
  ext g : 1
  apply Subtype.ext
  exact (actualPortTargetMatrixAdjointLiteral432 g).trans (actualPaperAdjointDefEq432 g)

theorem actualPaperTargetCFCOverlapDefEq432 {N:Side}(d:Lattice N)(V:GaugeField N):
    actualPortMatrixCFCOverlap432 d V=overlap d V:=by
  unfold actualPortMatrixCFCOverlap432 overlap
  rw [actualPaperTargetMatrixAdjointHom432,hermitian_is,spin_is]
  rfl

theorem actualPaperTargetCFCChargeDefEq432 (N:Side):
    spin N (Fin 3) actualPortTargetChargeLight432=onSpin chargeConj:=by
  rw [spin_is]
  rfl

theorem actualPaperTargetCFCGrassDefEq432 {N:Side}(A:Op (Tx N (Fin 3))):
    actualPortGrassGaussian432 A=gaussian A:=rfl

theorem actualPaperTargetCFCBerezinDefEq432 {N:Side}:
    (actualPortBerezinLight432:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ)=berezin:=rfl

end
end Paper
#print axioms Paper.actualPaperTargetMatrixAdjointHom432
#print axioms Paper.actualPaperTargetCFCOverlapDefEq432
#print axioms Paper.actualPaperTargetCFCChargeDefEq432
#print axioms Paper.actualPaperTargetCFCGrassDefEq432
#print axioms Paper.actualPaperTargetCFCBerezinDefEq432


/-! Literal direct Paper.Target label and local field equality for the
previous exact ordinary finite marked basis transport. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1200000

def actualPaperFieldEquiv432 : ActualPortFieldLight432 ≃ Field where
  toFun
    | .bilinear u=>.bilinear u
    | .strength rho sigma alpha=>.strength rho sigma alpha
  invFun
    | .bilinear u=>.bilinear u
    | .strength rho sigma alpha=>.strength rho sigma alpha
  left_inv x:=by cases x <;> rfl
  right_inv x:=by cases x <;> rfl

theorem actualPaperChargeLiteral432 : actualPortTargetChargeLight432=chargeConj:=rfl
theorem actualPaperGradingLiteral432 : grading=gammaFive:=rfl
theorem actualPaperStrengthLiteral432 {N:Side}
    (U:GaugeField (N*2))(x:Lattice N)(rho sigma:Fin 4)(a:Fin 3):
    actualPortTargetStrengthLight432 U x rho sigma a=fieldStrength U x rho sigma a:=rfl

theorem actualPaperLocalTargetField432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:GaugeField (N*2))(x:Lattice N)(l:ActualPortFieldLight432):
    actualPortLocalTargetField432 U x l=
      latticeField x U (actualPaperFieldEquiv432 l) := by
  cases l with
  | bilinear u=>
    unfold actualPortLocalTargetField432
    rw [actualPortMarkedBilinearLiteral432]
    unfold actualPortBilinearSpin432 actualPaperFieldEquiv432 latticeField
    rw [actualPaperChargeLiteral432,actualPaperGradingLiteral432]
    simp only [Matrix.one_apply,ite_mul,one_mul,mul_one,mul_zero,ite_smul,
      zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  | strength rho sigma alpha =>
    unfold actualPortLocalTargetField432
    simp only [actualPaperStrengthLiteral432]
    rfl

end
end Paper
#print axioms Paper.actualPaperChargeLiteral432
#print axioms Paper.actualPaperGradingLiteral432
#print axioms Paper.actualPaperStrengthLiteral432
#print axioms Paper.actualPaperLocalTargetField432


/-! Actual imported Paper.Target.latticeIntegral and expectation, at
the literal original opposite-site AP cut. The independent normalized
matrix CFC theorem is reused via exact original-name aliases. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset MeasureTheory
open scoped Classical BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

def actualPaperOppositeCut432 (N:Side):Lattice N :=
  fun _=>((N.val/2:ℕ):ZMod N.val)

theorem actualPaperTargetCFCMarkedOriginalIntegral432 {N:Side}
    [LinearOrder (Tx N (Fin 3))]
    (β r:ℝ)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    actualPortTargetCFCMarkedIntegral432 β r (actualPaperOppositeCut432 N) Z w=
      latticeIntegral β (actualPaperSmoothRadiusCutoff432 r)
        (fun V=>actualPortTargetWord432 V Z w):=by
  unfold actualPortTargetCFCMarkedIntegral432 latticeIntegral
  dsimp only
  rw [actualPaperGaugeMeasureDefEq432]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro V
  dsimp only
  rw [actualPaperWilsonWeightDefEq432,actualPaperTargetCFCChargeDefEq432,
    actualPaperTargetCFCOverlapDefEq432,actualPaperFineLinksDefEq432,
    actualPaperTargetCFCGrassDefEq432,actualPaperTargetCFCBerezinDefEq432]
  rfl

theorem actualPaperTargetCFCMarkedOriginalExpectation432 {N:Side}
    [LinearOrder (Tx N (Fin 3))]
    (β r:ℝ)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    actualPortTargetCFCMarkedIntegral432 β r (actualPaperOppositeCut432 N) Z w /
      actualPortTargetCFCMarkedIntegral432 β r (actualPaperOppositeCut432 N) Z []=
      expectation β (actualPaperSmoothRadiusCutoff432 r)
        (fun V=>actualPortTargetWord432 V Z w):=by
  rw [actualPaperTargetCFCMarkedOriginalIntegral432,actualPaperTargetCFCMarkedOriginalIntegral432]
  unfold expectation
  simp [actualPortTargetWord432]

end
end Paper
#print axioms Paper.actualPaperTargetCFCMarkedOriginalIntegral432
#print axioms Paper.actualPaperTargetCFCMarkedOriginalExpectation432


/-! Direct original latticeCorrelation with its original field labels, Z
and opposite AP cut. The finite correlation prefix now binds to the
literal original target declaration rather than a parallel formula. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def actualPaperLiftZ432 (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ):
    Matrix Field Field ℂ :=
  fun l m=>Z (actualPaperFieldEquiv432.symm l) (actualPaperFieldEquiv432.symm m)

theorem actualPaperLiftZField432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (V:GaugeField (N*2))(x:Lattice N)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (l:ActualPortFieldLight432):
    (∑ m,Z l m • actualPortLocalTargetField432 V x m)=
      ∑ p,actualPaperLiftZ432 Z (actualPaperFieldEquiv432 l) p • latticeField x V p:=by
  have h:=actualPaperFieldEquiv432.sum_comp
    (fun p=>actualPaperLiftZ432 Z (actualPaperFieldEquiv432 l) p • latticeField x V p)
  rw [←h]
  apply Finset.sum_congr rfl
  intro m _
  simp [actualPaperLiftZ432,actualPaperLocalTargetField432]

theorem actualPaperTargetWordOriginal432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (V:GaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    actualPortTargetWord432 V Z w=
      (w.map fun e=>∑ p,actualPaperLiftZ432 Z (actualPaperFieldEquiv432 e.2) p • latticeField e.1 V p).prod:=by
  unfold actualPortTargetWord432
  congr 1
  apply List.map_congr_left
  intro e _
  exact actualPaperLiftZField432 V e.1 Z e.2

theorem actualPaperTargetPositionOriginal432 {N:Side}(a:ℝ)(x:Site N):
    actualPortPositionPrefix432 a x=position a x:=rfl

theorem actualPaperTargetCFCCorrelationOriginal432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (a β r:ℝ)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    {k:ℕ}(l:Fin k→ActualPortFieldLight432)(f:(Fin k→Space)→ℂ):
    actualPortTargetCFCMarkedCorrelation432 a β r (actualPaperOppositeCut432 N) Z l f=
      latticeCorrelation a β (actualPaperSmoothRadiusCutoff432 r) (actualPaperLiftZ432 Z)
        (actualPaperFieldEquiv432 ∘ l) f:=by
  unfold actualPortTargetCFCMarkedCorrelation432 latticeCorrelation
  apply Finset.sum_congr rfl
  intro x _
  rw [actualPaperTargetCFCMarkedOriginalExpectation432]
  simp only [actualPaperTargetPositionOriginal432,Function.comp_apply]
  congr 2
  funext V
  rw [actualPaperTargetWordOriginal432,List.map_ofFn]
  rfl

end
end Paper
#print axioms Paper.actualPaperLiftZField432
#print axioms Paper.actualPaperTargetWordOriginal432
#print axioms Paper.actualPaperTargetPositionOriginal432
#print axioms Paper.actualPaperTargetCFCCorrelationOriginal432
