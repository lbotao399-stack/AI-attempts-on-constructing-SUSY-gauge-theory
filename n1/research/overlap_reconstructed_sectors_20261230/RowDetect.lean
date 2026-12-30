import RowAgree

/-!
# Detecting scalar fields with two vectors from one countable dense family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {F : Sector T}

theorem vanishing_row (F : Sector T) (V : T.L) (c : ℂ) (j : Sample T) :
    sampleValue F j (V,c) = 0 ↔
      ⟪pkt F j.2.1,(F.field V j.1 (vec F j.2.2) : F.H)⟫_ℂ =
      ⟪pkt F j.2.1,(c * smearMass j.1) • pkt F j.2.2⟫_ℂ := by
  rw [inner_smul_right]
  exact sub_eq_zero

theorem detects (h : LabelSpaces T) {A : Set (Sample T)}
    (k : Separates T (fun j : A => sampleValue F j.val)) : NoNumber F.theory := by
  intro V c i
  refine (finite_iff h _).mp k V c fun j => (vanishing_row F V c _).mpr ?_
  have y : F.field V j.val.1 (vec F j.val.2.2) =
      (c * smearMass j.val.1) • vec F j.val.2.2 := i _ _
  rw [y,Submodule.coe_smul]
  rfl

theorem sample_family (h : LabelSpaces T) :
    ∃ D : Set (Combo T), D.Countable ∧ D ⊆ cpt T ∧
      ∀ K : Sector T, Fields K.theory → DenseRange (fun X : D => pkt K X.val) := by
  obtain ⟨D,c,a,d⟩ := countableWords T h
  refine ⟨D,c,a,fun K f => Metric.denseRange_iff.mpr fun v s s0 => ?_⟩
  obtain ⟨w,hw⟩ := Recon.AlgProof.smooth_dense (T := K.theory) v (half_pos s0)
  obtain ⟨X,x,u⟩ := d K f w 0 _ (half_pos s0)
  have i : ‖(w : K.H) - pkt K X‖ < s/2 := by
    simpa [PoincareRep.energy,pkt] using u
  refine ⟨⟨X,x⟩,?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub v (w : K.H) (pkt K X)).trans_lt
    ((add_lt_add hw i).trans_eq (add_halves s))

theorem scalar_domain (f : Fields F.theory) {D : Set (Combo T)}
    (d : DenseRange (fun X : D => pkt F X.val)) (V : T.L) (u : Test) (z : ℂ)
    (e : ∀ X Y : D, ⟪pkt F X.val,(F.field V u (vec F Y.val) : F.H)⟫_ℂ =
      ⟪pkt F X.val,z • pkt F Y.val⟫_ℂ) (v : F.U.smooth) :
    F.field V u v = z • v := by
  have ext {a b : F.H} (i : ∀ X : D, ⟪pkt F X.val,a⟫_ℂ = ⟪pkt F X.val,b⟫_ℂ) : a = b := by
    apply ext_inner_left ℂ
    intro w
    exact d.induction_on (p := fun y => ⟪y,a⟫_ℂ = ⟪y,b⟫_ℂ)
      w (isClosed_eq (by fun_prop) (by fun_prop)) i
  apply Subtype.ext
  apply ext
  intro X
  let Z := F.field (T.star V) (Deriv.cj u) (vec F X.val)
  have r (w : F.U.smooth) :
      ⟪pkt F X.val,(F.field V u w : F.H)⟫_ℂ = ⟪(Z : F.H),(w : F.H)⟫_ℂ :=
    f.field_star V u (Deriv.cj u) (fun _ => rfl) w (vec F X.val)
  rw [r,Submodule.coe_smul]
  exact d.induction_on (p := fun y => ⟪(Z : F.H),y⟫_ℂ = ⟪pkt F X.val,z • y⟫_ℂ)
    (v : F.H) (isClosed_eq (by fun_prop) (by fun_prop)) fun Y =>
      (r (vec F Y.val)).symm.trans (e X Y)

#print axioms ReconstructedSectors.vanishing_row
#print axioms ReconstructedSectors.detects
#print axioms ReconstructedSectors.sample_family
#print axioms ReconstructedSectors.scalar_domain
end ReconstructedSectors
