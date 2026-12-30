import TwnMotion

/-!
# An adjoint test on word vectors identifies unbounded operators on the full smooth domain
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

variable {F G : Sector T} {U : F.H ≃ₗᵢ[ℂ] G.H}

theorem compare_vectors (h : LabelSpaces T) (f : Fields F.theory)
    (s : Sends F G U) {v : F.H} {w : G.H}
    (e : ∀ X, ⟪pkt F X,v⟫_ℂ = ⟪pkt G X,w⟫_ℂ) : U v = w := by
  have p : ∀ z, ⟪U z,U v⟫_ℂ = ⟪U z,w⟫_ℂ := by
    intro z
    refine (packet_dense h f).induction_on (p := fun y =>
      ⟪U y,U v⟫_ℂ = ⟪U y,w⟫_ℂ) z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    rw [U.inner_map_map]
    exact (e X).trans (by rw [← s X];rfl)
  exact ext_inner_left ℂ fun z => by simpa using p (U.symm z)

theorem transport_forms (h : LabelSpaces T) (f : Fields F.theory)
    (s : Sends F G U) {v y : F.H} {w z : G.H} (d : U v = w)
    (A : Combo T → Combo T) (c : ℂ)
    (a : ∀ X, ⟪pkt F X,y⟫_ℂ = c * ⟪pkt F (A X),v⟫_ℂ)
    (b : ∀ X, ⟪pkt G X,z⟫_ℂ = c * ⟪pkt G (A X),w⟫_ℂ) : U y = z := by
  apply compare_vectors h f s
  intro X
  rw [a,b,← s (A X),← d,U.inner_map_map]

theorem field_form (f : Fields F.theory) (V : T.L) (u : Test) (v : F.U.smooth) (X : Combo T) :
    ⟪pkt F X,(F.field V u v : F.H)⟫_ℂ =
      (1 : ℂ) * ⟪pkt F (op (T.star V) (Deriv.cj u) X),(v : F.H)⟫_ℂ := by
  unfold pkt
  rw [one_mul,vec_op]
  exact f.field_star V u (Deriv.cj u) (fun _ => rfl) v (vec F X)

theorem sends_fields (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (s : Sends F G U) (V : T.L) (u : Test)
    (v : F.U.smooth) (w : G.U.smooth) (d : U v = w) :
    U (F.field V u v) = G.field V u w :=
  transport_forms h f s d (op (T.star V) (Deriv.cj u)) 1 (field_form f V u v) (field_form g V u w)

theorem momentum_form (f : Fields F.theory) (μ : Fin 4) (v : F.U.smooth) (X : Combo T) :
    ⟪pkt F X,(F.U.P μ v : F.H)⟫_ℂ = (1 : ℂ) * ⟪pkt F (SectorCharge.dp μ X),(v : F.H)⟫_ℂ := by
  unfold pkt
  rw [one_mul,SectorCharge.dp_vec f]
  exact GoT.Energy.P_symm F.U μ v (vec F X)

theorem sends_momentum (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (s : Sends F G U) (μ : Fin 4)
    (v : F.U.smooth) (w : G.U.smooth) (d : U v = w) :
    U (F.U.P μ v) = G.U.P μ w :=
  transport_forms h f s d (SectorCharge.dp μ) 1 (momentum_form f μ v) (momentum_form g μ w)

theorem sends_energy (h : LabelSpaces T) (f : Fields F.theory) (g : Fields G.theory)
    (s : Sends F G U) (v : F.U.smooth) (w : G.U.smooth) (d : U v = w) (k : ℕ) :
    U (F.U.energy k v) = G.U.energy k w := by
  induction k with
  | zero => exact d
  | succ k i =>
    rw [Point.energy_succ,Point.energy_succ,Submodule.coe_add,Submodule.coe_add,map_add,i,
      sends_momentum h f g s 0 _ _ i]

#print axioms ReconstructedSectors.compare_vectors
#print axioms ReconstructedSectors.transport_forms
#print axioms ReconstructedSectors.field_form
#print axioms ReconstructedSectors.sends_fields
#print axioms ReconstructedSectors.momentum_form
#print axioms ReconstructedSectors.sends_momentum
#print axioms ReconstructedSectors.sends_energy
end ReconstructedSectors
