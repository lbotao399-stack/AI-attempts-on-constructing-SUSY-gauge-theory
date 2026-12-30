import FdHeatEnd
import FdEnergyStep
import ChVRead

/-! The range of every smooth energy power is a graph core. Heat regularization
removes any orthogonal vector without presupposing a smooth inverse. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues FieldReconstruction
namespace InsertionEstimate
variable {T : Theory}

def image (T : Theory) (m : ℕ) : Submodule ℂ T.H :=
  LinearMap.range (T.U.smooth.subtype.comp (T.U.energy m))

theorem symmetric (T : Theory) (m : ℕ) (u v : T.U.smooth) :
    ⟪(T.U.energy m u : T.H),(v : T.H)⟫_ℂ = ⟪(u : T.H),(T.U.energy m v : T.H)⟫_ℂ := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    rw [iterate m u,ih]
    simp only [PoincareRep.energy,pow_one,pow_succ' _ m,Module.End.mul_apply,
      LinearMap.add_apply,Module.End.one_apply,Submodule.coe_add,inner_add_left,inner_add_right,
      Energy.P_symm]

theorem increasing (s : T.U.SpectrumIn forwardCone) (m : ℕ) (v : T.U.smooth) :
    ‖(v : T.H)‖ ≤ ‖(T.U.energy m v : T.H)‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (gain s m v)

theorem image_stable (P : T.U.BorelCalculus) (m : ℕ) : SemigroupStable T P (image T m) := by
  rintro t ht _ ⟨v,rfl⟩
  refine ⟨warm P ht v,?_⟩
  change (T.U.energy m (warm P ht v) : T.H) = P.read (heat t) (T.U.energy m v : T.H)
  rw [heat_energy P ht]
  rfl

theorem image_dense (s : T.U.SpectrumIn forwardCone) (P : T.U.BorelCalculus) (m : ℕ) :
    Dense (image T m : Set T.H) := by
  have a : (image T m).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
    intro y hy
    have kill (t : ℝ) (ht : 0 < t) : P.read (heat t) y = 0 := by
      let v := warm P ht y
      have null (w : T.U.smooth) : ⟪(T.U.energy m w : T.H),(v : T.H)⟫_ℂ = 0 := by
        have e : (fun p => conj (heat t p)) = heat t := by funext p; simp only [heat,Complex.conj_ofReal]
        change ⟪(T.U.energy m w : T.H),P.read (heat t) y⟫_ℂ = 0
        have z := (Submodule.mem_orthogonal _ _).mp hy _
          (image_stable P m t ht (T.U.energy m w) ⟨w,rfl⟩)
        rw [P.star _ (heat_bdd ht.le),e] at z
        exact z
      have eq := null (T.U.energy m v)
      rw [symmetric] at eq
      have z := inner_self_eq_zero.mp eq
      have e := increasing s m v
      rw [z,norm_zero] at e
      exact norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
    have t : Tendsto (fun t : ℝ => P.read (heat t) y) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht using (kill t ht).symm)
    exact tendsto_nhds_unique (boundary P y) t
  intro y
  change y ∈ (image T m).topologicalClosure
  rw [a]
  exact Submodule.mem_top

theorem image_core (s : T.U.SpectrumIn forwardCone) (m : ℕ) :
    Core T ((image T m).comap T.U.smooth.subtype) := by
  obtain ⟨P⟩ := Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U s
  exact positive_graph P _ (image_dense s P m) (image_stable P m)

#print axioms InsertionEstimate.image
#print axioms InsertionEstimate.symmetric
#print axioms InsertionEstimate.increasing
#print axioms InsertionEstimate.image_stable
#print axioms InsertionEstimate.image_dense
#print axioms InsertionEstimate.image_core
end InsertionEstimate
