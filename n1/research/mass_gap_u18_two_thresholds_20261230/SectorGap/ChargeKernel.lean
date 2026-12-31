import SectorGap.ProductDomain

/-!
# The joint kernel before any positive gap is used

If all four closed charges kill a vector then all their pairwise
compositions do as well. The Hamiltonian therefore kills it. The
forward spectrum and uniqueness of the invariant vacuum identify the
vector. This argument does not need an isolated spectral point.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap.Charges
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (X : ContinuumSector S L ι)

theorem origin (x : H) (a : x ∈ (translationOp X 0)†.domain)
    (zero : (translationOp X 0)† ⟨x,a⟩ = 0) : x = S.cut 0 x := by
  have t := S.cut_tendsto x
  apply tendsto_nhds_unique t
  refine (((S.cut 0).continuous.tendsto _).comp t).congr' (Eventually.of_forall fun n => ?_)
  have k : (X.fields.susy.P 0 (cutVector X n x) : H) = 0 := by
    rw [cut_momentum X 0 a,zero,map_zero]
  have h : S.HP n (cutVector X n x) = 0 := by
    rw [← (X.generators 0).energy _ (Nat.cast_nonneg n),k,map_zero]
  have e := S.cut_kernel (Nat.cast_nonneg n) (cutVector X n x) h
  rw [show S.cut n (cutVector X n x) = (cutVector X n x : H) from
    X.energy.core_fixed (Nat.cast_nonneg n) x] at e
  exact e.symm

theorem no_gap_kernel (x : H) : Graph X x 0 ↔
    x = ⟪(X.fields.vacuum : H),x⟫_ℂ • (X.fields.vacuum : H) := by
  constructor
  · intro a
    have zero : Graph X 0 0 := by
      have e := core X 0
      simpa only [map_zero,Submodule.coe_zero,Pi.zero_def] using e
    have g : Twice X x 0 0 := ⟨a, fun _ _ => zero⟩
    have p := product_cost X g
    have z : (translationOp X 0)† ⟨x,time_of_twice X g⟩ = 0 := by
      rw [show squares (0 : FourValues (FourValues H)) = 0 by simp [squares,total,normSum]] at p
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp p.symm).resolve_left (by norm_num)))
    exact (origin X x _ z).trans
      (S.vacuum_projection X.fields.vacuum X.fields.normalized X.ground X.unique x)
  · intro eq
    let v := ⟪(X.fields.vacuum : H),x⟫_ℂ • X.fields.vacuum
    have h : (v : H) = x := eq.symm
    have t : (fun i b => (axis X.fields.susy i (phase b) v : H)) = 0 := by
      funext i b
      change (axis X.fields.susy i (phase b) v : H) = 0
      simp [v,vacuum]
    have e := core X v
    rw [h,t] at e
    exact e

end SectorGap.Charges

#print axioms SectorGap.Charges.origin
#print axioms SectorGap.Charges.no_gap_kernel
