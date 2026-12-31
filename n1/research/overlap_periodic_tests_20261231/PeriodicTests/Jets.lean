import PeriodicTests.Finite
import LatticeDag.Split.Fields.PLimits
import LatticeDag.Split.Fields.Glue2

/-! The fixed periodic reading sees both lattices, including the mean subtracted on A. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.Compact

variable {P : Programme} (X : Auxiliary P) (i N : ℕ) {k : ℕ} (V : Fin k → Label)

abbrev Samples := (Site (2 * X.size N) ⊕ Site (P.tr.size i N)) ×
  ↥(Finset.univ.biUnion fun j => (X.R0.ren i N (V j)).support)

def jets : Test →ₗ[ℂ] (Samples X i N V → ℂ) where
  toFun f q := profile q.2.1 f (Sum.elim (X.pos N) (P.tr.pos i N) q.1)
  map_add' f g := by funext q; simp only [profile_add, SchwartzMap.add_apply, Pi.add_apply]
  map_smul' c f := by funext q; simp only [profile_smul, SchwartzMap.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem jets_continuous : Continuous (jets X i N V) := by
  have pc : ∀ γ : List (Fin 4), Continuous (profile γ) := fun γ => by
    induction γ with
    | nil => exact continuous_id
    | cons μ γ ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
  exact continuous_pi fun q => ((BoundedContinuousFunction.continuous_eval_const
    (x := Sum.elim (X.pos N) (P.tr.pos i N) q.1)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp (pc q.2.1)

theorem field_eq_of_jets {f g : Test} (h : jets X i N V f = jets X i N V g) (j : Fin k) :
    X.field i N (V j) f = X.field i N (V j) g := by
  have same (γ) (hγ : γ ∈ (X.R0.ren i N (V j)).support) (x) :
      profile γ f (Sum.elim (X.pos N) (P.tr.pos i N) x) =
      profile γ g (Sum.elim (X.pos N) (P.tr.pos i N) x) :=
    congrFun h (x, ⟨γ, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hγ⟩⟩)
  have mean : X.R0.smear i N (V j) f = X.R0.smear i N (V j) g := by
    funext U
    unfold Renormalization.smear Finsupp.sum
    refine Finset.sum_congr rfl fun x _ => congrArg (_ • ·) (Finset.sum_congr rfl fun γ hγ => ?_)
    exact congrArg (· • _) (same γ hγ (.inr x))
  funext U
  unfold Auxiliary.field Finsupp.sum
  rw [mean]
  apply congrArg (· - _)
  refine Finset.sum_congr rfl fun y _ => congrArg (_ • ·) (Finset.sum_congr rfl fun γ hγ => ?_)
  exact congrArg (· • _) (same γ hγ (.inl y))

theorem corr_continuous : Continuous ((multiP X).map i N V) := by
  refine finite_continuous (jets X i N V) (jets_continuous X i N V) _ fun f g h => ?_
  change famP X i N k V f = famP X i N k V g
  simp only [famP, Auxiliary.corr, List.map_ofFn, Function.comp_def]
  have e : (fun j => X.field i N (V j) (f j)) = fun j => X.field i N (V j) (g j) :=
    funext fun j => field_eq_of_jets X i N V (h j) j
  exact congrArg (fun B : Fin k → Config (X.size N) → Obs (X.size N) =>
    Magnetic.expect (P.tr.β i N) 0 fun U => (List.ofFn fun j => B j U).prod) e

end PeriodicTests

#print axioms PeriodicTests.jets_continuous
#print axioms PeriodicTests.field_eq_of_jets
#print axioms PeriodicTests.corr_continuous
