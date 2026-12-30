import SectorGap.PeriodScale
import LatticeDag.Witness.Corr
import LatticeDag.Split.Fields.PLimits

/-!
# The two sampling grids of a periodic observable

At fixed cutoff a periodic word only depends on finitely many derivatives
on the magnetic lattice and the lattice used for its centering. The
argument works for all ordered words, including the empty one.
-/

noncomputable section
namespace SectorGap.PeriodBaire
open Filter Topology Function GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Split XuGap.ActualFiniteSU2OverlapU01

variable {P : Programme} (X : Auxiliary P) (i N : ℕ) {k : ℕ} (V : Fin k → Label)

abbrev Slots :=
  (Site (2 * X.size N) ⊕ Site (P.tr.size i N)) ×
  ↥(Finset.univ.biUnion fun j => (X.R0.ren i N (V j)).support)

def sample : Test →ₗ[ℂ] Slots X i N V → ℂ where
  toFun f q := profile q.2.1 f (Sum.elim (X.pos N) (P.tr.pos i N) q.1)
  map_add' f g := by
    funext q
    rw [Compact.profile_add]
    rfl
  map_smul' c f := by
    funext q
    rw [Compact.profile_smul]
    rfl

/-- As in LatticeDag.Witness.Corr, by continuity of each profile. -/
theorem continuous_sample : Continuous (sample X i N V) := by
  have pc : ∀ γ : List (Fin 4), Continuous (profile γ) := fun γ => by
    induction γ with
    | nil => exact continuous_id
    | cons μ γ ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
  refine continuous_pi fun q => ?_
  exact ((BoundedContinuousFunction.continuous_eval_const
    (x := Sum.elim (X.pos N) (P.tr.pos i N) q.1)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp (pc q.2.1)

theorem same_field (j : Fin k) (f g : Test)
    (h : sample X i N V f = sample X i N V g) :
    X.field i N (V j) f = X.field i N (V j) g := by
  have slot (γ) (hγ : γ ∈ (X.R0.ren i N (V j)).support) :
      γ ∈ Finset.univ.biUnion (fun a => (X.R0.ren i N (V a)).support) :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hγ⟩
  have mag : Periodic.smear X N (X.R0.ren i N (V j)) f =
      Periodic.smear X N (X.R0.ren i N (V j)) g := by
    funext U
    unfold Periodic.smear Finsupp.sum
    refine Finset.sum_congr rfl fun y _ => congrArg ((P.tr.a N ^ 4 : ℂ) • ·) ?_
    refine Finset.sum_congr rfl fun γ hγ => ?_
    dsimp only
    rw [show profile γ f (X.pos N y) = profile γ g (X.pos N y) from
      congrFun h (Sum.inl y, ⟨γ, slot _ hγ⟩)]
  have cen : X.R0.smear i N (V j) f = X.R0.smear i N (V j) g := by
    funext U
    unfold Renormalization.smear Finsupp.sum
    refine Finset.sum_congr rfl fun y _ => congrArg ((P.tr.a N ^ 4 : ℂ) • ·) ?_
    refine Finset.sum_congr rfl fun γ hγ => ?_
    dsimp only
    rw [show profile γ f (P.tr.pos i N y) = profile γ g (P.tr.pos i N y) from
      congrFun h (Sum.inr y, ⟨γ, slot _ hγ⟩)]
  rw [Periodic.field_eq, Periodic.field_eq, mag, cen]

def word : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ where
  toFun := famP X i N k V
  map_update_add' f j x y := by convert (multiP X).addR i N k V f j x y
  map_update_smul' f j c x := by convert (multiP X).smulR i N k V f j c x

theorem continuous_word : Continuous (word X i N V) := by
  refine factor ChargeWitness.multi_continuous _ _ (continuous_sample X i N V) ?_
  intro f g h
  change famP X i N _ V f = famP X i N _ V g
  unfold famP Auxiliary.corr
  congr 1
  funext U
  rw [List.map_ofFn, List.map_ofFn]
  congr 2
  funext j
  exact congrFun (same_field X i N V j _ _ (h j)) U

#print axioms SectorGap.PeriodBaire.continuous_sample
#print axioms SectorGap.PeriodBaire.same_field
#print axioms SectorGap.PeriodBaire.continuous_word
end SectorGap.PeriodBaire
