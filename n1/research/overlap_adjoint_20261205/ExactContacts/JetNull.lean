import ExactContacts.JetRelation

/-!
# Exact reduction of the null relations to single insertions

There is no premise on the limiting label map. The equality is on
both unmodified lattice functionals. Neither convergence nor division
by a limiting correlation is used in eliminating the derivatives.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi TotalJets
namespace ExactContacts.Jet

variable {P : Programme} (X : Auxiliary P)

def Transfers (X : Auxiliary P) : Prop :=
  ∀ (s : Selection P.R) (q e : ℕ → ℕ), EnergyZero (P.limit s).T →
    StrictMono q → StrictMono e → Converges X s q e → ∀ V : Label,
    (∀ (u v : Xi.Word Label) (f : Test), SepA (tests u ++ f :: tests v) →
      Tiny fun i N => corr0 X (s.p (q i)) (s.c (e N)) (u ++ (V,f) :: v)) →
    ∀ (u v : Xi.Word Label) (f : Test), SepP X.d (tests u ++ f :: tests v) →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (u ++ (V,f) :: v)

theorem transfers_of_null (h : Recon.NullOnP X) : Transfers X := by
  intro s q e z a b c V t u v f d
  have g := h s q e z a b c [(V,[])] (fun l w g m => by
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Recon.dirs,
      List.foldr_nil] using t l w g m) u v f d
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Recon.dirs,
    List.foldr_nil] using g

theorem null_iff (r : Regular X.R0) : Recon.NullOnP X ↔ Transfers X := by
  refine ⟨transfers_of_null X,?_⟩
  intro h s q e z a b c d t u v f k
  have g := h s q e z a b c (combine d) (fun l w j m =>
    (t l w j m).congr fun i N => one_A _ _ _ _ r d j) u v f k
  exact g.congr fun i N => (one_P _ _ _ _ r d f).symm

theorem periodic (r : Regular X.R0) (o : Selection P.R → Construct.Moves)
    (G : Selection P.R → FieldNodes.Points) :
    Split.PeriodicDerivative X ⟨opsOf (physical P o),G⟩ := by
  intro _ _ _ _ s q e _ _ _ _ u v V μ f _
  apply Split.Tiny.zero.congr
  intro i N
  exact (neg_add_cancel _).symm.trans
    (congrArg (· + _) (corr_der _ _ r μ V f u v).symm)

end ExactContacts.Jet
