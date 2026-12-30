import Recon.Stmt.Vacuum
import LatticeDag.Energy.Odd

/-! # Node `WardConserves`: a current whose flux is a variation is conserved in the limit theory

The proof of `Energy.oddCurrents_of_conserved` for a general current, with the ordered words. -/

noncomputable section
open scoped Topology
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi
open LatticeDag.BoundsSplit LatticeDag.OneMap

namespace Recon.Vac

/-- **Node `WardConserves`.** -/
theorem wardConserves : WardConserves := by
  intro P R' E words l s B J δ d
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have tw := fun {w} => Ordered.tiny_wordsO (R' := R') words s B (w := w)
  set ω := omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  by_contra ne
  obtain ⟨h, w, hd, nz⟩ := separating cl r _ ne
  obtain ⟨w, rfl⟩ := lift_word (s := s) B.onto w
  have hd' : SepA (h :: tests w) := by
    have : tests ((∑ μ, (P.limit s).T.der μ ((P.limit s).read (J μ)), h) :: rd s w) = h :: tests w := by
      change h :: tests (rd s w) = _; rw [tests_rd]
    rwa [this] at hd
  have rules := rules cl r
  have dom : ∀ V : (P.limit s).T.L, SepA (tests ([] ++ (V, h) :: rd s w)) := fun V => by
    change SepA (h :: tests (rd s w)); rwa [tests_rd]
  have zero : ω ((0, h) :: rd s w) = 0 := by
    have := rules.label [] (rd s w) 0 0 1 h (dom 0)
    simpa using this
  have sum : ∀ t : Finset (Fin 4), ω ((∑ μ ∈ t, (P.limit s).T.der μ ((P.limit s).read (J μ)), h) :: rd s w) =
      -∑ μ ∈ t, ω (rd s ((J μ, partialT μ h) :: w)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | insert a t ha ih =>
      have e := rules.label [] (rd s w) ((P.limit s).T.der a ((P.limit s).read (J a)))
        (∑ μ ∈ t, (P.limit s).T.der μ ((P.limit s).read (J μ))) 1 h (dom _)
      have d := rules.der [] (rd s w) ((P.limit s).read (J a)) a h (dom _)
      simp only [List.nil_append, one_smul, one_mul] at e d
      rw [Finset.sum_insert ha, Finset.sum_insert ha, e, ih, d, neg_add]
      rfl
  refine nz ?_
  rw [sum, neg_eq_zero]
  have lim := Energy.tiny_sum Finset.univ fun μ _ => tw (w := (J μ, partialT μ h) :: w)
    (Energy.sepA_front (Energy.partialT_supp μ h) hd')
  have t := (Ordered.conservedO_of_ward d s h w hd').add lim.neg
  refine Ordered.tiny_const (t.congr fun i N => ?_)
  rw [Finset.sum_sub_distrib]; ring

example : WardConserves := wardConserves

end Recon.Vac
