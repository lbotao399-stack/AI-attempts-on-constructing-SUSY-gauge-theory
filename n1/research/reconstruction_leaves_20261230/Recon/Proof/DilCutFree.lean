import Recon.Stmt.DilationNodes
import Recon.Proof.KernelTurned

/-! # The flux does not depend on the shell (`CutFree`) -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow

namespace CutF

variable {T : Theory} {ω : Word T.L → ℂ}

/-- The shell of a cutoff that is one near the support of `g`. -/
theorem shell {F g : Test} {l : List Test} (cF : HasCompactSupport F) {O : Set E4} (hO : IsOpen O) (one : ∀ x ∈ O, F x = 1) (sg : tsupport g ⊆ O)
    (dis : ∀ f ∈ l, Disjoint (tsupport F) (tsupport f)) (s : SepA (g :: l)) (μ ν : Fin 4) : SepA (Decay.xT ν (partialT μ F) :: g :: l) :=
  Decay.sep_sub (Decay.xT_support _ _) (WardLabels.sep_flux s ⟨cF, O, hO, sg, one⟩ dis μ)

/-- The even field may stand behind `Θ`. -/
theorem front (L : WardLabels.Local T ω) {u : T.L} (pu : T.par u = u) {F g : Test} {l : Word T.L}
    (s : ∀ μ ν, SepA (Decay.xT ν (partialT μ F) :: g :: tests l)) :
    Fl T ω l F u g = ∑ μ, ∑ ν, ω ((T.Θ μ ν, Decay.xT ν (partialT μ F)) :: (u, g) :: l) :=
  Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    L.rules.even [] l u (T.Θ μ ν) g _ (Decay.sepA_perm (List.Perm.swap _ _ _) (s μ ν)) pu

end CutF

/-- **D2.** -/
theorem cutFree : CutFree := by
  intro T ω L cons tr l F F' hl hF hF' u pu e he
  obtain ⟨cF, oF, dF⟩ := hF
  obtain ⟨cF', oF', dF'⟩ := hF'
  obtain ⟨O, hO, Oo, O0⟩ := eventually_nhds_iff.1 (oF.and oF')
  filter_upwards [Regular.sep_one hl.1 he hl.2, Regular.small_supp he (Oo.mem_nhds O0)] with j s sub
  have sF := CutF.shell cF Oo (fun x hx => (hO x hx).1) sub dF s
  have sF' := CutF.shell cF' Oo (fun x hx => (hO x hx).2) sub dF' s
  set H : Test := (-1 : ℂ) • F' + F with hH
  have ss : tsupport ((-1 : ℂ) • F' : Test) ⊆ tsupport F' := closure_mono (support_const_smul_subset _ _)
  have sH : tsupport H ⊆ tsupport F' ∪ tsupport F := (WardLabels.tsupport_sum _ _).trans (Set.union_subset_union_left _ ss)
  have off : Disjoint (tsupport H) O := Set.disjoint_left.2 fun x hx hxO =>
    (not_mem_tsupport_iff_eventuallyEq.2 (Filter.eventuallyEq_of_mem (Oo.mem_nhds hxO) fun y hy => by
      change (-1 : ℂ) * F' y + F y = 0
      rw [(hO y hy).1, (hO y hy).2]; ring)) hx
  have sepH : SepA (H :: e j :: tests l) := WardLabels.sepA_cons.2
    ⟨(cF'.isCompact.union cF.isCompact).of_isClosed_subset (isClosed_tsupport _) sH, fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact off.mono_right sub
      · exact ((dF' f hf).union_left (dF f hf)).mono_left sH, s⟩
  have N := Decay.noflux L cons tr (l := (u, e j) :: l) sepH
  have split (μ ν) : ω ((T.Θ μ ν, Decay.xT ν (partialT μ H)) :: (u, e j) :: l) =
      -ω ((T.Θ μ ν, Decay.xT ν (partialT μ F')) :: (u, e j) :: l) + ω ((T.Θ μ ν, Decay.xT ν (partialT μ F)) :: (u, e j) :: l) := by
    have : Decay.xT ν (partialT μ H) = (-1 : ℂ) • Decay.xT ν (partialT μ F') + Decay.xT ν (partialT μ F) := by
      rw [hH, WardLabels.partial_add, WardLabels.partial_smul, map_add, map_smul]
    rw [this, Decay.w_test L (l := (u, e j) :: l) _ (sF' μ ν) (sF μ ν)]; ring
  simp only [split, Finset.sum_add_distrib, Finset.sum_neg_distrib] at N
  rw [CutF.front L pu sF, CutF.front L pu sF']
  linear_combination N

example : CutFree := cutFree

end Recon.Flow
