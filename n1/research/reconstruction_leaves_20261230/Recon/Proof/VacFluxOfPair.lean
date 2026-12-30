import Recon.Stmt.Vacuum
import RealFlux.Leaf

/-! # Node `FluxOfPair`: the vacuum value of the commutator of a localized charge with one field is the Euclidean flux

For an odd field this is `RealFlux.fluxAtRealTime`. That theorem speaks about the names `J`, `J̄` of the theory.
None of its premises uses what these names mean,
so it is applied to the same theory with other labels under the two names (`named`). For an even field both sides are zero, by the parity. -/

noncomputable section
open scoped Topology InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi
open LatticeDag.OneMap

namespace Recon.Vac.Pair

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- The same theory with the label `b` for each `J μ α` and `J μ` for each `Jb μ α`. -/
def named (M : Mixture) (J : Fin 4 → M.T.L) (b : M.T.L) : Mixture where
  T := { M.T with J := fun _ _ => b, Jb := fun μ _ => J μ }
  read := M.read
  W := M.W

theorem built (B : Built S G o M) (J : Fin 4 → M.T.L) (b : M.T.L) : Built S G o (named M J b) where
  euclidean := B.euclidean
  value := B.value
  continues := B.continues
  onto := B.onto
  dim := B.dim
  ker := B.ker
  star := B.star
  rot := B.rot
  der := B.der
  spaces := ⟨B.spaces.1, B.spaces.2, B.spaces.3, B.spaces.4, B.spaces.5⟩
  rotations := ⟨B.rotations.1, B.rotations.2⟩
  fields := ⟨B.fields.1, B.fields.2, B.fields.3, B.fields.4, B.fields.5, B.fields.6, B.fields.7⟩
  relativity := ⟨B.relativity.1, B.relativity.2, B.relativity.3⟩
  locality := ⟨B.locality.1, B.locality.2⟩

/-- The value of a word of two fields, with lattice labels. -/
theorem omega_pair (B : Built S G o M) {V W : M.T.L} {V' W' : Label} (hV : M.read V' = V) (hW : M.read W' = W) {f g : Test} (h : Sp ![f, g]) :
    omegaOf (kernelOf G M B.onto) [(V, f), (W, g)] = ∫ x : Fin 2 → E4, G 2 x ![V', W'] * ∏ j, (![f, g] : Fin 2 → Test) j (x j) := by
  have e : (fun j => ((![(V, f), (W, g)] : Fin 2 → M.T.L × Test) j).2) = ![f, g] := by funext j; fin_cases j <;> rfl
  have t := rep_omegaOf (kernelOf G M B.onto) 2 ![(V, f), (W, g)] (by rw [e]; exact h)
  have l : List.ofFn (![(V, f), (W, g)] : Fin 2 → M.T.L × Test) = [(V, f), (W, g)] := by simp [List.ofFn_succ]
  rw [l] at t
  rw [t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have p : ∏ j, ((![(V, f), (W, g)] : Fin 2 → M.T.L × Test) j).2 (x j) = ∏ j, (![f, g] : Fin 2 → Test) j (x j) := by simp [Fin.prod_univ_two]
  simp only [p]
  by_cases hx : Injective x
  · have k := kernel_read B hx ![V', W']
    rw [← k]
    congr 2
    funext j; fin_cases j
    · exact hV.symm
    · exact hW.symm
  · simp only [prod_noninj h hx, mul_zero]

/-- An odd field. -/
theorem odd_field (A : Axioms S G o) (B : Built S G o M) {J : Fin 4 → M.T.L} (oJ : ∀ μ, M.T.par (J μ) = -J μ) (cJ : ∑ μ, M.T.der μ (J μ) = 0)
    {b : M.T.L} (ob : M.T.par b = -b) {g f h : Test} {ρ τ r : ℝ} (hg : InDiamond ρ g) (hr : 2 * ρ + τ < r) (hf : ChargeProfile τ r f)
    (hp : Energy.Plateau h g) :
    ev M.T (M.T.field (J 0) f * M.T.field b g + M.T.field b g * M.T.field (J 0) f) =
      ∑ μ, omegaOf (kernelOf G M B.onto) [(J μ, partialT μ h), (b, g)] := by
  choose J' hJ using fun μ => B.onto (J μ)
  obtain ⟨b', hb⟩ := B.onto b
  have t := RealFlux.fluxAtRealTime S G o (named M J b) A (built B J b) ⟨fun μ _ => ⟨ob, oJ μ⟩, fun _ => cJ⟩ (fun _ _ => b') (fun μ _ => J' μ)
    (fun μ _ => ⟨hb, hJ μ⟩) 0 0 0 g f h ρ τ r hg hr hf hp
  refine Eq.trans t (Finset.sum_congr rfl fun μ _ => ?_)
  exact (omega_pair B (hJ μ) hb (Energy.separated (Energy.compact_of_diamond hg) hp μ)).symm

end Recon.Vac.Pair
namespace Recon.Vac
open Pair

/-- **Node `FluxOfPair`**, from `OddWord`. -/
theorem fluxOfPair (ow : OddWord) : FluxOfPair := by
  intro S G o M A B J oJ cJ V g f h ρ τ r hg hr hf hp
  obtain ⟨a, b, rfl, ha, hb⟩ := Ordered.split_par V
  have sep (μ) (W : M.T.L) : SepA (tests [(J μ, partialT μ h), (W, g)]) := by
    have q := (sepA_tests ![(J μ, partialT μ h), (W, g)]).2 (by
      have e : (fun j => ((![(J μ, partialT μ h), (W, g)] : Fin 2 → M.T.L × Test) j).2) = ![partialT μ h, g] := by funext j; fin_cases j <;> rfl
      rw [e]; exact Energy.separated (Energy.compact_of_diamond hg) hp μ)
    simpa [List.ofFn_succ] using q
  have cl := clauses A.points A.trans A.rot A.der B
  have rp := rep_omegaOf (kernelOf G M B.onto)
  have rl := rules cl rp
  have zero (μ) : omegaOf (kernelOf G M B.onto) [(J μ, partialT μ h), (a, g)] = 0 := by
    have p := Ordered.omega_parW cl rp (sep μ a)
    have s := Ordered.smul_label rl [] [(a, g)] (J μ) (-1) (partialT μ h) (sep μ a)
    simp only [Ordered.parW, List.map_cons, List.map_nil, oJ, ha, List.nil_append, neg_smul, one_smul, neg_one_mul] at p s
    rw [s] at p
    exact (self_eq_neg ℂ ℂ).1 p.symm
  have split (μ) : omegaOf (kernelOf G M B.onto) [(J μ, partialT μ h), (a + b, g)] =
      omegaOf (kernelOf G M B.onto) [(J μ, partialT μ h), (b, g)] := by
    have q := Ordered.add_label rl [(J μ, partialT μ h)] [] a b g (sep μ a)
    simp only [List.cons_append, List.nil_append] at q
    rw [q, zero, zero_add]
  have e : ev M.T (M.T.field (J 0) f * M.T.field (a + b) g - M.T.field (M.T.par (a + b)) g * M.T.field (J 0) f) =
      vev M.T [(J 0, f), (a, g)] - vev M.T [(a, g), (J 0, f)] + ev M.T (M.T.field (J 0) f * M.T.field b g + M.T.field b g * M.T.field (J 0) f) := by
    rw [map_add M.T.field, map_add M.T.par, ha, hb, map_add M.T.field, map_neg M.T.field]
    simp [ev, vev, inner_add_right, inner_sub_right, inner_neg_right]
    ring
  simp only [split]
  rw [e, ow M.T B.fields B.relativity _ (.odd (b := false) (oJ 0) (.even ha .nil)),
    ow M.T B.fields B.relativity _ (.even ha (.odd (b := false) (oJ 0) .nil)),
    sub_zero, zero_add]
  exact odd_field A B oJ cJ hb hg hr hf hp

example : OddWord → FluxOfPair := fluxOfPair

end Recon.Vac
