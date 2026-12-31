import TargetReconstruction.AverageInputs.SectorForms
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

namespace TargetReconstruction.Average.Sector
open Complex MeasureTheory Filter Paper
open scoped Topology
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {f : Fin 4 → Test} {s t : Fin 2 → Fin 4}

/-- The two-point integral at the two selected positions. -/
def pair (T : Theory V) (f : Fin 4 → Test) (v : Fin 4 → V) (s : Fin 2 → Fin 4) :=
  smear T (f ∘ s) (v ∘ s)

/-- The four-point integral minus the signed sum over pairings. -/
def difference (T : Theory V) (f : Fin 4 → Test) (v : Fin 4 → V) : ℂ :=
  smear T f v - (pair T f v ![0,1] * pair T f v ![2,3] -
    pair T f v ![0,2] * pair T f v ![1,3] + pair T f v ![0,3] * pair T f v ![1,2])

/-- Selecting increasing positions preserves the order of the supports. -/
def pairForm (W : Wightman o T) (h : ∀ i j, i < j → Separated (f i) (f j))
    (hs : StrictMono s) : MultilinearMap ℂ (fun _ : Fin 2 => V) ℂ :=
  formOf W (f := f ∘ s) (by decide) fun i j ij => h _ _ (hs ij)

/-- Two disjoint ordered pairs give a multilinear form in all four positions. -/
def pairing (W : Wightman o T) (h : ∀ i j, i < j → Separated (f i) (f j))
    (hst : Function.Bijective (Sum.elim s t)) (hs : StrictMono s) (ht : StrictMono t) :
    MultilinearMap ℂ (fun _ : Fin 4 => V) ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.compMultilinearMap
    (((pairForm W h hs).domCoprod (pairForm W h ht)).domDomCongr (Equiv.ofBijective _ hst))

/-- Evaluation of the pairing is the product of the two smeared integrals. -/
theorem pairing_apply (W : Wightman o T) (h : ∀ i j, i < j → Separated (f i) (f j))
    (hst : Function.Bijective (Sum.elim s t)) (hs : StrictMono s) (ht : StrictMono t) (v : Fin 4 → V) :
    pairing W h hst hs ht v = pair T f v s * pair T f v t := by
  simp only [pairing, LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  rfl

/-- The signed difference is multilinear in all four labels. -/
theorem difference_form (W : Wightman o T) (h : ∀ i j, i < j → Separated (f i) (f j)) :
    ∃ M : MultilinearMap ℂ (fun _ : Fin 4 => V) ℂ, ∀ v, M v = difference T f v := by
  refine ⟨formOf W (by decide) h -
    (pairing W h Wick.pairs_0123 (by decide) (by decide) -
     pairing W h Wick.pairs_0213 (by decide) (by decide) +
     pairing W h Wick.pairs_0312 (by decide) (by decide)), fun v => ?_⟩
  simp only [sub_apply, add_apply, pairing_apply]
  rfl

/-- Expand a field vector in the unit labels. -/
theorem expand (v : Field → ℂ) : ∑ l, v l • unit l = v := by
  funext l
  simp [Finset.sum_apply, unit, Pi.single_apply]

/-- A nonzero value on fermionic combinations has a nonzero component on fermionic unit labels. -/
theorem component (M : MultilinearMap ℂ (fun _ : Fin 4 => Field → ℂ) ℂ)
    (v : Fin 4 → Field → ℂ) (hv : ∀ i l, v i l ≠ 0 → l.fermionic) (hne : M v ≠ 0) :
    ∃ l : Fin 4 → Field, (∀ i, (l i).fermionic) ∧ M (fun i => unit (l i)) ≠ 0 := by
  classical
  have e := M.map_sum (α := fun _ => Field) (fun i l => v i l • unit l)
  simp only [expand] at e
  rw [e] at hne
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [M.map_smul_univ (fun i => v i (l i)) (fun i => unit (l i)), smul_eq_mul] at hl
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp hl
  exact ⟨l, fun i => hv i _ (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)), hm⟩

omit [AddCommGroup V] [Module ℂ V] in
/-- An indexed pair is the value of its two-element list. -/
theorem pair_eq (T : Theory V) (f : Fin 4 → Test) (v : Fin 4 → V) (i j : Fin 4) :
    pair T f v ![i,j] = seenValue T [(v i,f i),(v j,f j)] := by
  simpa [pair, List.ofFn_succ] using (seen_ofFn T (f ∘ ![i,j]) (v ∘ ![i,j])).symm

omit [AddCommGroup V] [Module ℂ V] in
/-- A failed pairing identity in the limit already fails at a finite stage. -/
theorem stage (T : Theory V) (v : ℕ → Fin 4 → V) (f : ℕ → Fin 4 → Test)
    (a : ℂ) (b : Fin 4 → Fin 4 → ℂ)
    (ha : Tendsto (fun n => seenValue T (List.ofFn fun i => (v n i, f n i))) atTop (𝓝 a))
    (hb : ∀ i k, i < k → Tendsto (fun n => seenValue T [(v n i, f n i), (v n k, f n k)])
      atTop (𝓝 (b i k)))
    (hne : a ≠ b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2) :
    ∃ n, difference T (f n) (v n) ≠ 0 := by
  by_contra! eq
  apply hne
  refine tendsto_nhds_unique ha ?_
  have lim := (((hb 0 1 (by decide)).mul (hb 2 3 (by decide))).sub
    ((hb 0 2 (by decide)).mul (hb 1 3 (by decide)))).add ((hb 0 3 (by decide)).mul (hb 1 2 (by decide)))
  refine lim.congr fun n => ?_
  simpa only [pair_eq, seen_ofFn] using
    (show smear T (f n) (v n) = _ from sub_eq_zero.mp (eq n)).symm

end
end TargetReconstruction.Average.Sector
