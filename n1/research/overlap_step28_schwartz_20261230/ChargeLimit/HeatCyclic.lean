import ChargeLimit.HeatRecovery
import ChargeLimit.BoundaryPositivity
import ChargeLimit.CompactDifference

/-! Compact words generate the same closed subspace. Two-sided
and one-sided cutoff convergence are both needed for the norm. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

variable {k : ℕ}

lemma tuple_front (l : Fin k → Paper.Field) (f : Fin k → Test) (j : Paper.Field) (g : Test) :
    tuple (Fin.cons j l) (Fin.cons g f) = (j,g)::tuple l f := by
  simp [tuple,List.ofFn_succ]

lemma entry_right {D : Data} (h : Ordered.Regular D) (u : Word)
    (l : Fin k → Paper.Field) (g : ℕ → Fin k → Test) (f : Fin k → Test)
    (ht : ∀ i, Tendsto (fun n => g n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => entry D.moment u (tuple l (g n))) atTop
      (𝓝 (entry D.moment u (tuple l f))) := by
  induction u generalizing k with
  | nil => exact (Reflection.separate_moments h l).limit g f ht
  | cons e u ih =>
    rcases e with ⟨j,q⟩
    simp only [entry]
    refine tendsto_finsetSum _ fun i _ => Filter.Tendsto.const_mul _ ?_
    have hh := ih (Fin.cons i l) (fun n => Fin.cons (mirror q) (g n))
      (Fin.cons (mirror q) f) (by
        intro a
        cases a using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact tendsto_const_nhds
        | succ b => simpa only [Fin.cons_succ] using ht b)
    simpa only [tuple_front] using hh

lemma truncate_right {D : Data} (h : Ordered.Regular D) (u v : Word) :
    Tendsto (fun n => entry D.moment u (truncate n v)) atTop (𝓝 (entry D.moment u v)) := by
  let f := fun i => (v.get i).2
  let l := fun i => (v.get i).1
  have ht := entry_right h u l (fun n i => cut n (f i)) f (fun i => cut_tendsto (f i))
  have he : tuple l f = v := by simp only [tuple,l,f,Prod.mk.eta,List.ofFn_get]
  have hu (n : ℕ) : tuple l (fun i => cut n (f i)) = truncate n v := by
    conv => rhs; rw [← he]
    simp only [tuple,truncate,List.map_ofFn,Function.comp_def]
  simpa only [hu,he] using ht

namespace Rows
variable (A : Rows K) (V : UnitEnd K)

theorem generated : Table (A.data V.ends) := by
  intro k l
  obtain ⟨N,C,hb⟩ := A.kernel_bound V.ends l
  exact ⟨_,N,C,hb,fun _ _ => rfl⟩

def cyclic : Submodule ℂ E := (compactSums.map (A.prepare V)).topologicalClosure

omit [CompleteSpace E] in
lemma cyclic_closed : IsClosed (A.cyclic V : Set E) := Submodule.isClosed_topologicalClosure _

omit [CompleteSpace E] in
lemma compact_mem {P : Formal} (hP : P ∈ compactSums) : A.prepare V P ∈ A.cyclic V :=
  Submodule.le_topologicalClosure _ ⟨_,hP,rfl⟩

end Rows

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

theorem cutoff (w : Word) :
    Tendsto (fun n => A.vector V (truncate n w)) atTop (𝓝 (A.vector V w)) := by
  have h := Reconstruction.Envelope.regular (Table.envelope (A.generated V))
  have hs := Reflection.truncate_entry h w w
  have ht := truncate_right h w w
  have hh := ((tendsto_const_nhds (x:=(entry (A.data V.ends).moment w w).re)).sub
    (((Complex.continuous_re.tendsto _).comp ht).const_mul 2)).add
      ((Complex.continuous_re.tendsto _).comp hs)
  rw [show ∀ a : ℝ, a - 2 * a + a = 0 by intro a; ring] at hh
  have he : Tendsto (fun n => ‖A.vector V w - A.vector V (truncate n w)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),ha.vector_pair V]
    exact hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev (A.vector V w),Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

lemma vector_mem (w : Word) : A.vector V w ∈ A.cyclic V := by
  refine (A.cyclic_closed V).mem_of_tendsto (ha.cutoff V w) (Eventually.of_forall fun n => ?_)
  rw [← Rows.prepare_ket]
  exact A.compact_mem V (compact_ket (truncated_compact n w))

lemma prepare_mem (P : Formal) : A.prepare V P ∈ A.cyclic V := by
  induction P using atom_induction with
  | hz => rw [map_zero]; exact (A.cyclic V).zero_mem
  | ha _ _ h k => rw [map_add]; exact (A.cyclic V).add_mem h k
  | hs z w =>
    rw [map_smul,Rows.prepare_ket]
    exact (A.cyclic V).smul_mem z (ha.vector_mem V w)

theorem cyclic_recovered : A.cyclic V ≤ K.recovered := by
  refine Submodule.topologicalClosure_minimal _ ?_ K.closed_recovered
  rintro _ ⟨P,hP,rfl⟩
  clear hP
  induction P using atom_induction with
  | hz => rw [map_zero]; exact K.recovered.zero_mem
  | ha _ _ h k => rw [map_add]; exact K.recovered.add_mem h k
  | hs z w =>
    rw [map_smul,Rows.prepare_ket]
    exact K.recovered.smul_mem z (ha.recovered V w)

end Reflected
end ChargeLimit.Heat
