import XuGap.FinitePart
import SelectedSector.Separating

/-! Select a single linear extension of the ordinary limit along the
physical sequence. It acts on every scalar coefficient, including the
integrated radial words, without any coefficientwise bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

def converging : Submodule ℂ (ℕ → ℂ) where
  carrier := {f | ∃ z, Tendsto f atTop (𝓝 z)}
  zero_mem' := ⟨0,tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨v,h⟩ ⟨w,k⟩
    exact ⟨v+w,h.add k⟩
  smul_mem' := by
    rintro c f ⟨v,h⟩
    exact ⟨c • v,h.const_smul c⟩

theorem converging.has_limit (f : converging) :
    ∃ z, Tendsto (f : ℕ → ℂ) atTop (𝓝 z) := f.property

def converging.limit : converging →ₗ[ℂ] ℂ where
  toFun f := (converging.has_limit f).choose
  map_add' f g := tendsto_nhds_unique (converging.has_limit (f+g)).choose_spec
    ((converging.has_limit f).choose_spec.add (converging.has_limit g).choose_spec)
  map_smul' c f := tendsto_nhds_unique (converging.has_limit (c • f)).choose_spec
    ((converging.has_limit f).choose_spec.const_smul c)

structure Extraction where
  eval : (ℕ → ℂ) →ₗ[ℂ] ℂ
  ordinary : ∀ {x : ℕ → ℂ} {v : ℂ}, Tendsto x atTop (𝓝 v) → eval x = v

theorem extraction_exists : Nonempty Extraction := by
  obtain ⟨f,h⟩ := converging.limit.exists_extend
  refine ⟨⟨f,?_⟩⟩
  intro x v hx
  let t : converging := ⟨x,⟨v,hx⟩⟩
  exact (show f x = converging.limit t from LinearMap.congr_fun h t).trans
    (tendsto_nhds_unique (converging.has_limit t).choose_spec hx)

variable (P : Extraction)

def Extraction.part (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) : FinitePart where
  value :=
    { toFun := fun f => P.eval (fun n => f (τ n))
      map_add' := fun f g => P.eval.map_add (f ∘ τ) (g ∘ τ)
      map_smul' := fun c f => P.eval.map_smul c (f ∘ τ) }
  limit h := P.ordinary (h.comp hτ)

theorem Extraction.compare {f g : ℕ → ℂ} (h : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    P.eval f = P.eval g := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact P.ordinary h

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

def Extraction.take (x : ℕ → E) : E :=
  let B := Module.finBasis ℂ E
  ∑ i, P.eval (fun n => B.repr (x n) i) • B i

theorem Extraction.read (x : ℕ → E) (m : E →ₗ[ℂ] ℂ) :
    P.eval (fun n => m (x n)) = m (P.take x) := by
  let B := Module.finBasis ℂ E
  have e : (fun n => m (x n)) =
      ∑ i, m (B i) • (fun n => B.repr (x n) i) := by
    funext n
    rw [Finset.sum_apply]
    conv_lhs => rw [←B.sum_repr (x n)]
    simp only [map_sum,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [e,Extraction.take,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm,B]

theorem Extraction.annihilate (x : ℕ → E) (m : E →ₗ[ℂ] V)
    (h : Tendsto (fun n => m (x n)) atTop (𝓝 0)) : m (P.take x) = 0 := by
  apply (NormedSpace.eq_iff_forall_dual_eq ℂ).mpr
  intro ℓ
  exact (P.read x (ℓ.toLinearMap.comp m)).symm.trans (P.ordinary ((ℓ.continuous.tendsto _).comp h))

theorem Extraction.contained (x : ℕ → E) {M : Submodule ℂ E} (h : ∀ n, x n ∈ M) :
    P.take x ∈ M := by
  letI : IsClosed (M : Set E) := M.closed_of_finiteDimensional
  have ha : M.mkQ (P.take x) = 0 :=
    P.annihilate x M.mkQ (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (Submodule.Quotient.mk_eq_zero M).mpr (h n) |>.symm))
  exact (Submodule.Quotient.mk_eq_zero M).mp ha

#print axioms XuGap.SelectedSector.converging
#print axioms XuGap.SelectedSector.converging.has_limit
#print axioms XuGap.SelectedSector.converging.limit
#print axioms XuGap.SelectedSector.Extraction
#print axioms XuGap.SelectedSector.extraction_exists
#print axioms XuGap.SelectedSector.Extraction.part
#print axioms XuGap.SelectedSector.Extraction.compare
#print axioms XuGap.SelectedSector.Extraction.take
#print axioms XuGap.SelectedSector.Extraction.read
#print axioms XuGap.SelectedSector.Extraction.annihilate
#print axioms XuGap.SelectedSector.Extraction.contained
end XuGap.SelectedSector
