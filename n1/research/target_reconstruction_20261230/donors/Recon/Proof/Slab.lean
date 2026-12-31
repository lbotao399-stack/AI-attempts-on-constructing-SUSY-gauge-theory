import Recon.Compose.Points
import Recon.Proof.Insertion
import XuGap.OriginalU05OSCompletion851
import Recon.Proof.WordBounded
import Recon.Stmt.Fields

/-! # The node `Slab`

`exists_operator`: a function on pairs of indices that is bounded as a sesquilinear form on the combinations of two total families
comes from a bounded operator. It has no words in it. `OperatorBound` is the bound for the words with one more field near time zero. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ### Bounded forms on total families -/

/-- A linear map that is bounded by the norm of `X v` factors through `X`, if `X` has dense range. -/
theorem exists_extend {V E G : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] (X : V →ₗ[ℂ] E) (dX : Dense (LinearMap.range X : Set E)) (f : V →ₗ[ℂ] G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, ‖f v‖ ≤ C * ‖X v‖) : ∃ g : E →L[ℂ] G, (∀ v, g (X v) = f v) ∧ ‖g‖ ≤ C := by
  have k : LinearMap.ker X ≤ LinearMap.ker f := fun v hv => by
    have := h v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let f0 : LinearMap.range X →ₗ[ℂ] G := (LinearMap.ker X).liftQ f k ∘ₗ X.quotKerEquivRange.symm.toLinearMap
  have e0 (v : V) : f0 ⟨X v, LinearMap.mem_range_self X v⟩ = f v := by
    have : X.quotKerEquivRange.symm ⟨X v, LinearMap.mem_range_self X v⟩ = (LinearMap.ker X).mkQ v := by
      rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext (X.quotKerEquivRange_apply_mk v).symm
    change (LinearMap.ker X).liftQ f k (X.quotKerEquivRange.symm _) = _
    rw [this]; exact Submodule.liftQ_apply _ _ _
  let f1 : LinearMap.range X →L[ℂ] G := f0.mkContinuous C (by rintro ⟨_, v, rfl⟩; rw [e0]; exact h v)
  have dr : DenseRange (LinearMap.range X).subtypeL := dX.denseRange_val
  have ui : IsUniformInducing (LinearMap.range X).subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
  let g := f1.extend (LinearMap.range X).subtypeL
  have eg (v : V) : g (X v) = f v := (f1.extend_eq dr ui ⟨X v, LinearMap.mem_range_self X v⟩).trans (e0 v)
  refine ⟨g, eg, g.opNorm_le_bound hC fun x => ?_⟩
  have dX' : DenseRange X := dX
  exact isClosed_property dX' (p := fun x => ‖g x‖ ≤ C * ‖x‖) (isClosed_le (by fun_prop) (by fun_prop))
    (fun v => (congrArg _ (eg v)).trans_le (h v)) x

section

variable {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- A function `b` on pairs of indices with `|Σ c̄ d b i j| ≤ C ‖Σ c x_i‖ ‖Σ d y_j‖`, for total families `x` and `y`,
comes from a bounded operator. -/
theorem exists_operator (x : ι → E) (y : κ → F) (dx : Dense (Submodule.span ℂ (Set.range x) : Set E))
    (dy : Dense (Submodule.span ℂ (Set.range y) : Set F)) (b : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n m : ℕ) (c : Fin n → ℂ) (d : Fin m → ℂ) (i : Fin n → ι) (j : Fin m → κ),
      ‖∑ p, ∑ q, conj (c p) * d q * b (i p) (j q)‖ ≤ C * ‖∑ p, c p • x (i p)‖ * ‖∑ q, d q • y (j q)‖) :
    ∃ B : F →L[ℂ] E, ‖B‖ ≤ C ∧ ∀ i j, ⟪x i, B (y j)⟫_ℂ = b i j := by
  classical
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  have dX : Dense (LinearMap.range X : Set E) := by rwa [Finsupp.range_linearCombination]
  have dY : Dense (LinearMap.range Y : Set F) := by rwa [Finsupp.range_linearCombination]
  let L (c : ι →₀ ℂ) : (κ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun j => c.sum fun i a => conj a * b i j
  have L1 (c d) : L c d = ∑ i ∈ c.support, ∑ j ∈ d.support, conj (c i) * d j * b i j := by
    simp only [L, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have bd (c d) : ‖L c d‖ ≤ C * ‖X c‖ * ‖Y d‖ := by
    let e := c.support.equivFin.symm
    let e' := d.support.equivFin.symm
    have := h _ _ (fun p => c (e p)) (fun q => d (e' q)) (fun p => (e p).1) fun q => (e' q).1
    rw [e.sum_comp (fun p => c p.1 • x p.1), e'.sum_comp (fun q => d q.1 • y q.1), Finset.sum_coe_sort _ fun i => c i • x i,
      Finset.sum_coe_sort _ fun i => d i • y i, e.sum_comp (fun p => ∑ q, conj (c p.1) * d (e' q) * b p.1 (e' q))] at this
    simp only [fun p : c.support => e'.sum_comp (fun q => conj (c p.1) * d q.1 * b p.1 q.1)] at this
    rw [L1, ← Finset.sum_coe_sort]
    simp only [← Finset.sum_coe_sort d.support]
    exact this
  -- the vector of the functional `L c`
  have ex (c) : ∃ w : F, (∀ d, ⟪w, Y d⟫_ℂ = L c d) ∧ ‖w‖ ≤ C * ‖X c‖ := by
    obtain ⟨g, eg, ng⟩ := exists_extend Y dY (L c) (mul_nonneg hC (norm_nonneg _)) (bd c)
    exact ⟨(InnerProductSpace.toDual ℂ F).symm g, fun d => by rw [InnerProductSpace.toDual_symm_apply, eg],
      by rwa [LinearIsometryEquiv.norm_map]⟩
  choose w ew nw using ex
  have uniq {u v : F} (e : ∀ d, ⟪u, Y d⟫_ℂ = ⟪v, Y d⟫_ℂ) : u = v :=
    dY.eq_of_inner_left (𝕜 := ℂ) (by rintro _ ⟨d, rfl⟩; exact e d)
  have Ls (c d) : L c d = c.sum fun i a => conj a * d.sum fun j t => t * b i j := by
    rw [L1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = conj (c i) * ∑ j ∈ d.support, d j * b i j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  let W : (ι →₀ ℂ) →ₗ[ℂ] F :=
    { toFun := w
      map_add' := fun c c' => uniq fun d => by
        rw [inner_add_left, ew, ew, ew, Ls, Ls, Ls]
        exact Finsupp.sum_add_index' (fun i => by simp) fun i a a' => by rw [map_add, add_mul]
      map_smul' := fun a c => uniq fun d => by
        rw [RingHom.id_apply, inner_smul_left, ew, ew, Ls, Ls, Finsupp.sum_smul_index' fun i => by simp, Finsupp.mul_sum]
        exact Finsupp.sum_congr fun i _ => by rw [smul_eq_mul, map_mul, mul_assoc] }
  obtain ⟨A, eA, nA⟩ := exists_extend X dX W hC nw
  refine ⟨A.adjoint, by rwa [LinearIsometryEquiv.norm_map], fun i j => ?_⟩
  have a := eA (.single i 1)
  have s := ew (.single i 1) (.single j 1)
  rw [Ls] at s
  simp only [X, Y, Finsupp.linearCombination_single, one_smul] at a s
  rw [ContinuousLinearMap.adjoint_inner_right, a]
  change ⟪w _, _⟫_ℂ = _
  rw [s]; simp

end

/-! ### Words -/

open Late Near WordSpaceForm

/-- `‖Σ c [F]‖² = Σ c̄ c S(F' F)`. -/
theorem norm_words {S : Schwinger Label} {o : Ops Label} (K : Space S o) {n : ℕ} (c : Fin n → ℂ) (F : Fin n → Wd Label) (pF : ∀ i, Positive (F i)) :
    √(form S c c (fun i => rw' o (F i)) F).re = ‖∑ i, c i • K.cls (F i)‖ := by
  have e : form S c c (fun i => rw' o (F i)) F = ⟪∑ i, c i • K.cls (F i), ∑ i, c i • K.cls (F i)⟫_ℂ := by
    rw [form, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, K.inner_cls _ _ _ (pF i) (pF j) (reflected o _), mul_assoc]
  rw [e]
  exact (congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)).trans (Real.sqrt_sq (norm_nonneg _))

/-- **The node `Slab`.** -/
theorem slab : Slab Label := by
  intro S G o ax K U _ _ V
  obtain ⟨N, C, s, hb⟩ := ax.bound V
  refine ⟨N, max C 0, s, fun ε e0' e1 h ch sh' => ?_⟩
  set q := s.sup (schwartzSeminormFamily ℂ E4 ℂ) h with hq
  have q0 : 0 ≤ q := apply_nonneg _ _
  have le : C / ε ^ N * q ≤ max C 0 / ε ^ N * q := by gcongr; exact le_max_left _ _
  have dn : Dense (Submodule.span ℂ (Set.range fun F : (PWd (Label := Label)) => K.cls F.1) : Set K.H) := by
    have : Set.range (fun F : (PWd (Label := Label)) => K.cls F.1) = K.cls '' {F | Positive F} := by
      ext v; simp
    rw [this]; exact K.dense
  obtain ⟨B, nB, eB⟩ := exists_operator (fun F : (PWd (Label := Label)) => K.cls F.1) (fun F : (PWd (Label := Label)) => K.cls F.1) dn dn
    (fun F L => val S (rw' o (shw (ε • e0) F.1) ++ (V, h) :: shw (ε • e0) L.1)) (C := max C 0 / ε ^ N * q) (by positivity)
    fun n m c d F L => by
      have := hb ε e0' e1 h ch sh' n m c d (fun i => (F i).1) (fun i => rw' o (F i).1) (fun i => rw' o (shw (ε • e0) (F i).1))
        (fun i => (L i).1) (fun i => rw' o (L i).1) (fun i => shw (ε • e0) (L i).1)
        (fun i => ⟨(F i).2, reflected o _, _, shw_moved _ _, reflected o _⟩) fun i => ⟨(L i).2, reflected o _, shw_moved _ _⟩
      rw [norm_words K c _ fun i => (F i).2, norm_words K d _ fun i => (L i).2] at this
      refine this.trans ?_
      gcongr
  refine ⟨B, nB, fun F F₁ F' L L₁ pF mF rF pL mL => ?_⟩
  rw [reflected_eq rF, moved_eq mF, moved_eq mL]
  exact eB ⟨F, pF⟩ ⟨L, pL⟩

end Recon
