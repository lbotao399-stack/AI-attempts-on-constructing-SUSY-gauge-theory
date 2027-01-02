import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import HiddenMove
import Paper.Identities

/-! # Integrating disjoint factors by single-link averages

The pointwise formula only uses invariance under moves on other links.
For the integral identity, integrability of the original full density suffices.
Both statements apply to real or complex densities and allow zero factors.
-/

set_option autoImplicit false
namespace Paper.Occupied
open MeasureTheory
noncomputable section

variable {α G ι 𝕜 : Type*} [MeasurableSpace G] [RCLike 𝕜]
    (ν : Measure G) (T : ι → G → α → α)

/-- Iterated single-coordinate averages, with the head integrated last. -/
def hiddenFold (l : List ι) (f : α → 𝕜) : α → 𝕜 :=
  l.foldr (fun i F u => ∫ g, F (T i g u) ∂ν) f

theorem hiddenFold_cons (i : ι) (l : List ι) (f : α → 𝕜) :
    hiddenFold ν T (i :: l) f = fun u => ∫ g, hiddenFold ν T l f (T i g u) ∂ν := rfl

section Product

variable (s a : ι → α → 𝕜)
    (hs : ∀ i j, i ≠ j → ∀ g u, s j (T i g u) = s j u)
    (ha : ∀ i j, i ≠ j → ∀ g u, a j (T i g u) = a j u)
    (hav : ∀ i u, (∫ g, s i (T i g u) ∂ν) = a i u)

/- For commuting moves the cross-invariance of the averages follows automatically. -/
include hs hav in
theorem hidden_average_other
    (hc : ∀ i j, i ≠ j → ∀ g h u, T j h (T i g u) = T i g (T j h u)) :
    ∀ i j, i ≠ j → ∀ g u, a j (T i g u) = a j u := by
  intro i j hij g u
  rw [← hav j (T i g u), ← hav j u]
  exact integral_congr_ae (ae_of_all _ fun h => by
    dsimp only
    rw [hc i j hij g h u, hs i j hij])

include hs ha hav

theorem hiddenFold_product_list [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (B : α → 𝕜) (hB : ∀ i ∈ l, ∀ g u, B (T i g u) = B u) :
    hiddenFold ν T l (fun u => B u * ∏ j ∈ l.toFinset, s j u) =
      fun u => B u * ∏ j ∈ l.toFinset, a j u := by
  induction l generalizing B with
  | nil => simp [hiddenFold]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    let C := fun u => B u * s i u
    have hC : ∀ j ∈ l, ∀ g u, C (T j g u) = C u := by
      intro j hj g u
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      unfold C
      rw [hB j (List.mem_cons_of_mem i hj), hs j i hji]
    have he : (fun u => B u * ∏ j ∈ (i :: l).toFinset, s j u) =
        fun u => C u * ∏ j ∈ l.toFinset, s j u := by
      funext u
      rw [List.toFinset_cons, Finset.prod_insert hi', ← mul_assoc]
    rw [he, hiddenFold_cons, ih (B := C) hl hC]
    funext u
    have hp (g : G) : (∏ j ∈ l.toFinset, a j (T i g u)) =
        ∏ j ∈ l.toFinset, a j u := by
      refine Finset.prod_congr rfl fun j hj => ha i j ?_ g u
      exact fun e => hi' (e.symm ▸ hj)
    have hc (g : G) : C (T i g u) = B u * s i (T i g u) := by
      unfold C
      rw [hB i List.mem_cons_self]
    simp_rw [hc, hp]
    rw [integral_mul_const, integral_const_mul, hav, List.toFinset_cons,
      Finset.prod_insert hi', mul_assoc]

theorem hidden_average_product [Fintype ι] (B : α → 𝕜)
    (hB : ∀ i g u, B (T i g u) = B u) :
    hiddenFold ν T (Finset.univ : Finset ι).toList (fun u => B u * ∏ j, s j u) =
      fun u => B u * ∏ j, a j u := by
  classical
  simpa only [Finset.toList_toFinset] using
    hiddenFold_product_list ν T s a hs ha hav _ (Finset.univ : Finset ι).nodup_toList
      B (fun i _ => hB i)

end Product

section Integral

variable [MeasurableSpace α] {μ : Measure α} [SFinite μ] [IsProbabilityMeasure ν]
    (hm : ∀ i, Measurable (Function.uncurry (T i)))
    (ht : ∀ i g, MeasurePreserving (T i g) μ μ)

include hm ht

theorem hiddenFold_integral (l : List ι) {f : α → 𝕜} (hf : Integrable f μ) :
    Integrable (hiddenFold ν T l f) μ ∧
    (∫ u, hiddenFold ν T l f u ∂μ) = ∫ u, f u ∂μ := by
  induction l with
  | nil => exact ⟨hf, rfl⟩
  | cons i l ih =>
    let F := hiddenFold ν T l f
    have h : MeasurePreserving (Function.uncurry (T i)) (ν.prod μ) μ := by
      have hpair : MeasurePreserving (fun z : G × α => (z.1, T i z.1 z.2))
          (ν.prod μ) (ν.prod μ) :=
        (MeasurePreserving.id ν).skew_product (g := T i) (hm i)
          (ae_of_all _ fun g => (ht i g).map_eq)
      exact (show MeasurePreserving Prod.snd (ν.prod μ) μ from measurePreserving_snd).comp hpair
    have hF : Integrable (F ∘ Function.uncurry (T i)) (ν.prod μ) :=
      h.integrable_comp_of_integrable ih.1
    have hmeas : AEStronglyMeasurable F (Measure.map (Function.uncurry (T i)) (ν.prod μ)) := by
      rw [h.map_eq]
      exact ih.1.aestronglyMeasurable
    refine ⟨hF.integral_prod_right, ?_⟩
    calc
      _ = ∫ z, F (Function.uncurry (T i) z) ∂ν.prod μ := (integral_prod_symm _ hF).symm
      _ = ∫ u, F u ∂μ := by rw [← integral_map h.measurable.aemeasurable hmeas, h.map_eq]
      _ = _ := ih.2

theorem hidden_average_product_integral [Fintype ι] (s a : ι → α → 𝕜)
    (hs : ∀ i j, i ≠ j → ∀ g u, s j (T i g u) = s j u)
    (ha : ∀ i j, i ≠ j → ∀ g u, a j (T i g u) = a j u)
    (hav : ∀ i u, (∫ g, s i (T i g u) ∂ν) = a i u)
    (B : α → 𝕜) (hB : ∀ i g u, B (T i g u) = B u)
    (hf : Integrable (fun u => B u * ∏ j, s j u) μ) :
    Integrable (fun u => B u * ∏ j, a j u) μ ∧
    (∫ u, B u * (∏ j, a j u) ∂μ) = ∫ u, B u * (∏ j, s j u) ∂μ := by
  have he := hiddenFold_integral ν T hm ht (Finset.univ : Finset ι).toList hf
  rw [hidden_average_product ν T s a hs ha hav B hB] at he
  exact he

/-- Real Wilson factors, a real untouched bulk, and a complex Berezin reading. -/
theorem hidden_average_product_weight [Fintype ι] (s a : ι → α → ℝ)
    (hs : ∀ i j, i ≠ j → ∀ g u, s j (T i g u) = s j u)
    (ha : ∀ i j, i ≠ j → ∀ g u, a j (T i g u) = a j u)
    (hav : ∀ i u, (∫ g, s i (T i g u) ∂ν) = a i u)
    (W : α → ℝ) (hW : ∀ i g u, W (T i g u) = W u)
    (F : α → ℂ) (hF : ∀ i g u, F (T i g u) = F u)
    (hf : Integrable (fun u => ((W u * (∏ j, s j u) : ℝ) : ℂ) * F u) μ) :
    Integrable (fun u => ((W u * (∏ j, a j u) : ℝ) : ℂ) * F u) μ ∧
    (∫ u, ((W u * (∏ j, a j u) : ℝ) : ℂ) * F u ∂μ) =
      ∫ u, ((W u * (∏ j, s j u) : ℝ) : ℂ) * F u ∂μ := by
  have shuffle (r : ι → α → ℝ) :
      (fun u => ((W u * (∏ j, r j u) : ℝ) : ℂ) * F u) =
        fun u => ((W u : ℂ) * F u) * ∏ j, (r j u : ℂ) := by
    funext u
    rw [Complex.ofReal_mul, Complex.ofReal_prod, mul_right_comm]
  rw [shuffle s] at hf
  rw [shuffle a, shuffle s]
  exact hidden_average_product_integral ν T hm ht
    (fun j u => (s j u : ℂ)) (fun j u => (a j u : ℂ))
    (fun i j hij g u => congrArg Complex.ofReal (hs i j hij g u))
    (fun i j hij g u => congrArg Complex.ofReal (ha i j hij g u))
    (fun i u => by rw [integral_complex_ofReal, hav])
    (fun u => (W u : ℂ) * F u) (fun i g u => by rw [hW, hF]) hf

end Integral
end
end Paper.Occupied

/-! # Exact factorization over the disjoint six-face stars

Each star uses only the visible links and its own hidden edge. Averaging
that edge against normalized Haar leaves a function of the visible links.
The identities do not divide by a cutoff value or by a star integral.
-/
set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+} {U V : GaugeField (N*2)} {x y : Lattice N}

def hiddenTouched (N : ℕ+) : Finset (Lattice (N*2) × Fin 4 × Fin 4) :=
  Finset.univ.biUnion (hiddenFaces (N:=N))

def hiddenBulk (β : ℝ) (w : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  ∏ p ∈ (hiddenTouched N)ᶜ, if p.2.1 < p.2.2 then
    hiddenWeight β w (plaquette U p.1 p.2.1 p.2.2) else 1

def hiddenStar (β : ℝ) (w : SU2 → ℝ) (x : Lattice N) (U : GaugeField (N*2)) : ℝ :=
  ∏ p ∈ hiddenFaces x, hiddenWeight β w (plaquette U p.1 p.2.1 p.2.2)

def hiddenStarMean (β : ℝ) (w : SU2 → ℝ) (x : Lattice N) (U : GaugeField (N*2)) : ℝ :=
  ∫ g, hiddenStar β w x (hiddenMove x g U) ∂haar

variable (β : ℝ) (w : SU2 → ℝ)

theorem wilsonWeight_hidden (U : GaugeField (N*2)) :
    wilsonWeight β w U = hiddenBulk β w U * ∏ x : Lattice N, hiddenStar β w x U := by
  let f (p : Lattice (N*2) × Fin 4 × Fin 4) :=
    if p.2.1 < p.2.2 then hiddenWeight β w (plaquette U p.1 p.2.1 p.2.2) else 1
  have hd : Set.PairwiseDisjoint ((Finset.univ : Finset (Lattice N)) : Set (Lattice N)) (hiddenFaces (N:=N)) :=
    fun _ _ _ _ h => hiddenFaces_disjoint h
  have hs : (∏ p ∈ hiddenTouched N, f p) = ∏ x : Lattice N, hiddenStar β w x U := by
    rw [hiddenTouched,Finset.prod_biUnion hd]
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold hiddenStar
    exact Finset.prod_congr rfl fun p hp => if_pos (hiddenFaces_order hp)
  rw [← hs]
  exact (Finset.prod_compl_mul_prod (hiddenTouched N) f).symm

private theorem hidden_face_visible {z : Lattice (N*2)} {i j : Fin 4} (hij : i < j)
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e)
    (localEq : ∀ x : Lattice N, (z,i,j) ∈ hiddenFaces x → U (hiddenLink x) = V (hiddenLink x)) :
    plaquette U z i j = plaquette V z i j := by
  have he (e) (hp : (z,i) = e ∨ (z + unitStep i,j) = e ∨
      (z + unitStep j,i) = e ∨ (z,j) = e) : U e = V e := by
    by_cases ha : e ∈ Set.range (hiddenLink (N:=N))
    · obtain ⟨x,rfl⟩ := ha
      exact localEq x ((mem_hiddenFaces_iff_edges x z i j).mpr ⟨hij,hp⟩)
    · exact h e ha
  rw [plaquette,plaquette,he (z,i) (Or.inl rfl),
    he (z + unitStep i,j) (Or.inr (Or.inl rfl)),
    he (z + unitStep j,i) (Or.inr (Or.inr (Or.inl rfl))),
    he (z,j) (Or.inr (Or.inr (Or.inr rfl)))]

theorem hiddenBulk_congr
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) :
    hiddenBulk β w U = hiddenBulk β w V := by
  unfold hiddenBulk
  refine Finset.prod_congr rfl fun p hp => ?_
  split_ifs with hij
  · have hn := Finset.mem_compl.mp hp
    unfold hiddenTouched at hn
    rw [hidden_face_visible hij h (fun x hx =>
      (hn (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)).elim)]
  · rfl

theorem hiddenStar_congr
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e)
    (hx : U (hiddenLink x) = V (hiddenLink x)) :
    hiddenStar β w x U = hiddenStar β w x V := by
  unfold hiddenStar
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hidden_face_visible (hiddenFaces_order hp) h (fun y hy => by
    rw [hiddenFaces_unique hy hp]
    exact hx)]

private theorem hiddenMove_visible (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → hiddenMove x g U e = U e :=
  fun e he => hiddenMove_else e (fun h => he ⟨x,h.symm⟩)

theorem hiddenBulk_move (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    hiddenBulk β w (hiddenMove x g U) = hiddenBulk β w U :=
  hiddenBulk_congr β w (hiddenMove_visible x g U)

theorem hiddenStar_other (hne : x ≠ y) (g : SU2) (U : GaugeField (N*2)) :
    hiddenStar β w y (hiddenMove x g U) = hiddenStar β w y U :=
  hiddenStar_congr β w (hiddenMove_visible x g U)
    (hiddenMove_else _ fun h => hne (hiddenLink_injective h.symm))

/-- Replacing the link by an independent Haar element gives exactly the
same star integral as multiplying its present value on the left. -/
theorem hiddenStarMean_update (x : Lattice N) (U : GaugeField (N*2)) :
    hiddenStarMean β w x U =
      ∫ g, hiddenStar β w x (Function.update U (hiddenLink x) g) ∂haar := by
  let f := fun g => hiddenStar β w x (Function.update U (hiddenLink x) g)
  refine Eq.trans ?_ ((haar_right (U (hiddenLink x))).integral_comp
    (MeasurableEquiv.mulRight (U (hiddenLink x))).measurableEmbedding f)
  unfold hiddenStarMean
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  change hiddenStar β w x (hiddenMove x g U) =
    hiddenStar β w x (Function.update U (hiddenLink x) (g * U (hiddenLink x)))
  apply congrArg (hiddenStar β w x)
  funext e
  by_cases he : e = hiddenLink x
  · subst e
    simp [hiddenMove]
  · rw [hiddenMove_else _ he,Function.update_of_ne he]

/-- After averaging, even simultaneous changes of all hidden links cancel. -/
theorem hiddenStarMean_congr (x : Lattice N)
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) :
    hiddenStarMean β w x U = hiddenStarMean β w x V := by
  rw [hiddenStarMean_update,hiddenStarMean_update]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  apply hiddenStar_congr
  · intro e he
    have hn : e ≠ hiddenLink x := fun k => he ⟨x,k.symm⟩
    rw [Function.update_of_ne hn,Function.update_of_ne hn,h e he]
  · simp

theorem hiddenStarMean_move (x y : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    hiddenStarMean β w y (hiddenMove x g U) = hiddenStarMean β w y U :=
  hiddenStarMean_congr β w y (hiddenMove_visible x g U)

variable {w}

theorem hiddenStar_nonneg (hw : IsCutoff w) (x : Lattice N) (U : GaugeField (N*2)) :
    0 ≤ hiddenStar β w x U := by
  unfold hiddenStar hiddenWeight
  exact Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hw.nonneg _)

theorem hiddenBulk_nonneg (hw : IsCutoff w) (U : GaugeField (N*2)) :
    0 ≤ hiddenBulk β w U := by
  unfold hiddenBulk
  refine Finset.prod_nonneg fun _ _ => ?_
  split
  · exact mul_nonneg (Real.exp_pos _).le (hw.nonneg _)
  · exact zero_le_one

theorem hiddenStarMean_nonneg (hw : IsCutoff w) (x : Lattice N) (U : GaugeField (N*2)) :
    0 ≤ hiddenStarMean β w x U :=
  integral_nonneg fun _ => hiddenStar_nonneg β hw x _

private theorem hiddenFace_continuous (hw : IsCutoff w) (p : Lattice (N*2) × Fin 4 × Fin 4) :
    Continuous fun U => hiddenWeight β w (plaquette U p.1 p.2.1 p.2.2) := by
  unfold hiddenWeight
  have q := plaquette_continuous (M:=N*2) p.1 p.2.1 p.2.2
  refine (Real.continuous_exp.comp (continuous_const.mul ?_)).mul (hw.continuous.comp q)
  exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp q))

theorem hiddenStar_continuous (hw : IsCutoff w) (x : Lattice N) :
    Continuous (hiddenStar β w x) := by
  unfold hiddenStar
  exact continuous_finsetProd _ fun p _ => hiddenFace_continuous β hw p

theorem hiddenBulk_continuous (hw : IsCutoff w) (N : ℕ+) :
    Continuous (hiddenBulk (N:=N) β w) := by
  unfold hiddenBulk
  refine continuous_finsetProd _ fun p _ => ?_
  split_ifs
  · exact hiddenFace_continuous β hw p
  · exact continuous_const

theorem hiddenStarMean_continuous (hw : IsCutoff w) (x : Lattice N) :
    Continuous (hiddenStarMean β w x) := by
  have hs := hiddenStar_continuous β hw x
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  unfold hiddenStarMean
  refine continuous_of_dominated (bound:=fun _ => C) (fun U => ?_)
    (fun U => ae_of_all _ fun g => hC (hiddenMove x g U) trivial)
    (integrable_const _) (ae_of_all _ fun g => ?_)
  · have h : Continuous fun g : SU2 => hiddenMove x g U := by
      refine continuous_pi fun e => ?_
      unfold hiddenMove
      split_ifs
      · exact continuous_id.mul continuous_const
      · exact continuous_const
    exact (hs.comp h).aestronglyMeasurable
  · exact hs.comp (show Continuous (hiddenMove x g) by
      exact continuous_pi fun e => continuous_const.mul (continuous_apply e))

end Paper.Occupied
end

/-! # Remove all selected links before comparing source integrals -/
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped ContDiff
noncomputable section
variable {N : ℕ+} {β : ℝ} {w : SU2 → ℝ}

theorem hiddenMove_joint (x : Lattice N) :
    Measurable (Function.uncurry (hiddenMove x)) := by
  refine Continuous.measurable (continuous_pi fun e => ?_)
  change Continuous (fun p : SU2 × GaugeField (N*2) =>
    (if e = hiddenLink x then p.1 else 1) * p.2 e)
  exact (show Continuous (fun p : SU2 × GaugeField (N*2) =>
    if e = hiddenLink x then p.1 else (1:SU2)) by
      split_ifs <;> first | exact continuous_fst | exact continuous_const).mul
    ((continuous_apply e).comp continuous_snd)

/-- An effective density on the other links, written on the same product
space. The unused factors have probability one. -/
def hiddenMarginal (β : ℝ) (w : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  hiddenBulk β w U * ∏ x : Lattice N, hiddenStarMean β w x U

theorem hiddenMarginal_congr {U V : GaugeField (N*2)}
    (h : ∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) :
    hiddenMarginal β w U = hiddenMarginal β w V := by
  rw [hiddenMarginal,hiddenMarginal,hiddenBulk_congr β w h]
  exact congrArg _ (Finset.prod_congr rfl fun x _ => hiddenStarMean_congr β w x h)

theorem hiddenMarginal_integral (F : GaugeField (N*2) → ℂ)
    (hF : ∀ U V, (∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) → F U = F V)
    (hi : Integrable (fun U => (wilsonWeight β w U : ℂ) * F U) (gaugeMeasure (N*2))) :
    Integrable (fun U => (hiddenMarginal β w U : ℂ) * F U) (gaugeMeasure (N*2)) ∧
    (∫ U, (hiddenMarginal β w U : ℂ) * F U ∂gaugeMeasure (N*2)) =
      ∫ U, (wilsonWeight β w U : ℂ) * F U ∂gaugeMeasure (N*2) := by
  simp_rw [wilsonWeight_hidden] at hi ⊢
  refine hidden_average_product_weight haar (hiddenMove (N:=N)) hiddenMove_joint hiddenMove_preserving
    (hiddenStar β w) (hiddenStarMean β w) (fun i j he => hiddenStar_other β w he)
    (fun i j _ => hiddenStarMean_move β w i j) (fun i U => rfl)
    (hiddenBulk β w) (hiddenBulk_move β w) F ?_ hi
  exact fun i g U => hF _ _ fun e h => hiddenMove_else e fun p => h ⟨i,p.symm⟩

/-- Only the full integrand has to be integrable. -/
def marginalIntegral (β : ℝ) (w : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U, (hiddenMarginal β w U : ℂ) * berezin
    (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
      ∂gaugeMeasure (N*2)

theorem marginalIntegral_eq {O : GaugeField (N*2) → Grassmann N}
    (hi : Integrable (ConnectedCutoff.reading β w O) (gaugeMeasure (N*2)))
    (ho : ∀ U V, (∀ e, e ∉ Set.range (hiddenLink (N:=N)) → U e = V e) → O U = O V) :
    marginalIntegral β w O = latticeIntegral β w O := by
  refine (hiddenMarginal_integral (β:=β) (w:=w) (fun U => berezin
    (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)) ?_ hi).2
  intro U V h
  rw [hidden_fermionLinks h,ho U V h]

variable {k : ℕ} (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : (Fin k → Space) → ℂ)

def marginalCorrelation (N : ℕ+) (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
    (marginalIntegral β w (column x l Z) / marginalIntegral (N:=N) β w (fun _ => 1))

theorem marginalCorrelation_eq
    (hi : ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
      Integrable (ConnectedCutoff.reading β w O) (gaugeMeasure (N*2))) :
    marginalCorrelation N a β w Z l f = latticeCorrelation (N:=N) a β w Z l f := by
  apply Finset.sum_congr rfl
  intro x _
  rw [marginalIntegral_eq (hi _ (column_tame x l Z)) (fun _ _ h => hidden_column h x l Z),
    marginalIntegral_eq (hi _ (tame_const 1)) (fun _ _ _ => rfl)]
  rfl

theorem marginalCorrelation_smooth (N : ℕ+) (β : ℝ) (hw : IsCutoff w) :
    marginalCorrelation N a β w Z l f = latticeCorrelation (N:=N) a β w Z l f :=
  marginalCorrelation_eq a Z l f (fun _ h => ConnectedCutoff.finite hw h)

theorem marginalCorrelation_sharp (N : ℕ+) (b : ℝ) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/2000)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    marginalCorrelation N a 0 (actionCutoff t b p) Z l f =
      latticeCorrelation (N:=N) a 0 (actionCutoff t b p) Z l f :=
  marginalCorrelation_eq a Z l f (fun _ h => (action_finite hp ht hs h).1)

end
end Paper.Occupied
