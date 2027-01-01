import LatticeSymm.Names
import WardInterpolation.Candidates
import WardInterpolation.Reduction

/-!
# The S and T columns on the original ordered lattice

Use the actual colour pair, spin matrices, factor of one half and
component shift of LatticeSymm. The coefficient pair is only required
to be nonzero. A physical normalization or visibility estimate is a
separate question.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.Symmetry
open LatticeDag.OneMap XuGap.ActualFiniteSU2OverlapU01
open MassLift WardWeights
set_option maxHeartbeats 1200000

namespace WardInterpolation.Native

/-- Both orientations of a plane belong to the same 24-dimensional
subspace, including the diagonal case. -/
theorem pair_in_window (a b i : Fin 4) : LatticeSymm.pair a b i ∈ oddOutputs := by
  refine (odd_exact _).mpr ⟨LatticeSymm.pair_dim _ _ _, ?_⟩
  apply Subtype.ext
  rw [lpar_mk (LatticeSymm.pair a b i) (LatticeSymm.rawPair a b i) rfl]
  change classicalZero.mkQ (par (LatticeSymm.rawPair a b i)) =
    -classicalZero.mkQ (LatticeSymm.rawPair a b i)
  rw [← map_neg]
  apply congrArg classicalZero.mkQ
  simp [LatticeSymm.rawPair, par_ι, Exchange.isGluino, Finset.sum_neg_distrib]

theorem act_in_window {v : LatticeSymm.Column} (h : ∀ i, v i ∈ oddOutputs)
    (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) : LatticeSymm.act A v i ∈ oddOutputs :=
  sum_mem fun j _ => Submodule.smul_mem _ _ (h j)

theorem current_in_window (s t : ℂ) (μ : Fin 4) (α : Fin 2) :
    LatticeSymm.current s t μ α ∈ oddOutputs := by
  have ht (ν i : Fin 4) : LatticeSymm.currentT ν i ∈ oddOutputs :=
    sum_mem fun b _ => act_in_window (pair_in_window ν b) _ _
  have hs (ν i : Fin 4) : LatticeSymm.currentS ν i ∈ oddOutputs :=
    Submodule.smul_mem _ _ (sum_mem fun a _ => sum_mem fun b _ =>
      act_in_window (act_in_window (act_in_window (pair_in_window a b) (gammaSpin ν))
        (gammaSpin b)) (gammaSpin a) i)
  exact add_mem (Submodule.smul_mem _ _ (hs _ _)) (Submodule.smul_mem _ _ (ht _ _))

/-- Recover the precise raw current, coordinate by coordinate, by the
smooth free readings. This does not use an interacting rank assumption. -/
theorem current_recovered (s t : ℂ) (μ : Fin 4) (α : Fin 2) :
    mix (fun q => read q (LatticeSymm.current s t μ α)) = LatticeSymm.current s t μ α := by
  obtain ⟨z, hz⟩ := current_in_window s t μ α
  have h : (fun q => read q (mix z)) = z := by
    funext q
    simpa only [split_assemble, Submodule.coe_zero, zero_add] using read_assemble q (0, z)
  rw [← hz, h]

def sColumn : Currents := LatticeSymm.current 1 0
def tColumn : Currents := LatticeSymm.current 0 1

theorem column_formula (s t : ℂ) : LatticeSymm.current s t = s • sColumn + t • tColumn := by
  funext μ α
  simp [sColumn, tColumn, LatticeSymm.current]

variable {P : Programme} (R' : Renormalization P.tr)

/-- For the two explicit columns, the first residual is zero even at a
finite cutoff for each input of doubled weight six. -/
theorem current_anchor_zero (cov : ∀ V, fam R' (lpar V) = fpar (fam R' V))
    (s t : ℂ) (α : Fin 2) (p : Probe P) (V : Third) :
    (current R' (fun μ => LatticeSymm.current s t μ α)).anchor p V.val = 0 :=
  anchor_zero cov (fun μ => ((odd_exact _).mp (current_in_window s t μ α)).2)
    p (even_six V)

theorem shell_scale (u : Selection P.R) (J : Fin 4 → Label) (c : ℂ)
    (g F : Test) (l : Word Label) (V : Label) :
    shell R' u (c • J) g F l V = c • shell R' u J g F l V := by
  funext d
  change Ordered.flux R' u (c • J) V g F l d.1 d.2 = c • Ordered.flux R' u J V g F l d.1 d.2
  rw [Ordered.flux, Ordered.flux, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    (slot R' (u.p d.1) (u.c d.2) [] (partialT μ F) ((V, g) :: l)).map_smul c (J μ)

/-- Scaling the current also scales the vacuum scalar. -/
theorem scale_flux (J : Fin 4 → Label) (δ : Module.End ℂ Label) (c : ℂ)
    (h : FluxIsVariation P R' J δ) : FluxIsVariation P R' (c • J) (c • δ) := by
  apply (flux_iff R' _ _).mpr
  intro V
  change observe (observations R') (c • δ V) = _
  rw [map_smul, (flux_iff R' J δ).mp h V]
  funext p
  have first : (current R' (c • J)).anchor p V = c • (current R' J).anchor p V :=
    shell_scale R' p.s J c p.g (reference p.g) [] V
  have second : (current R' (c • J)).flux p V = c • (current R' J).flux p V :=
    shell_scale R' p.s J c p.g p.F p.l V
  have display (K : Fin 4 → Label) :
      correct (observations R') (current R' K) V p =
        (readArray ((current R' K).anchor p V) -
           constants (scalar (readArray ((current R' K).anchor p V))),
         readArray ((current R' K).flux p V) -
           scalar (readArray ((current R' K).anchor p V)) • readArray ((observations R').word p)) :=
    rfl
  rw [Pi.smul_apply, display J, display (c • J), first, second]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_assoc]

def Realizes (n : Names) : Prop :=
  ∃ d : Fin 2 → Module.End ℂ Label,
    WardBesideHalf P R' (install n d) ∧ Shift (install n d)

theorem realizes_scale {n m : Names} (c : ℂ) (hm : m.J = c • n.J)
    (h : Realizes R' n) : Realizes R' m := by
  obtain ⟨d, hw, hd⟩ := h
  refine ⟨fun α => c • d α, ?_, shift_pair m _ (fun α k V hv =>
    Submodule.smul_mem _ c (hd α k V hv).1)⟩
  intro α
  change FluxIsVariation P R' (fun μ => m.J μ α) (c • d α)
  rw [hm]
  exact scale_flux R' (fun μ => n.J μ α) (d α) c (hw α)

/-- Decide existence for some nonzero pair of coefficients without
assuming either column is physically preferred. One of the two charts
must work for *every* pair of questions. -/
theorem two_columns_iff (G : ℕ → Set Label)
    (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) (n : Names) :
    (TwoBlocks R' G sColumn tColumn ∨ TwoBlocks R' G tColumn sColumn) ↔
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ Realizes R' (LatticeSymm.names s t n) := by
  have a : TwoBlocks R' G sColumn tColumn ↔
      ∃ z : ℂ, Realizes R' (LatticeSymm.names 1 z n) := by
    apply line_ward_iff R' G span (fun z => LatticeSymm.names 1 z n)
    intro z
    change LatticeSymm.current 1 z = _
    rw [column_formula, one_smul]
  have b : TwoBlocks R' G tColumn sColumn ↔
      ∃ z : ℂ, Realizes R' (LatticeSymm.names z 1 n) := by
    apply line_ward_iff R' G span (fun z => LatticeSymm.names z 1 n)
    intro z
    change LatticeSymm.current z 1 = _
    rw [column_formula, one_smul, add_comm]
  have scale (s t c : ℂ) : (LatticeSymm.names (c * s) (c * t) n).J =
      c • (LatticeSymm.names s t n).J := by
    change LatticeSymm.current (c * s) (c * t) = c • LatticeSymm.current s t
    rw [column_formula, column_formula s t, smul_add, smul_smul, smul_smul]
  rw [a, b]
  constructor
  · rintro (⟨z, h⟩ | ⟨z, h⟩)
    · exact ⟨1, z, Or.inl one_ne_zero, h⟩
    · exact ⟨z, 1, Or.inr one_ne_zero, h⟩
  · rintro ⟨s, t, hst, h⟩
    rcases hst with hs | ht
    · have e := realizes_scale R' s⁻¹ (scale s t s⁻¹) h
      rw [inv_mul_cancel₀ hs] at e
      exact Or.inl ⟨_, e⟩
    · have e := realizes_scale R' t⁻¹ (scale s t t⁻¹) h
      rw [inv_mul_cancel₀ ht] at e
      exact Or.inr ⟨_, e⟩

end WardInterpolation.Native
end
