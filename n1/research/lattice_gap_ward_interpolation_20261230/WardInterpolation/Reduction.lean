import WardInterpolation.OrderedParity
import WardInterpolation.OddWindow
import WardInterpolation.Half
import WardInterpolation.Classes

/-! The native six-to-seven test has 24 complex coefficients and no
scalar counterterm. Every finite block can use different coefficients.
The rest of the filtration retains the general paired test. -/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MassLift WardWeights
open LatticeGap.FilledWeightSevenHalves
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.NameList
open LatticeDag.Symmetry LatticeDag.OneMap
set_option maxHeartbeats 850000

namespace WardInterpolation.Native

variable {P : Programme} (R' : Renormalization P.tr) (J : Fin 4 → Label)

/-- A raw AP test with the original ordering of the two products.
The 24 numbers are chosen *before* both tail indices. -/
def Trials : Prop :=
  ∀ a : SpinPair, ∀ S : Finset (Probe P), S.card ≤ 25 →
    ∀ ε : ℝ, 0 < ε → ∃ c : CurrentIndex → ℂ, ∀ p ∈ S, ∀ᶠ d in tailFilter,
      ‖flux R' p.s J (pairLabel a).val p.g p.F p.l d.1 d.2 -
        corrAO R' (p.s.p d.1) (p.s.c d.2) ((mix c, p.g) :: p.l)‖ < ε

variable (cov : ∀ V, fam R' (lpar V) = fpar (fam R' V))
  (odd : ∀ μ, lpar (J μ) = -J μ)

include cov odd in
theorem project_fit {V y : Label} (hv : lpar V = V)
    (e : observe (observations R') y = correct (observations R') (current R' J) V) :
    observe (observations R') ((1 / 2 : ℂ) • (y - lpar y)) =
      correct (observations R') (current R' J) V := by
  have h : observe (observations R') (lpar y) =
      -correct (observations R') (current R' J) V := by
    funext p
    have a : observe (observations R') (lpar y) p =
        observe (observations R') y (flipped p) := by
      change ((0 : Value), readArray ((observations R').insert p (lpar y))) =
        (0, readArray ((observations R').insert (flipped p) y))
      rw [insert_par cov]
    rw [a, e]
    exact corrected_odd cov odd p hv
  rw [map_smul, map_sub, e, h]
  module

include cov odd in
theorem trials_iff :
    Trials R' J ↔ SixTests (observations R') (current R' J) := by
  constructor
  · intro h a S _
    have v := even_six (pairLabel a)
    obtain ⟨y, hy, eq⟩ := (finite_iff (observations R') (current R' J)
      (D := oddOutputs) (pairLabel a).val).mp (by
        intro T hT ε hε
        obtain ⟨c, hc⟩ := h a T (hT.trans (at_most_25 _)) ε hε
        refine ⟨mix c, ⟨c, rfl⟩, fun p hp => ⟨0, ?_⟩⟩
        rw [anchor_zero cov odd p v]
        filter_upwards [hc p hp] with d hd
        refine ⟨by simpa using hε, ?_⟩
        rw [zero_mul, add_zero]
        exact hd)
    exact test_of_exact _ _ ((odd_exact y).mp hy).1 fun p _ => congrFun eq p
  · intro h a S _ ε hε
    obtain ⟨d, hd⟩ := (six_criterion _ _).mp h
    have v := even_six (pairLabel a)
    obtain ⟨c, hc⟩ := project_mem (assemble_mem (d (pairLabel a)))
    have e := project_fit R' J cov odd v (hd (pairLabel a))
    rw [← hc] at e
    refine ⟨c, fun p _ => ?_⟩
    have hm := matches_of_read (observations R') (current R' J) (congrFun e p)
    rw [anchor_zero cov odd p v, map_zero, map_zero] at hm
    have he := hm.2
    rw [zero_smul, add_zero] at he
    have hb := Metric.tendsto_nhds.mp he ε hε
    simp only [dist_zero_right] at hb
    exact hb

variable (n : Names)

/-- The layers below six are empty of nonzero labels. At six the
24-column test replaces all paired tests. -/
def Reduced (G : ℕ → Set Label) : Prop :=
  (∀ α, Trials R' (fun μ => n.J μ α)) ∧
  ∀ α k, 7 ≤ k → ∀ V ∈ G k, ∀ S : Finset (Probe P),
    S.card ≤ budget (observations R') (Label.dim (k + 1)) →
    TestOn (observations R') (current R' (fun μ => n.J μ α)) (Label.dim (k + 1)) V S

include cov in
theorem reduced_iff (hj : ∀ μ α, lpar (n.J μ α) = -n.J μ α)
    (G : ℕ → Set Label) (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k) :
    Reduced R' n G ↔ ∃ d : Fin 2 → Module.End ℂ Label,
      WardBesideHalf P R' (install n d) ∧ Shift (install n d) := by
  constructor
  · intro h
    apply (ward_iff R' n G span).mp
    intro α k V hV S hs
    have hv : V ∈ Label.dim k := by rw [← span k]; exact Submodule.subset_span hV
    rcases lt_trichotomy k 6 with hk | rfl | hk
    · have h5 := labelDim_mono (by omega : k ≤ 5) hv
      rw [labelDim_five] at h5
      have zero : V = 0 := h5
      exact test_of_exact _ _ (zero_mem _) (by intro p _; simp [zero])
    · have h6 := (trials_iff R' _ cov (fun μ => hj μ α)).mp (h.1 α)
      obtain ⟨d, hd⟩ := (six_criterion _ _).mp h6
      exact test_of_exact _ _ (assemble_mem (d ⟨V,hv⟩)) fun p _ => congrFun (hd ⟨V,hv⟩) p
    · exact h.2 α k hk V hV S hs
  · rintro ⟨d, hw, dim⟩
    have eq (α) := (flux_iff R' (fun μ => n.J μ α) (d α)).mp (hw α)
    refine ⟨fun α => (trials_iff R' _ cov (fun μ => hj μ α)).mpr ?_, ?_⟩
    · intro a S _
      exact test_of_exact _ _ (dim α 6 _ (pairLabel a).property).1
        fun p _ => congrFun (eq α (pairLabel a).val) p
    · intro α k _ V hV
      exact (ward_iff R' n G span).mpr ⟨d, hw, dim⟩ α k V hV

include cov in
/-- The two frozen targets in their original types. No other finite
name conditions are inferred from tests on the variations. -/
theorem install_reduced (hj : ∀ μ α, lpar (n.J μ α) = -n.J μ α)
    (G : ℕ → Set Label) (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k)
    (h : Reduced R' n G) (m : MirrorNames n) (hφ : n.φ ∈ Label.dim 6)
    (hφb : n.φb ∈ Label.dim 6) (hR : ∀ μ, n.R μ ∈ Label.dim 6) :
    ∃ d : Fin 2 → Module.End ℂ Label,
      WardBesideHalf P R' (install n d) ∧ Action.NameDims (install n d) ∧
        Construct.MirrorList (install n d) := by
  obtain ⟨d, hw, dim⟩ := (reduced_iff R' cov n hj G span).mp h
  exact ⟨d, hw, install_dims n d hφ hφb hR dim, install_mirror n d m⟩

end WardInterpolation.Native
end
