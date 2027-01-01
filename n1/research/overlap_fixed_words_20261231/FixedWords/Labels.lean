import FixedWords.Reality
import LatticeDag.Split.Fields.Assemble2

/-! The adjoint of a null label and rotation covariance, following Labels and Assemble2. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Matrix LatticeDag.Symmetry
open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes
open scoped ComplexConjugate

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

section
variable (hA : Basis R z D) (hT : LatticeTranslation R) (s : Selection R) {G : Points} {o : Ops} (pt : PointClauses s.S G o)
  (adj : ∀ V, D.θ 0 V - o.star V ∈ null G)
include hA adj

include hT pt in
/-- As `null_fixed`. Of the rotations only the parity on the null labels and their adjoints is used. -/
theorem null_from_parity (par : ∀ V ∈ null G ⊔ Submodule.map o.star (null G), o.par V ∈ null G ⊔ Submodule.map o.star (null G)) :
    ∀ V ∈ null G, o.star V ∈ null G := by
  -- one starred null label at ordered times
  have z1 : ∀ k (i : Fin k) (V : Fin k → Label) (x : Fin k → E4), (∃ W ∈ null G, V i = o.star W) → (∀ a b, a < b → x a 0 < x b 0) → G k x V = 0 := by
    rintro k i V x ⟨W, hW, e⟩ hx
    refine zero_of_ordered (g := fun x => G k x V) (pt.smooth k V).continuousOn (fun f hf => ?_) hx
    rw [← pt.kernel k V f hf]
    choose Y hY using fun j => star_onto hA.conventions adj (G := G) (V j)
    let U : Fin k → Label := fun j => if j = i then W else Y j
    have hU : ∀ j, V j - o.star (U j) ∈ null G := fun j => by
      by_cases h : j = i
      · subst h; simp [U, e]
      · simp only [U, if_neg h]; exact hY j
    rw [S_mod pt hf hU]
    -- the reflected word
    let l : Wd := List.ofFn fun j : Fin k => (U j.rev, theta (f j.rev))
    have hl : Ordered l := tuple_ordered (ordered_theta hf)
    have hr : Reflected o l (List.ofFn fun j => (o.star (U j), f j)) := by
      unfold Reflected
      rw [List.forall₂_iff_get]
      refine ⟨by simp [l], fun j h1 h2 => ?_⟩
      simp only [l, List.length_ofFn] at h1
      have h3 : k - 1 - j < k := by omega
      have e : Fin.rev ⟨j, h1⟩ = ⟨k - 1 - j, h3⟩ := by ext; simp [Fin.val_rev]; omega
      simp only [l, List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, e]
      exact ⟨trivial, fun x => by rw [theta_apply, Complex.conj_conj]⟩
    have := real_fixed hA hT s pt adj _ _ hl hr
    rw [val_ofFn, val_ofFn] at this
    rw [this, S_congr pt (V' := update (fun j => U j.rev) i.rev 0) (ordered_theta hf) fun x hx => ?_, pt.kernel _ _ _ (ordered_theta hf)]
    · simp [(G k _).map_update_zero]
    · rw [(G k x).map_update_zero]
      have : (fun j : Fin k => U j.rev) = update (fun j => U j.rev) i.rev W := by
        funext j; by_cases h : j = i.rev
        · subst h; simp [U]
        · simp [h]
      rw [this]; exact hW k _ _ x hx
  -- all points
  have : (null G ⊔ (Submodule.map o.star (null G))) ≤ null G := by
    refine null_of_ordered pt _ (fun V hV => ?_) fun k i V x hV hx => ?_
    · exact par _ hV
    · have inj : Injective x := fun a b e => by
        rcases lt_trichotomy a b with l | l | l
        · have := hx a b l; rw [e] at this; exact (lt_irrefl _ this).elim
        · exact l
        · have := hx b a l; rw [e] at this; exact (lt_irrefl _ this).elim
      obtain ⟨a, ha, b, ⟨W, hW, rfl⟩, e⟩ := Submodule.mem_sup.1 hV
      have e2 : V = update V i (a + o.star W) := by rw [e, update_eq_self]
      rw [e2, (G k x).map_update_add, ha k i V x inj, zero_add]
      exact z1 k i _ x ⟨W, hW, by simp⟩ hx
  exact fun V hV => this (Submodule.mem_sup_right ⟨V, hV, rfl⟩)

/-- As `involution_fixed`. -/
theorem involution_from_null (ns : ∀ V ∈ null G, o.star V ∈ null G) (V : Label) : o.star (o.star V) - V ∈ null G := by
  let M : Submodule ℂ Label := Submodule.comap ((o.star.comp o.star : Label →ₗ[ℂ] Label) - LinearMap.id) (null G)
  have : (⊤ : Submodule ℂ Label) ≤ M := by
    rw [← hA.conventions.span, Submodule.span_le]
    intro v hv
    show o.star (o.star v) - v ∈ null G
    have h1 := ns _ (adj v)
    have h2 := adj (D.θ 0 v)
    rw [hA.conventions.theta_theta 0 v hv] at h2
    rw [map_sub] at h1
    have := neg_mem (add_mem h1 h2)
    convert this using 1; abel
  exact this (Submodule.mem_top : V ∈ ⊤)

end

variable {P : Programme}

theorem rotations_fixed {E : Euclid P} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (hA : Basis P.R z D) (hT : LatticeTranslation P.R)
    (hθ : ∀ V, D.θ 0 (lpar V) = lpar (D.θ 0 V)) (pt : PointFunctions P E) (adj : AdjointIsReflection E D) (co : ∀ s, Turns (E.G s) (E.o s)) (l : RotationsOnLabels E) :
    Rotations P E := fun s => by
  have nr := null_rot_of_turns (co s)
  have ns := null_from_parity hA hT s (pt s) (adj s) (par_null nr (adj s) (l.full_turn s) hθ)
  exact ⟨co s, nr, star_rot_of_left nr ns (involution_from_null hA (adj s) ns) (l.reflected s)⟩

end FixedWords

#print axioms FixedWords.null_from_parity
#print axioms FixedWords.involution_from_null
#print axioms FixedWords.rotations_fixed
