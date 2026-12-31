import TargetReconstruction.AlgebraFromLower.Nodes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Nested real cutoffs and finite sums for the approximation -/

namespace TargetReconstruction.LowerAlgebra.A_Pass
open Paper Filter Lower Lower.Passage Words
open scoped Topology ComplexConjugate Manifold
noncomputable section

variable {V : Type} {W : Word V → ℂ} {U B : Set Space}
  {p q w : Word V} {χ ψ : Test}

/-- A real cutoff surrounding a set and missing the outside fields. -/
structure Cut (χ : Test) (B : Set Space) (w : Word V) : Prop where
  compact : HasCompactSupport χ
  real : ∀ x, conj (χ x) = χ x
  covers : B ⊆ zone χ
  away : Away (tsupport χ) w

theorem cutExists (hb : IsCompact B) (ha : Away B w) : ∃ χ, Cut χ B w := by
  let C := ⋃ a ∈ {a | a ∈ w}, tsupport a.2
  have hc : IsClosed C := w.finite_toSet.isClosed_biUnion fun _ _ => isClosed_tsupport _
  have sub : B ⊆ Cᶜ := by
    intro x hx h
    obtain ⟨a,ha',hx'⟩ := Set.mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (ha a ha') hx hx'
  obtain ⟨L,hl,bl,lc⟩ := exists_compact_between hb hc.isOpen_compl sub
  obtain ⟨O,ho,bo,ol⟩ := normal_exists_closure_subset hb.isClosed isOpen_interior bl
  obtain ⟨g,hg,_,hs,hg1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n := ⊤) 𝓘(ℝ, Space) isOpen_interior isClosed_closure ol
  have hsub : tsupport g ⊆ L := by
    apply closure_minimal _ hl.isClosed
    rw [hs]
    exact interior_subset
  have supp := (show HasCompactSupport g from
    hl.of_isClosed_subset (isClosed_tsupport _) hsub).comp_left (g := Complex.ofReal)
      Complex.ofReal_zero
  let φ : Test := supp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp hg))
  have bound : tsupport φ ⊆ Cᶜ :=
    (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero g).trans (hsub.trans lc)
  refine ⟨φ,supp,fun x => Complex.conj_ofReal (g x),bo.trans (interior_maximal ?_ ho),?_⟩
  · intro x hx
    change (g x : ℂ) = 1
    rw [(hg1 x).mp (subset_closure hx),Complex.ofReal_one]
  · intro e he
    exact Set.disjoint_left.mpr fun _ hx hy => bound hx (Set.mem_iUnion₂.mpr ⟨e,he,hy⟩)

theorem region {e : V × Test} (hd : Disjoined (p ++ e :: q)) :
    ∃ (U : Set Space) (χ ψ : Test), IsOpen U ∧ tsupport e.2 ⊆ U ∧
      Beside U (p ++ q) ∧ Cut χ (tsupport ψ) (p ++ q) ∧ Cut ψ (closure U) (p ++ q) := by
  obtain ⟨h,hc,ha⟩ := slot.mp hd
  obtain ⟨ψ,hψ⟩ := cutExists hc.isCompact ha
  obtain ⟨χ,hχ⟩ := cutExists hψ.compact.isCompact hψ.away
  obtain ⟨U,ho,hu,hz⟩ := normal_exists_closure_subset (isClosed_tsupport _) isOpen_interior hψ.covers
  exact ⟨U,χ,ψ,ho,hu,⟨h,fun a ha => (hψ.away a ha).mono_left (hz.trans (zoneSub ψ))⟩,
    hχ,⟨hψ.compact,hψ.real,hz,hψ.away⟩⟩

theorem enclose (hχ : Cut χ (tsupport ψ) p) (hψ : Cut ψ (closure U) p)
    (hw : ∀ a ∈ w, tsupport a.2 ⊆ U) : Nested χ ψ w p := by
  have sub (a) (ha : a ∈ w) := ((hw a ha).trans subset_closure).trans hψ.covers
  have one : ∀ x ∈ tsupport ψ, ∀ᶠ y in 𝓝 x, χ y = 1 :=
    fun _ hx => mem_interior_iff_mem_nhds.mp (hχ.covers hx)
  exact ⟨⟨⟨hχ.compact,fun a ha x hx => one x (zoneSub ψ (sub a ha hx)),hχ.away⟩,hχ.real⟩,
    ⟨⟨hψ.compact,fun a ha _ hx => mem_interior_iff_mem_nhds.mp (sub a ha hx),hψ.away⟩,hψ.real⟩,one⟩

theorem pairBeside (hb : Beside U p) (hχ : Cut χ (tsupport ψ) p) (hψ : Cut ψ (closure U) p)
    (a b : V) (μ ν : Fin 4) : Beside U ((a,der μ χ) :: (b,der ν ψ) :: p) := by
  have inner := shellBeside hb hψ.compact hψ.away b ν ((zoneDer ψ ν).mono_left hψ.covers)
  have sub := ((hψ.covers.trans (zoneSub ψ)).trans hχ.covers)
  apply besideSlot (p := []) (s := (b,der ν ψ) :: p) (e := (a,der μ χ)) inner
    (hχ.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (derSub μ χ)) _
    ((zoneDer χ μ).mono_left sub)
  change Away (tsupport (der μ χ)) ((b,der ν ψ) :: p)
  unfold Away
  rw [List.forall_mem_cons]
  exact ⟨((zoneDer χ μ).mono_left ((derSub ν ψ).trans hχ.covers)).symm,
    fun e he => (hχ.away e he).mono_left (derSub μ χ)⟩

theorem scale {F : Word V → ℂ} (c : ℂ) (h : Controlled W U F) :
    Controlled W U (fun w => c * F w) := by
  obtain ⟨l,hl,H⟩ := h
  refine ⟨l,hl,fun ε hε => ?_⟩
  have hp : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨δ,hδ,h⟩ := H _ (div_pos hε hp)
  refine ⟨δ,hδ,fun e E he => ?_⟩
  have eq : evalSum E (fun w => c * F w) = c * evalSum E F := by
    clear he
    induction E with
    | nil => simp [evalSum]
    | cons x E ih =>
      simp only [evalSum,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,mul_add,mul_left_comm x.1 c]
  rw [eq, ← mul_sub, norm_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
    ((le_div_iff₀ hp).mp (h e E he))

theorem shells (hb : Beside U (p ++ q)) (hχ : Cut χ (tsupport ψ) (p ++ q))
    (hψ : Cut ψ (closure U) (p ++ q)) (J K : Fin 4 → V) :
    Controlled W U (fun w => nested W J K χ ψ (p ++ w ++ q)) := by
  let term := fun μ ν w => wt μ * wt ν *
    W ((J μ,der μ χ) :: (K ν,der ν ψ) :: (p ++ w ++ q))
  apply fourSum (fun μ w => ∑ ν, term μ ν w)
  intro μ
  apply fourSum (term μ)
  intro ν
  exact scale (wt μ * wt ν) (atom (p := (J μ,der μ χ) :: (K ν,der ν ψ) :: p) (s := q)
    (pairBeside hb hχ hψ _ _ _ _))

def sides (W : Word V → ℂ) (p q w : Word V) (μ : Fin 4) :=
  ((moves μ p).map fun x => W (x ++ w ++ q)).sum +
    ((moves μ q).map fun x => W (p ++ w ++ x)).sum

theorem derivatives (hb : Beside U (p ++ q)) (s : Fin 4 → ℂ) :
    Controlled W U (fun w => ∑ μ, s μ * sides W p q w μ) := by
  apply fourSum (fun μ w => s μ * sides W p q w μ)
  intro μ
  apply scale
  apply Controlled.add
  · apply listSum _ (fun x w => W (x ++ w ++ q))
    intro x hx
    obtain ⟨a,b,v,f,rfl,rfl⟩ := moved hx
    apply atom
    simp only [List.append_assoc,List.cons_append] at hb ⊢
    exact smaller hb (derSub _ _)
  · apply listSum _ (fun x w => W (p ++ w ++ x))
    intro x hx
    obtain ⟨a,b,v,f,rfl,rfl⟩ := moved hx
    apply atom
    rw [← List.append_assoc] at hb ⊢
    exact smaller hb (derSub _ _)

end
end TargetReconstruction.LowerAlgebra.A_Pass
