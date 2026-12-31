import TargetReconstruction.Cone.CurrentSmall
import TargetReconstruction.Cone.Star
import TargetReconstruction.Cone.Order
import TargetReconstruction.Cone.Var
import TargetReconstruction.Cone.Turn
import TargetReconstruction.Cone.Model
import TargetReconstruction.Cone.Points
import TargetReconstruction.Cone.Algebra
import TargetReconstruction.Cone.Word
import TargetReconstruction.Cone.Thin
import TargetReconstruction.Cone.ClassCone
import TargetReconstruction.Cone.Analytic
import TargetReconstruction.Cone.Step
import TargetReconstruction.Cone.SmearCone

/-! # The Ward identity for all words, and the cone, by induction on the number of fields -/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {z y w : ℂ}

theorem word_small (h : RightAngles o G) (hd : Derives G d) {k : ℕ} {u : Fin k → V} {η g} (hu : OddLabels o u) (hp : Profiles η g) :
    Small (fun R t T => ((R:ℂ)^6)⁻¹ * gram o G (thinWord u η g R t) T) (-3) 0 := by
  refine timesNode _ _ _ (fun R t _ ht => ?_) ((word_of wordsNode powerNode) V o G d h hd (farNode V o G h) k u η g hu hp)
  have := (heatNode V o G h _ (thinWord u η g R t) t ht (thin_slim hp ht)).smul (c := ((R:ℝ)^6)⁻¹) (by positivity)
  simpa using this

theorem thin (h : RightAngles o G) (t : TargetLabels o o' j) (l : LabelLaws G j d δ δstar z y w) (f : FluxLaws o G j δ z y)
    (μ : Fin 4) (c : ℝ) (α : Fin 2) (v : PWord V) (hv : Apart v) (hc : ∀ e ∈ v, e.2 μ = c) : wardSum o G (δ α) v = 0 := by
  have hd : Derives G d := l.derivative
  refine turnNode V o o' j δ z y G h t f (fun α v hv hc => ?_) μ c α v hv hc
  have F := flows t l f.flux α
  exact (thin_of wordsNode) V o G d _ _ h hd (farNode V o G h) F (varNode V o G d _ _ h hd F).1 (fun η b φ hη hb hφ => current_small h hd F (f.vacuum α) hη hb hφ)
    (fun k u η g hu hp => word_small h hd hu hp) v hv hc

theorem thin_ward (h : RightAngles o G) (t : TargetLabels o o' j) (l : LabelLaws G j d δ δstar z y w) (f : FluxLaws o G j δ z y)
    (c : ℝ) (v : PWord V) (hv : Apart v) (hc : places v ∈ Flat 0 c) : Ward o G δ v := by
  have hd : Derives G d := l.derivative
  have hc : ∀ e ∈ v, e.2 0 = c := fun e he => hc _ (List.mem_map_of_mem he)
  rintro D ⟨α, rfl | rfl⟩
  · exact thin h t l f 0 c α v hv hc
  · refine starNode V o G d (δ α) h hd (varNode V o G d _ _ h hd (flows t l f.flux α)).1 v hv (thin h t l f 0 c α _ (apart_refl hv) fun e he => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    exact (flip_axis (by decide) _).trans (hc q hq)

theorem all (h : RightAngles o G) (t : TargetLabels o o' j) (l : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w) (f : FluxLaws o G j δ z y) :
    ConeOn o G Set.univ ∧ ∀ v, Apart v → Ward o G δ v := by
  have hd : Derives G d := l.derivative
  have M := (model_of_points pointsNode) V o G d h hd
  have L : ∀ D, IsVar o δ D → VarLaws o G d D := by
    rintro D ⟨α, rfl | rfl⟩
    · exact (varNode V o G d _ _ h hd (flows t l f.flux α)).1
    · exact (varNode V o G d _ _ h hd (flows t l f.flux α)).2
  have C := fun X (hX : Past X) => (classCone_of wordsNode) coneAlgebraNode V o j d δ z y w G h l L M X hX
  have F : ∀ c, AnalyticOn o G (Flat 0 c) := fun c => analyticNode V o G d h hd M _ (past_flat c) (C _ (past_flat c) fun a b ha hb => by
    refine thin_ward h t l f c _ (ready_append ha.1 hb.1) fun x hx => ?_
    rw [places, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
      exact (flip_axis (by decide) _).trans (ha.2 _ (List.mem_map_of_mem hq))
    · exact hb.2 _ hx)
  have W : ∀ m, AnalyticOn o G (Short m) → ∀ v : PWord V, v.length ≤ 2*m+2 → Apart v → Ward o G δ v := fun m hm v hv ha D hD =>
    orderNode V o G d D h (L D hD) v.length (fun v' h' ho => stepNode V o G d δ h hd L (thin_ward h t l f) F m hm v' (h' ▸ hv) ho D hD) v rfl ha
  have A : ∀ m, AnalyticOn o G (Short m) := by
    intro m
    refine analyticNode V o G d h hd M _ (past_short m) (C _ (past_short m) ?_)
    induction m with
    | zero =>
      intro a b ha hb D _
      obtain rfl : a = [] := by simpa [Short] using ha.2
      obtain rfl : b = [] := by simpa [Short] using hb.2
      simp [wardSum, refl]
    | succ m ih =>
      intro a b ha hb
      refine W m (analyticNode V o G d h hd M _ (past_short m) (C _ (past_short m) ih)) _ ?_ (ready_append ha.1 hb.1)
      have h1 : a.length ≤ m+1 := by simpa [Short] using ha.2
      have h2 : b.length ≤ m+1 := by simpa [Short] using hb.2
      simp only [refl, List.length_append, List.length_reverse, List.length_map]
      omega
  have K : ∀ v, Apart v → Ward o G δ v := fun v hv => W v.length (A _) v (by omega) hv
  exact ⟨C _ (fun _ _ _ _ => trivial) fun a b ha hb => K _ (ready_append ha.1 hb.1), K⟩

end
end TargetReconstruction.Cone
