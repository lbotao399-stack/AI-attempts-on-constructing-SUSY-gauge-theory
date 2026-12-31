import TargetReconstruction.Bare.Nodes
import TargetReconstruction.Cutoff.Laws

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareReference

private lemma separate_map {V W : Type} (f : V → W) {d : ℝ} {w : Word V} :
    Separate d (w.map fun e => (f e.1, e.2)) ↔ Separate d w := by
  simp only [Separate, Apart, List.forall_mem_map, List.pairwise_map]

private lemma separate_turn {V : Type} {d : ℝ} {w w' : Word V} {A B : SL2}
    (ha : RightAngle A B) (hw : Separate d w)
    (ht : List.Forall₂ (fun e e' => ∀ x x' : Space,
      quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w') :
    Separate d w' := by
  let f : V → Paper.Field → ℂ := fun _ => 0
  apply (separate_map f).mp
  refine CutoffProof.sep_turn (o := targetOps) ha ((separate_map f).mpr hw) ?_
  rw [Turned, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact ht.imp fun _ _ h => ⟨(map_zero _).symm, h⟩

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
    {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}

private abbrev Labels := (Paper.Field → ℂ) × Bare

private lemma lift_words (t : BareTurnMap) (hb : IsBare X mix ι) (hr : Equivariant ref)
    {A B : SL2} (ha : RightAngle A B) {w w' : Word X.R}
    (hw : List.Forall₂ (fun e e' => e'.1 = X.turn (A,B) • e.1 ∧ ∀ x x' : Space,
      quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w') :
    ∃ u u' : Word Labels, w = u.map (fun e => (X.b e.1.1 + ι e.1.2, e.2)) ∧
      w' = u'.map (fun e => (X.b e.1.1 + ι e.1.2, e.2)) ∧
      List.Forall₂ (fun e e' => BareTurned A B (ref e.1.1 + e.1.2) (ref e'.1.1 + e'.1.2) ∧
        ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) u u' := by
  obtain ⟨R, hR, he⟩ := ha.2.2
  have hint (i j) : ∃ z : ℤ, (z : ℝ) = R i j := by
    rcases he i j with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨-1, by simp [e]⟩
  choose M hM using hint
  have hm : Turns A B ((Matrix.of M).map Int.cast) := by
    rwa [show (Matrix.of M).map Int.cast = R from Matrix.ext hM]
  obtain ⟨T, spec, _⟩ := t
  induction hw with
  | nil => exact ⟨[], [], rfl, rfl, .nil⟩
  | @cons a b _ _ h _ ih =>
    obtain ⟨u, u', rfl, rfl, hu⟩ := ih
    obtain ⟨x, y, e⟩ := hb.labels a.1
    have hy : BareTurned A B y (T A B y) := (spec _ _ ha _ _).mpr rfl
    refine ⟨((x,y),a.2) :: u, ((labelTurn A B (Matrix.of M) x,T A B y),b.2) :: u',
      congrArg (· :: _) (Prod.ext e rfl), congrArg (· :: _) (Prod.ext ?_ rfl),
      .cons ⟨(spec _ _ ha _ _).mpr ?_, h.2⟩ hu⟩
    · rw [h.1, e, smul_add, hb.turn_target _ _ _ ha hm, hb.turn _ _ ha _ _ hy]
    · rw [map_add, (spec _ _ ha _ _).mp (hr _ _ _ ha hm x)]

end BareReference

open BareReference in
theorem rotationFromReference_of (t : BareTurnMap) (h : BareTurns) : RotationFromReference := by
  rintro c p N β Z mix X ι hc hp hb ⟨N', β', mix', ref, hm, hr, lim⟩ φ S hφ hS m A B ha w w' hs hw
  obtain ⟨u, u', rfl, rfl, ht⟩ := lift_words t hb hr ha hw
  have hu : Separate (p m) u :=
    (separate_map (fun x : Labels => X.b x.1 + ι x.2)).mp hs
  have hu' := separate_turn ha hu (ht.imp fun _ _ he => he.2)
  refine tendsto_nhds_unique_of_eventuallyEq (lim φ S hφ hS m u' hu') (lim φ S hφ hS m u hu)
    (.of_forall fun n => h _ _ _ _ _ (hp m) hc (hm m (φ n)) _ _ ha _ _
      ((separate_map (fun x : Labels => ref x.1 + x.2)).mpr hu) ?_)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact ht

namespace BareReference

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
    {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}

private def obs (X : RawArray p N Z) (m n : ℕ) (e : X.R × Test) : Observables (N m n) :=
  ⟨fun U => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true e.2 (position (p m / N m n) x) • X.Φ m n e.1 x U +
     wrapped (p m) false e.2 (position (p m / N m n) x) • X.Φ m n (X.turn (-1,-1) • e.1) x U), by
    have h (z : ℂ) (v : X.R) (x : Lattice (N m n)) :
        Tame fun U => z • X.Φ m n v x U := Tame.map (X.tame m n v x) (z • LinearMap.id)
    exact Tame.sum _ fun x => Tame.map (Tame.add (h _ _ x) (h _ _ x))
      ((((p m / N m n : ℝ) : ℂ)^4) • LinearMap.id)⟩

private lemma obs_sub (m n : ℕ) (a b : X.R) (f : Test) :
    obs X m n (a - b, f) = obs X m n (a, f) - obs X m n (b, f) := by
  apply Subtype.ext
  funext U
  simp only [obs, Subalgebra.coe_sub, Pi.sub_apply, smul_sub, map_sub,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [sub_add_sub_comm, smul_sub]

private lemma value_sub (hc : IsCutoff c) (m n : ℕ) (u v : Word X.R) (a b : X.R) (f : Test) :
    X.value c β m n (u ++ (a - b, f) :: v) =
      X.value c β m n (u ++ (a, f) :: v) - X.value c β m n (u ++ (b, f) :: v) := by
  obtain ⟨E, he, _⟩ := linearExpectation (N m n) (β m n) c hc
  have eq (w : Word X.R) : X.value c β m n w = E (w.map (obs X m n)).prod := by
    rw [he, RawArray.value]
    congr 1
    funext U
    induction w with
    | nil => rfl
    | cons e w ih => simp only [List.map_cons, List.prod_cons, ih]; rfl
  simp only [eq, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    obs_sub, sub_mul, mul_sub, map_sub]

private lemma separate_slot {V : Type} {d : ℝ} {u v : Word V} {a : V} {f : Test}
    (h : Separate d (u ++ (a, f) :: v)) (b : V) : Separate d (u ++ (b, f) :: v) := by
  simpa only [Separate, Apart, List.forall_mem_append, List.forall_mem_cons,
    List.pairwise_append, List.pairwise_cons] using h

private lemma replace_slot (hc : IsCutoff c) (hs : X.CutoffLimit c β φ S) (m : ℕ)
    (u v : Word X.R) (a b : X.R) (f : Test) (h : Separate (p m) (u ++ (a, f) :: v))
    (hn : NullAt (p m) (S m) (a - b)) :
    S m (u ++ (a, f) :: v) = S m (u ++ (b, f) :: v) := by
  have lim := hs m _ (separate_slot h (a - b))
  rw [hn u v f (separate_slot h _)] at lim
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    ((hs m _ h).sub (hs m _ (separate_slot h b))) lim
    (.of_forall fun n => (value_sub hc m (φ n) u v a b f).symm))

private lemma replace_word {V : Type} (hc : IsCutoff c) (hs : X.CutoffLimit c β φ S) (m : ℕ)
    (a b : V → X.R) (hn : ∀ x, NullAt (p m) (S m) (a x - b x))
    (u : Word X.R) (w : Word V) (h : Separate (p m) (u ++ w.map fun e => (a e.1, e.2))) :
    S m (u ++ w.map fun e => (a e.1, e.2)) = S m (u ++ w.map fun e => (b e.1, e.2)) := by
  induction w generalizing u with
  | nil => rfl
  | cons e w ih =>
    rw [List.map_cons] at h
    rw [List.map_cons, List.map_cons, replace_slot hc hs m _ _ _ _ _ h (hn e.1)]
    have h' := separate_slot h (b e.1)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (u ++ [(b e.1, e.2)]) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h')

end BareReference

open BareReference in
theorem referenceFromNull : ReferenceFromNull := by
  intro c p N β Z mix X ι ref hc _ hb hm hr hn
  refine ⟨N, β, mix, ref, hm, hr, ?_⟩
  intro φ S hφ hs m w hw
  let a : Labels → X.R := fun x => X.b x.1 + ι x.2
  let b : Labels → X.R := fun x => ι (ref x.1 + x.2)
  have null (x : Labels) : NullAt (p m) (S m) (a x - b x) := by
    simp only [a, b, map_add, add_sub_add_right_eq_sub]
    exact hn φ S hφ hs m x.1
  have eq := replace_word hc hs m a b null [] w ((separate_map a).mpr hw)
  rw [List.nil_append, List.nil_append] at eq
  rw [eq]
  refine (hs m _ ((separate_map b).mpr hw)).congr' (.of_forall fun n => ?_)
  simp only [RawArray.value, bareValue, List.map_map, Function.comp_def, b, X.parity, hb.field]

end
end TargetReconstruction
