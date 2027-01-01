import TargetReconstruction.AverageInputs.Nodes
import TargetReconstruction.WickClause

namespace TargetReconstruction.Average.Sector
open Complex MeasureTheory Filter Paper Function
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V} {k : ℕ}

/-- Apply an indexed word to a vector. -/
def act (T : Theory V) (v : Fin k → V) (f : Fin k → Test) (ψ : T.domain) :=
  T.word (List.ofFn fun i => (v i, f i)) ψ

omit [AddCommGroup V] [Module ℂ V] in
/-- The first field acts on the word of the remaining fields. -/
theorem act_succ (v : Fin (k+1) → V) (f : Fin (k+1) → Test) (ψ : T.domain) :
    act T v f ψ = T.field (v 0) (f 0) (act T (Fin.tail v) (Fin.tail f) ψ) := by
  unfold act
  rw [List.ofFn_succ]
  rfl

/-- Each label occurs linearly in a word. -/
theorem act_linear (W : Wightman o T) (v : Fin k → V) (f : Fin k → Test) (ψ : T.domain)
    (i : Fin k) (c : ℂ) (x y : V) :
    act T (update v i (c • x + y)) f ψ =
      c • act T (update v i x) f ψ + act T (update v i y) f ψ := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp only [act_succ, update_self, Fin.tail_update_zero, W.linear_label]
    | succ i =>
      simp only [act_succ, update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ,
        ih (Fin.tail v) (Fin.tail f) i, map_add, map_smul]

/-- Boundary uniqueness extends linearity in a label to the tube. -/
theorem continued_linear (W : Wightman o T) (v : Fin k → V) (i : Fin k) (c : ℂ) (x y : V)
    {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) :
    T.continued (update v i (c • x + y)) z =
      c * T.continued (update v i x) z + T.continued (update v i y) z := by
  let a := update v i (c • x + y)
  let b := update v i x
  let d := update v i y
  refine sub_eq_zero.mp (Wick.tube_zero ((W.analytic a).sub
    (((differentiableOn_const c).mul (W.analytic b)).add (W.analytic d))) (fun f _ => ?_) z hz)
  let Ω : T.domain := ⟨T.vacuum, W.vacuum_mem⟩
  have e : ⟪T.vacuum, (act T a f Ω : T.H)⟫_ℂ =
      c * ⟪T.vacuum, (act T b f Ω : T.H)⟫_ℂ + ⟪T.vacuum, (act T d f Ω : T.H)⟫_ℂ := by
    rw [show act T a f Ω = c • act T b f Ω + act T d f Ω from act_linear W v f Ω i c x y,
      Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right]
  obtain ⟨ia, la⟩ := W.boundary a f
  obtain ⟨ib, lb⟩ := W.boundary b f
  obtain ⟨id', ld⟩ := W.boundary d f
  have lim := la.sub ((lb.const_mul c).add ld)
  unfold act at e
  rw [e, sub_self] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  rw [← integral_const_mul, ← integral_add ((ib ε hε).const_mul c) (id' ε hε)]
  refine (integral_sub (ia ε hε) (((ib ε hε).const_mul c).add (id' ε hε))).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  ring

/-- The Euclidean integral with indexed tests and labels. -/
def smear (T : Theory V) (f : Fin k → Test) (v : Fin k → V) : ℂ :=
  ∫ y : Fin k → Space, (∏ j, f j (y j)) * T.continued v (euclidean y)

omit [AddCommGroup V] [Module ℂ V] in
/-- The list and indexed descriptions of a smeared word agree. -/
theorem seen_ofFn (T : Theory V) (f : Fin k → Test) (v : Fin k → V) :
    seenValue T (List.ofFn fun i => (v i, f i)) = smear T f v := by
  let w := List.ofFn fun i => (v i, f i)
  have aux (n : ℕ) (e : w.length = n) :
      seenValue T w = smear T (fun i => (w.get (Fin.cast e.symm i)).2)
        (fun i => (w.get (Fin.cast e.symm i)).1) := by subst n; rfl
  simpa [w, List.get_eq_getElem] using aux k List.length_ofFn

variable {f : Fin k → Test}

/-- Smearing preserves linearity because the support lies in the tube. -/
theorem smear_linear (W : Wightman o T) (hk : 2 ≤ k)
    (h : ∀ i j, i < j → Separated (f i) (f j))
    (v : Fin k → V) (i : Fin k) (c : ℂ) (x y : V) :
    smear T f (update v i (c • x + y)) =
      c * smear T f (update v i x) + smear T f (update v i y) := by
  have hc (j : Fin k) : HasCompactSupport (f j) := by
    by_cases hj : j.val = 0
    · exact (h j ⟨1, by omega⟩ (by change j.val < 1; omega)).1
    · exact (h ⟨0, by omega⟩ j (by change 0 < j.val; omega)).2.1
  have hi (u : Fin k → V) : Integrable fun p : Fin k → Space =>
      (∏ j, f j (p j)) * T.continued u (euclidean p) := by
    simpa only [mul_one] using Wick.euclid_integrable (W.analytic u).continuousOn hc
      (fun a b ab => (h a b ab).2.2) 1
  unfold smear
  rw [← integral_const_mul, ← integral_add ((hi _).const_mul c) (hi _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ Set.pi Set.univ fun j => tsupport (f j)
  · have hz := Wick.euclidean_mem (y := p) fun a b ab =>
      (h a b ab).2.2 _ (hp a (Set.mem_univ a)) _ (hp b (Set.mem_univ b))
    simp only [continued_linear W v i c x y hz]
    ring
  · simp only [Wick.prod_eq_zero f hp, zero_mul, mul_zero, add_zero]

/-- An ordered family of tests gives a multilinear form on labels. -/
def formOf (W : Wightman o T) (hk : 2 ≤ k) (h : ∀ i j, i < j → Separated (f i) (f j)) :
    MultilinearMap ℂ (fun _ : Fin k => V) ℂ :=
  MultilinearMap.mk' (smear T f)
    (fun v i x y => by simpa using smear_linear W hk h v i 1 x y)
    (fun v i c x => by
      have e : smear T f (update v i 0) = 0 := by
        simpa using smear_linear W hk h v i 1 0 0
      simpa [e] using smear_linear W hk h v i c x 0)


omit [AddCommGroup V] [Module ℂ V] in
/-- The list of two fields gives the indexed two-point integral. -/
theorem seen_two (T : Theory V) (x y : V) (f g : Test) :
    seenValue T [(x,f),(y,g)] = smear T ![f,g] ![x,y] := by
  simpa [List.ofFn_succ] using seen_ofFn T ![f,g] ![x,y]

/-- The Schwinger integral adds a time factor for every field. -/
theorem schwinger (T : Theory V) (j : (Field → ℂ) →ₗ[ℂ] V) (l : Fin k → Field) (f : Fin k → Test) :
    (T.seen j).schwinger l (fun y => ∏ i, f i (y i)) =
      (∏ i, timeFactor (l i)) * smear T f (fun i => j (unit (l i))) := by
  unfold QuantumTheory.schwinger smear
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Theory.seen]
  ring

end
end TargetReconstruction.Average.Sector
