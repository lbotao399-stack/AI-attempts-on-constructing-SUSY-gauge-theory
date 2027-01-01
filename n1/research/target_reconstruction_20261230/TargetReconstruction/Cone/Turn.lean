import TargetReconstruction.Cone.TurnCurrent
import TargetReconstruction.Cone.Steps

namespace TargetReconstruction.Cone
open Matrix Complex Paper Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000

namespace Turn

namespace Frame
variable (F : Frame)

theorem injective : Function.Injective F.act := by
  intro x y h
  ext i
  obtain ⟨j, rfl⟩ := F.p.surjective i
  have e : F.s j * x (F.p j) = F.s j * y (F.p j) := congrArg (fun z : Space => z j) h
  rcases F.sign j with a | a <;> simpa [a] using e

theorem right : RightAngle 1 F.B := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := fun i j => if F.p i = j then F.s i else 0
  refine ⟨by simp, F.unitary, R, fun x => ?_, fun i j => ?_⟩
  · have e : WithLp.toLp 2 (R *ᵥ x.ofLp) = F.act x := by
      ext i
      simp [act, mulVec, dotProduct, R, ite_mul]
    rw [e, show (1 : SL2).val = 1 from rfl, Matrix.one_mul]
    exact F.quat x
  · unfold R
    split
    · exact Or.inr (F.sign i)
    · exact Or.inl rfl

end Frame

private def perm (f : Fin 4 → Fin 4) (h : Function.Involutive f) : Equiv.Perm (Fin 4) :=
  ⟨f, f, h, h⟩

/-- The four right factors are the three imaginary quaternion units and the identity. -/
theorem exists_frame (μ : Fin 4) : ∃ F : Frame, F.p 3 = μ := by
  fin_cases μ
  · refine ⟨⟨perm ![3,2,1,0] (by intro i; fin_cases i <;> rfl), ![1,1,-1,-1],
      by intro i; fin_cases i <;> simp,
      ⟨!![0,-I; -I,0], by simp [det_fin_two]⟩, ?_, ?_⟩, rfl⟩
    · rw [mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro x
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternion, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, perm] <;> ring_nf <;> simp; ring
  · refine ⟨⟨perm ![2,3,0,1] (by intro i; fin_cases i <;> rfl), ![-1,1,1,-1],
      by intro i; fin_cases i <;> simp,
      ⟨!![0,1; -1,0], by simp [det_fin_two]⟩, ?_, ?_⟩, rfl⟩
    · rw [mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro x
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternion, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, perm] <;> ring_nf <;> simp; ring
  · refine ⟨⟨perm ![1,0,3,2] (by intro i; fin_cases i <;> rfl), ![1,-1,1,-1],
      by intro i; fin_cases i <;> simp,
      ⟨!![-I,0; 0,I], by simp [det_fin_two]⟩, ?_, ?_⟩, rfl⟩
    · rw [mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro x
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternion, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, perm] <;> ring_nf <;> simp <;> ring
  · refine ⟨⟨Equiv.refl _, fun _ => 1, fun _ => .inl rfl, 1, by simp, ?_⟩, rfl⟩
    intro x
    simp


abbrev Face := Fin 3 → ℝ

def cube (r : ℝ) : Set Face := Set.Icc (fun _ => -r) (fun _ => r)

def face (i : Fin 4) (r : ℝ) (u : Face) : Space :=
  WithLp.toLp 2 (i.insertNth r u : Fin 4 → ℝ)

namespace Frame
variable (F : Frame)

/-- Deleting the normal coordinate gives a permutation of the three face coordinates. -/
theorem perm_face (i : Fin 4) : ∃ q : Equiv.Perm (Fin 3),
    ∀ a, (F.p i).succAbove (q a) = F.p (i.succAbove a) := by
  have e (a : Fin 3) := Fin.exists_succAbove_eq
    (F.p.injective.ne (i.succAbove_ne a))
  choose q hq using e
  have inj : Function.Injective q := by
    intro a b hab
    exact Fin.succAbove_right_injective (F.p.injective (by rw [← hq, ← hq, hab]))
  exact ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj), hq⟩

/-- A signed permutation preserves Lebesgue measure on the face and its cube. -/
theorem face_map (i : Fin 4) (r : ℝ) : ∃ T : Face → Face,
    (∀ g : Face → ℂ, (∫ u in cube r, g (T u)) = ∫ u in cube r, g u) ∧
    ∀ (x : Space) (t : ℝ) (u : Face),
      F.act (x + face (F.p i) t u) = F.act x + face i (F.s i * t) (T u) := by
  obtain ⟨q, hq⟩ := F.perm_face i
  let T := fun (u : Face) a => F.s (i.succAbove a) * u (q a)
  have hm : MeasurePreserving T := by
    have hp : MeasurePreserving (fun (u : Face) a => u (q a)) :=
      volume_preserving_arrowCongr' q.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
    have hs (a : Fin 3) : MeasurePreserving (fun t : ℝ => F.s (i.succAbove a) * t) := by
      rcases F.sign (i.succAbove a) with e | e
      · simp only [e, one_mul]
        exact MeasurePreserving.id _
      · simp only [e, neg_one_mul]
        exact Measure.measurePreserving_neg _
    exact (volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ) hs).comp hp
  have hinj : Function.Injective T := by
    intro u v h
    funext a
    obtain ⟨b, rfl⟩ := q.surjective a
    have e := congrFun h b
    rcases F.sign (i.succAbove b) with hs | hs <;> simpa [T, hs] using e
  have eq : T ⁻¹' cube r = cube r := by
    have mem (u : Face) : u ∈ cube r ↔ ∀ a, |u a| ≤ r := by
      simp [cube, Pi.le_def, abs_le, forall_and]
    ext u
    rw [Set.mem_preimage, mem, mem]
    have absT (a : Fin 3) : |T u a| = |u (q a)| := by
      rcases F.sign (i.succAbove a) with hs | hs <;> simp [T, hs]
    simp only [absT]
    exact (q.surjective.forall (p := fun a => |u a| ≤ r)).symm
  refine ⟨T, fun g => ?_, fun x t u => ?_⟩
  · have h := hm.restrict_preimage (s := cube r) measurableSet_Icc
    rw [eq] at h
    exact h.integral_comp (hm.measurable.measurableEmbedding hinj) g
  · ext j
    refine Fin.succAboveCases i ?_ (fun a => ?_) j
    · simp [act, face, mul_add]
    · simp [act, face, mul_add, T, ← hq]

end Frame

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {k : ℕ} {x : Fin k → Space}

namespace Frame
variable (F : Frame)

def move (a : Space) (p : Space) := F.act p + a

theorem move_inj (a : Space) : Function.Injective (F.move a) :=
  fun _ _ h => F.injective (add_right_cancel h)

def atPoint (G : Points V) (x : Fin k → Space) (u : Fin k → V) (p : Space) : V →ₗ[ℂ] ℂ :=
  (G (k+1) (Fin.cons p x)).toLinearMap (Fin.cons 0 u) 0

theorem atPoint_eq (G : Points V) (x : Fin k → Space) (u : Fin k → V) (p : Space) (v : V) :
    atPoint G x u p v = G (k+1) (Fin.cons p x) (Fin.cons v u) := by
  unfold atPoint
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext n
  cases n using Fin.cases <;> simp

/-- Transport one current insertion, including the normal orientation and Wick weight. -/
theorem insert (E : RightAngles o G) (h : TargetLabels o o' j) (a : Space)
    (hx : Function.Injective x) (u : Fin k → V) (z y : ℂ) (α : Fin 2) (i : Fin 4)
    {p : Space} (hp : p ∉ Set.range x) :
    wt i * atPoint G (F.move a ∘ x) (o.rot (1,F.B) ∘ u) (F.move a p) (J j z y α i) =
      ((F.s i : ℂ) * wt (F.p i)) * atPoint G x u p (J j z y α (F.p i)) := by
  rw [← smul_eq_mul, ← map_smul, F.normal h, map_smul, smul_eq_mul]
  congr 1
  rw [atPoint_eq, atPoint_eq]
  have ty := F.injective.comp (Fin.cons_injective_of_injective hp hx)
  have rot := E.rotation _ _ _ F.right (Fin.cons p x) (F.act ∘ Fin.cons p x)
    (Fin.cons_injective_of_injective hp hx) (fun n => F.acts _) (Fin.cons (J j z y α (F.p i)) u)
  rw [← rot, ← E.translation _ a _ _ ty]
  congr 1
  · congr 1
    funext n
    cases n using Fin.cases <;> simp [move]
  · funext n
    cases n using Fin.cases <;> simp

/-- For small radii no face can contain another insertion. -/
theorem avoid (x : Fin k → Space) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 4, ∀ t : ℝ, |t| = r → ∀ u : Face,
      c + face i t u ∉ Set.range x := by
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin 4, ∀ l, |x l i - c i| ≠ r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    rcases (abs_nonneg (x l i - c i)).eq_or_lt with e | e
    · rw [← e]
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using hr.ne
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e)] with r hr using ne_of_gt hr
  filter_upwards [ev] with r hr
  rintro i t ht u ⟨l, hl⟩
  apply hr i l
  rw [hl]
  simpa [face] using ht

def side (G : Points V) (K : Fin 4 → V) (x : Fin k → Space) (u : Fin k → V)
    (c : Space) (i : Fin 4) (t : ℝ) (p : Face) : ℂ :=
  wt i * atPoint G x u (c + face i t p) (K i)

theorem box (G : Points V) (K : Fin 4 → V) (x : Fin k → Space) (u : Fin k → V)
    (c : Space) (r : ℝ) :
    boxFlux G K c r x u =
    ∑ i, ∫ p in cube r, (side G K x u c i r p - side G K x u c i (-r) p) := by
  simp only [side, atPoint_eq, ← mul_sub, integral_const_mul]
  rfl

/-- The sign of the normal cancels the exchange of the two opposite faces. -/
theorem flux (E : RightAngles o G) (h : TargetLabels o o' j) (a : Space)
    (hx : Function.Injective x) (u : Fin k → V) (z y : ℂ) (α : Fin 2) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      boxFlux G (J j z y α) (F.move a c) r (F.move a ∘ x) (o.rot (1,F.B) ∘ u) =
      boxFlux G (J j z y α) c r x u := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  rw [box, box]
  conv_rhs => rw [← Equiv.sum_comp F.p]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨T, hT, ha⟩ := F.face_map i r
  rw [← hT]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  let U := side G (J j z y α) (F.move a ∘ x) (o.rot (1,F.B) ∘ u) (F.move a c) i
  let W := side G (J j z y α) x u c (F.p i)
  have e (t : ℝ) (ht : |t| = r) : U (F.s i * t) (T p) = (F.s i : ℂ) * W t p := by
    have eq : F.move a c + face i (F.s i * t) (T p) = F.move a (c + face (F.p i) t p) := by
      unfold move
      rw [ha, add_right_comm]
    unfold U W side
    rw [eq, F.insert E h a hx u z y α i (hr _ t ht p), mul_assoc]
  have ep := e r (abs_of_pos hr')
  have em := e (-r) (by rw [abs_neg, abs_of_pos hr'])
  change U r (T p) - U (-r) (T p) = W r p - W (-r) p
  rcases F.sign i with hs | hs
  · simp only [hs, one_mul, ofReal_one] at ep em
    rw [ep, em]
  · simp only [hs, neg_one_mul, neg_neg, ofReal_neg, ofReal_one] at ep em
    rw [em, ep]
    ring

end Frame

variable {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ}

/-- The small-box limit gives equality of the varied correlations at each insertion. -/
theorem transfer (E : RightAngles o G) (t : TargetLabels o o' j) (f : FluxLaws o G j δ z y)
    (F : Frame) (a : Space) (hx : Function.Injective x) (u : Fin k → V) (α : Fin 2) :
    (∑ i, G k x fun n => if n < i then o.par (u n) else if n = i then δ α (u n) else u n) =
    wardSum o G (δ α) (List.ofFn fun n => (o.rot (1,F.B) (u n), F.move a (x n))) := by
  rw [wardSum_ofFn (fun n => o.rot (1,F.B) (u n)) (fun n => F.move a (x n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy := (F.move_inj a).comp hx
  have orig := f.flux α k u x hx i
  have turned := f.flux α k (o.rot (1,F.B) ∘ u) (F.move a ∘ x) hy i
  exact tendsto_nhds_unique orig (turned.congr' (F.flux E t a hx u z y α (x i)))

end Turn
open Turn

/-- Turn the chosen axis into time and translate the hyperplane to time zero. -/
theorem turnNode : TurnNode := by
  intro V _ _ o o' j δ z y G E t f base μ c α w hw hc
  obtain ⟨F, hF⟩ := exists_frame μ
  let x := fun n : Fin w.length => (w.get n).2
  let u := fun n : Fin w.length => (w.get n).1
  let a := (-(F.s 3 * c)) • axis 3
  have hx : Function.Injective x := by
    have e : places w = List.ofFn x := by
      unfold places
      conv_lhs => rw [← List.ofFn_get w, List.map_ofFn]
      rfl
    exact List.nodup_ofFn.mp (e ▸ (show (places w).Nodup from hw))
  refine (transfer E t f F a hx u α).trans (base α _ ?_ ?_)
  · simpa [Apart, places, List.map_ofFn, Function.comp_def, List.nodup_ofFn] using
      (F.move_inj a).comp hx
  · intro e he
    obtain ⟨n, rfl⟩ := (List.mem_ofFn' _ _).mp he
    have eq : x n μ = c := hc _ (List.get_mem w n)
    change F.move a (x n) 3 = 0
    simp [Frame.move, Frame.act, a, axis, hF, eq]

end
end TargetReconstruction.Cone
