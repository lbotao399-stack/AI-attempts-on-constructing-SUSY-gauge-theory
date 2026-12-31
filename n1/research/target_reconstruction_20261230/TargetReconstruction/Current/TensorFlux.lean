import TargetReconstruction.Current.TensorFrame

/-!
# The flux of the supercurrent after a right angle
-/

namespace TargetReconstruction.Current.Tensor
open Matrix Complex Paper Cone Cone.Turn Rotation.Split
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

open MeasureTheory Filter Cone.Turn.Frame
variable (F : Basis)

-- The face change of variables from Cone.Turn uses only the signed permutation.
/-- Deleting the normal coordinate gives a permutation of the three face coordinates. -/
theorem facePerm (i : Fin 4) : ∃ q : Equiv.Perm (Fin 3),
    ∀ a, (F.π i).succAbove (q a) = F.π (i.succAbove a) := by
  have e (a : Fin 3) := Fin.exists_succAbove_eq
    (F.π.injective.ne (i.succAbove_ne a))
  choose q hq using e
  have inj : Function.Injective q := by
    intro a b hab
    exact Fin.succAbove_right_injective (F.π.injective (by rw [← hq, ← hq, hab]))
  exact ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj), hq⟩

/-- A signed permutation preserves Lebesgue measure on the face and its cube. -/
theorem faceMap (i : Fin 4) (r : ℝ) : ∃ T : Face → Face,
    (∀ g : Face → ℂ, (∫ u in cube r, g (T u)) = ∫ u in cube r, g u) ∧
    ∀ (x : Space) (t : ℝ) (u : Face),
      F.f (x + face (F.π i) t u) = F.f x + face i (F.s i * t) (T u) := by
  obtain ⟨q, hq⟩ := facePerm F i
  let T := fun (u : Face) a => F.s (i.succAbove a) * u (q a)
  have hm : MeasurePreserving T := by
    have hp : MeasurePreserving (fun (u : Face) a => u (q a)) :=
      volume_preserving_arrowCongr' q.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
    have hs (a : Fin 3) : MeasurePreserving (fun t : ℝ => F.s (i.succAbove a) * t) := by
      rcases F.signs (i.succAbove a) with e | e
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
    rcases F.signs (i.succAbove b) with hs | hs <;> simpa [T, hs] using e
  have eq : T ⁻¹' cube r = cube r := by
    have mem (u : Face) : u ∈ cube r ↔ ∀ a, |u a| ≤ r := by
      simp [cube, Pi.le_def, abs_le, forall_and]
    ext u
    rw [Set.mem_preimage, mem, mem]
    have absT (a : Fin 3) : |T u a| = |u (q a)| := by
      rcases F.signs (i.succAbove a) with hs | hs <;> simp [T, hs]
    simp only [absT]
    exact (q.surjective.forall (p := fun a => |u a| ≤ r)).symm
  refine ⟨T, fun g => ?_, fun x t u => ?_⟩
  · have h := hm.restrict_preimage (s := cube r) measurableSet_Icc
    rw [eq] at h
    exact h.integral_comp (hm.measurable.measurableEmbedding hinj) g
  · ext j
    refine Fin.succAboveCases i ?_ (fun a => ?_) j
    · simp [Rotation.Split.Frame.f, face, mul_add]
    · simp [Rotation.Split.Frame.f, face, mul_add, T, ← hq]


variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
    {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y : ℂ}

variable {k : ℕ} {x : Fin k → Space}

def mixed (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (α : Fin 2) (i : Fin 4) :=
  ∑ β, (F.g.1⁻¹).val α β • J j z y β i

/-- Rotating an insertion on a face gives the mixed current on the image face. -/
theorem rotateInsert (E : RightAngles o G) (h : TargetLabels o o' j)
    (hx : Function.Injective x) (u : Fin k → V) (z y : ℂ) (α : Fin 2) (i : Fin 4)
    {p : Space} (hp : p ∉ Set.range x) :
    wt i * atPoint G (F.f ∘ x) (o.rot F.g ∘ u) (F.f p) (mixed F j z y α i) =
      ((F.s i : ℂ) * wt (F.π i)) * atPoint G x u p (J j z y α (F.π i)) := by
  unfold mixed
  rw [← smul_eq_mul, ← map_smul, normal F h, map_smul, smul_eq_mul]
  congr 1
  rw [atPoint_eq, atPoint_eq]
  have rot := E.rotation _ _ _ F.right (Fin.cons p x) (F.f ∘ Fin.cons p x)
    (Fin.cons_injective_of_injective hp hx) (fun n => F.act.2.2 _) (Fin.cons (J j z y α (F.π i)) u)
  rw [← rot]
  congr 1
  · congr 1
    funext n
    cases n using Fin.cases <;> simp
  · funext n
    cases n using Fin.cases <;> simp

/-- The sign of the normal cancels the exchange of the two opposite faces. -/
theorem transport (E : RightAngles o G) (h : TargetLabels o o' j)
    (hx : Function.Injective x) (u : Fin k → V) (z y : ℂ) (α : Fin 2) (c : Space) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      boxFlux G (mixed F j z y α) (F.f c) r (F.f ∘ x) (o.rot F.g ∘ u) =
      boxFlux G (J j z y α) c r x u := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  rw [box, box]
  conv_rhs => rw [← Equiv.sum_comp F.π]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨T, hT, ha⟩ := faceMap F i r
  rw [← hT]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  let U := side G (mixed F j z y α) (F.f ∘ x) (o.rot F.g ∘ u) (F.f c) i
  let W := side G (J j z y α) x u c (F.π i)
  have e (t : ℝ) (ht : |t| = r) : U (F.s i * t) (T p) = (F.s i : ℂ) * W t p := by
    have eq : F.f c + face i (F.s i * t) (T p) = F.f (c + face (F.π i) t p) := by
      exact (ha c t p).symm
    unfold U W side
    rw [eq, rotateInsert F E h hx u z y α i (hr _ t ht p), mul_assoc]
  have ep := e r (abs_of_pos hr')
  have em := e (-r) (by rw [abs_neg, abs_of_pos hr'])
  change U r (T p) - U (-r) (T p) = W r p - W (-r) p
  rcases F.signs i with hs | hs
  · simp only [hs, one_mul, ofReal_one] at ep em
    rw [ep, em]
  · simp only [hs, neg_one_mul, neg_neg, ofReal_neg, ofReal_one] at ep em
    rw [em, ep]
    ring


/-- Away from collisions each face integral is linear in the inserted labels. -/
lemma linearBox (E : RightAngles o G) (hx : Function.Injective x) (u : Fin k → V)
    (c : Space) (K : Fin 2 → Fin 4 → V) (a : Fin 2 → ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      boxFlux G (fun i => ∑ b, a b • K b i) c r x u =
      ∑ b, a b * boxFlux G (K b) c r x u := by
  filter_upwards [avoid x c, self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  simp only [box,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (b : Fin 2) (t : ℝ) (ht : |t| = r) :
      IntegrableOn (side G (K b) x u c i t) (cube r) := by
    have hz : Continuous (fun z : Face => (i.insertNth t z : Fin 4 → ℝ)) :=
      Continuous.finInsertNth i continuous_const continuous_id
    have hc : Continuous (fun p => c + face i t p) :=
      continuous_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hz)
    have hcont : Continuous (side G (K b) x u c i t) := by
      unfold side
      simp only [atPoint_eq]
      apply continuous_const.mul
      apply continuous_iff_continuousAt.mpr
      intro p
      exact (Variation.smoothInsert (J := K b) (u := u) E hx (hr i t ht p) i).continuousAt.comp
        (f := fun p => c + face i t p) (x := p) hc.continuousAt
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [← integral_const_mul]
  have hint (b : Fin 2) : IntegrableOn (fun p => a b *
      (side G (K b) x u c i r p - side G (K b) x u c i (-r) p)) (cube r) :=
    ((hi b r (abs_of_pos hr')).sub (hi b (-r) (by rw [abs_neg,abs_of_pos hr']))).const_mul (a b)
  rw [← integral_finsetSum _ (fun b _ => hint b)]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  simp only [side,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_sub,
    Finset.sum_sub_distrib,mul_left_comm]

end
end TargetReconstruction.Current.Tensor

