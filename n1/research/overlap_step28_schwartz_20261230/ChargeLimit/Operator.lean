import ChargeLimit.Vacuum
import ChargeLimit.Partial

/-!
Pass from matrix elements to an actual, uniquely determined, closable
linear operator. The construction descends through all linear relations
between vacuum words. No charge, Hilbert representative of a limiting
functional, or global action on null vectors is an assumption.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {Λ W : Type*}

/-- Every profile, the same vector, and exactly the specified test bras. -/
def Reads (J : Family Λ D) (u : D) (x : H) : Prop :=
  ∀ h : Λ, ∀ b : D, Tendsto (fun n => ⟪(b:H),(J h n u:H)⟫_ℂ) atTop (𝓝 ⟪(b:H),x⟫_ℂ)

/-- Matrix elements on the full fixed domain. -/
def Represents (J : Family Λ D) (Q : D →ₗ[ℂ] H) : Prop := ∀ u, Reads J u (Q u)

variable {J L : Family Λ D} {u v : D} {x y : H} {Q S : D →ₗ[ℂ] H}

theorem Reads.unique [Nonempty Λ] (hd : Dense (D : Set H)) (hx : Reads J u x)
    (hy : Reads J u y) : x = y := by
  obtain ⟨h⟩ := ‹Nonempty Λ›
  exact hd.eq_of_inner_right ℂ fun b hb =>
    tendsto_nhds_unique (hx h ⟨b,hb⟩) (hy h ⟨b,hb⟩)

theorem Reads.zero (J : Family Λ D) : Reads J 0 0 := by
  intro h b
  simp

theorem Reads.add (hx : Reads J u x) (hy : Reads J v y) : Reads J (u+v) (x+y) := by
  intro h b
  simpa only [map_add,Submodule.coe_add,inner_add_right] using (hx h b).add (hy h b)

theorem Reads.smul (hx : Reads J u x) (z : ℂ) : Reads J (z • u) (z • x) := by
  intro h b
  simpa only [map_smul,Submodule.coe_smul,inner_smul_right] using (hx h b).const_mul z

theorem Reads.of_words {w : W → D} (hw : ∀ b, b ∈ Submodule.span ℂ (Set.range w))
    (he : ∀ h i, Tendsto (fun n => ⟪(w i:H),(J h n u:H)⟫_ℂ) atTop (𝓝 ⟪(w i:H),x⟫_ℂ)) :
    Reads J u x := by
  intro h b
  induction hw b using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,rfl⟩ := hb
    exact he h i
  | zero => simp
  | add b c _ _ hb hc =>
    simpa only [Submodule.coe_add,inner_add_left] using hb.add hc
  | smul a b _ hb =>
    simpa only [Submodule.coe_smul,inner_smul_left] using hb.const_mul (starRingEnd ℂ a)

theorem Represents.unique [Nonempty Λ] (hd : Dense (D : Set H))
    (hQ : Represents J Q) (hS : Represents J S) : Q = S :=
  LinearMap.ext fun _ => Reads.unique hd (hQ _) (hS _)

/-- The algebraic span condition concerns the domain, not the completed
Hilbert space. The Hilbert density condition is used separately. -/
theorem build_operator [Nonempty Λ] (hd : Dense (D : Set H)) {w : W → D}
    (hw : ∀ b, b ∈ Submodule.span ℂ (Set.range w))
    (h : ∀ i, ∃ x, Reads J (w i) x) : ∃! Q : D →ₗ[ℂ] H, Represents J Q := by
  have hex (u : D) : ∃ x, Reads J u x := by
    induction hw u using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact h i
    | zero => exact ⟨0, Reads.zero J⟩
    | add u v _ _ hu hv =>
      obtain ⟨x,hx⟩ := hu
      obtain ⟨y,hy⟩ := hv
      exact ⟨_,hx.add hy⟩
    | smul a u _ hu =>
      obtain ⟨x,hx⟩ := hu
      exact ⟨_,hx.smul a⟩
  choose q hq using hex
  let M : D →ₗ[ℂ] H := {
    toFun := q
    map_add' := fun a b => Reads.unique hd (hq _) ((hq a).add (hq b))
    map_smul' := fun a b => Reads.unique hd (hq _) ((hq b).smul a) }
  exact ⟨M,hq,fun _ hm => Represents.unique hd hm (show Represents J M from hq)⟩

/-- The adjoint identity passes by taking *one* weak limit at a time.
In particular no product of two moving weak limits occurs here. -/
theorem Represents.adjoint [Nonempty Λ] (hQ : Represents J Q) (hS : Represents L S)
    (ha : ∀ h n (b u : D), ⟪(L h n b:H),(u:H)⟫_ℂ = ⟪(b:H),(J h n u:H)⟫_ℂ)
    (b u : D) : ⟪S b,(u:H)⟫_ℂ = ⟪(b:H),Q u⟫_ℂ := by
  obtain ⟨h⟩ := ‹Nonempty Λ›
  have hs : Tendsto (fun n => ⟪(L h n b:H),(u:H)⟫_ℂ) atTop (𝓝 ⟪S b,(u:H)⟫_ℂ) := by
    simpa only [Function.comp_def,Complex.star_def,inner_conj_symm] using
      (continuous_star.tendsto _).comp (hS b h u)
  exact tendsto_nhds_unique (hs.congr' (Eventually.of_forall fun n => ha h n b u)) (hQ u h b)

end ChargeLimit
