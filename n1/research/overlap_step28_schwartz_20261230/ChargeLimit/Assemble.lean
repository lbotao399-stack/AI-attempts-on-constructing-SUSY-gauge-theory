import ChargeLimit.Operator

/-! Assemble the two limits on the same physical vectors. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {Λ W : Type*}

/-- A presentation by words, possibly highly redundant. Only estimates
and adjoints for those words occur here, without a charge operator. -/
structure Words (D : Submodule ℂ H) (W : Type*) where
  Ω : D
  E : Scale D
  T : Shifts H
  A : W → Module.End ℂ D
  starA : W → Module.End ℂ D
  P : W → ℕ → Module.End ℂ D
  starP : W → ℕ → Module.End ℂ D
  sign : W → ℂ
  unit : ∃ i, A i = 1 ∧ sign i = 1
  dense : Dense (D : Set H)
  span : ∀ b, b ∈ Submodule.span ℂ (Set.range fun i => A i Ω)
  adjoint : ∀ i (u v : D), ⟪(starA i u:H),(v:H)⟫_ℂ = ⟪(u:H),(A i v:H)⟫_ℂ
  acts : ∀ i, E.Acts (fun _ => A i) (P i)
  actsStar : ∀ i, E.Acts (fun _ => starA i) (starP i)

/-- The vacuum hypotheses are quantitative and at finite radius. Locality
is used on the *single* word A†B and its adjoint. For an even word parity
kills the pairing with the odd current. -/
structure FiniteCurrent (w : Words D W) (J : Family Λ D) : Prop where
  acts : ∀ h, w.E.Acts (J h) (J h)
  actsNext : ∀ h, w.E.Acts (fun n => J h (n+1)) (fun n => J h (n+1))
  stable : ∀ i, Stable J (w.P i) (w.sign i)
  modulus : ∀ h, VacuumBound w.T fun n => (J h n w.Ω:H)
  localPair : ∀ h i j, ∃ d : ℝ, 0 ≤ d ∧ ∀ n,
    w.T.Separated (d * radius n) (w.starP i n (w.P j n w.Ω)) (w.starP j n (w.P i n w.Ω)) ∨
    ⟪(w.starP i n (w.P j n w.Ω):H),(J h n w.Ω:H)⟫_ℂ = 0

variable {w : Words D W} {J : Family Λ D}

theorem FiniteCurrent.vacuum_tail (a : FiniteCurrent w J) (i j : W) (h : Λ) :
    Tendsto (fun n => ⟪(w.starA i (w.A j w.Ω):H),(J h n w.Ω:H)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨d,hd,hl⟩ := a.localPair h i j
  have hΩ := w.E.const w.Ω
  have hg := (a.acts h _ _ hΩ (show w.E.Small (fun _ => w.Ω - w.Ω) by
    simpa using w.E.zero)).1
  exact (a.modulus h).schwartz hg
    (((w.actsStar i).mul (w.acts j)).on_const w.Ω)
    (((w.actsStar j).mul (w.acts i)).on_const w.Ω) hd hl

def OnWords (w : Words D W) (J : Family Λ D) (Q : D →ₗ[ℂ] H) : Prop :=
  ∀ (i : W) (h : Λ), Tendsto
    (fun n => (bracket (J h n) (w.A i) (w.sign i) w.Ω : H)) atTop (𝓝 (Q (w.A i w.Ω)))

variable [CompleteSpace H] [Nonempty Λ]

theorem FiniteCurrent.on_word (a : FiniteCurrent w J) (i : W) :
    ∃ x : H, Reads J (w.A i w.Ω) x ∧ ∀ h,
      Tendsto (fun n => (bracket (J h n) (w.A i) (w.sign i) w.Ω : H)) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := bracket_limit w.Ω (w.acts i) (a.stable i) a.acts a.actsNext
  refine ⟨x, Reads.of_words w.span ?_, hx⟩
  exact fun h j => weak_of_bracket (w.adjoint i) (hx h) (a.vacuum_tail i j h)

/-- Construct the operator from the currents. The weak charge limit,
strong commutator limit, independence of profiles, descent to the
Hilbert space, linearity and the vacuum conclusion are simultaneous. -/
theorem FiniteCurrent.construct (a : FiniteCurrent w J) :
    ∃! Q : D →ₗ[ℂ] H, Represents J Q ∧ OnWords w J Q ∧ Q w.Ω = 0 := by
  obtain ⟨Q,hQ,hunique⟩ := build_operator (J:=J) w.dense w.span (fun i => by
    obtain ⟨x,hx,_⟩ := a.on_word i
    exact ⟨x,hx⟩)
  have hon : OnWords w J Q := by
    intro i h
    obtain ⟨x,hx,hc⟩ := a.on_word i
    rw [Reads.unique w.dense (hQ _) hx]
    exact hc h
  refine ⟨Q,⟨hQ,hon,?_⟩,fun _ he => hunique _ he.1⟩
  obtain ⟨i,hi,hs⟩ := w.unit
  obtain ⟨h⟩ := ‹Nonempty Λ›
  have ht := hon i h
  simp only [hi,hs,bracket,Module.End.one_apply,one_smul,sub_self,Submodule.coe_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end ChargeLimit
