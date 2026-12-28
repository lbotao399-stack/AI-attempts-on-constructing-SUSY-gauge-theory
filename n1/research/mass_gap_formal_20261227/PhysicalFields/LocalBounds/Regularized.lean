import LocalBounds.PostRead

/-!
# A common linear primitive from the actual regularized sites

The integrals need only converge on the directions which have motion
limits. Those directions form a subspace. Extend the forced values
linearly once, before selecting a probe. No Borel choice in a momentum
variable is used, and no continuity of the extension is needed.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O B : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : ℝ} {p q : E →L[ℂ] H} {v : ℂ}

def Compose.regularValue (f : ℕ → ℝ → Z →ₗ[ℂ] E) (b : ℝ) (z : Z) (y : E) : Prop :=
  (∀ᶠ j : ℕ in atTop, IntervalIntegrable (fun t => f j t z) volume 0 b) ∧
  Tendsto (fun j => ∫ t in (0:ℝ)..b, f j t z) atTop (𝓝 y)

variable {f : ℕ → ℝ → Z →ₗ[ℂ] E} {z z' : Z} {y y' : E}

theorem Compose.regular_add (h : regularValue f b z y) (k : regularValue f b z' y') :
    regularValue f b (z+z') (y+y') := by
  refine ⟨?_,(h.2.add k.2).congr' ?_⟩
  · filter_upwards [h.1,k.1] with j hj kj
    simp only [map_add]
    exact hj.add kj
  · filter_upwards [h.1,k.1] with j hj kj
    simp only [map_add,intervalIntegral.integral_add hj kj]

theorem Compose.regular_smul (h : regularValue f b z y) (c : ℂ) :
    regularValue f b (c • z) (c • y) := by
  refine ⟨?_,(h.2.const_smul c).congr' ?_⟩
  · filter_upwards [h.1] with j hj
    simp only [map_smul]
    exact hj.smul c
  · filter_upwards with j
    simp only [map_smul,intervalIntegral.integral_smul]

def Compose.regularSpace (f : ℕ → ℝ → Z →ₗ[ℂ] E) (b : ℝ) : Submodule ℂ Z where
  carrier := {z | ∃ y, regularValue f b z y}
  add_mem' := by
    rintro u w ⟨a,h⟩ ⟨d,k⟩
    exact ⟨_,regular_add h k⟩
  zero_mem' := by
    refine ⟨0,?_⟩
    simp [regularValue]
  smul_mem' := by
    rintro c u ⟨a,h⟩
    exact ⟨_,regular_smul h c⟩

theorem Compose.regular_exists (f : ℕ → ℝ → Z →ₗ[ℂ] E) (b : ℝ) :
    ∃ L : Z →ₗ[ℂ] E, ∀ z y, regularValue f b z y → L z = y := by
  let S := regularSpace f b
  have h (u : S) : ∃ y, regularValue f b u.val y := u.property
  choose a ha using h
  let A : S →ₗ[ℂ] E :=
    { toFun := a
      map_add' := fun u w => tendsto_nhds_unique (ha (u+w)).2 (regular_add (ha u) (ha w)).2
      map_smul' := fun c u => tendsto_nhds_unique (ha (c • u)).2 (regular_smul (ha u) c).2 }
  obtain ⟨L,hL⟩ := A.exists_extend
  refine ⟨L,fun z y hz => ?_⟩
  let u : S := ⟨z,y,hz⟩
  have ha' : L z = a u := DFunLike.congr_fun hL u
  exact ha'.trans (tendsto_nhds_unique (ha u).2 hz.2)

def Compose.regularMap (f : ℕ → ℝ → Z →ₗ[ℂ] E) (b : ℝ) : Z →ₗ[ℂ] E :=
  (regular_exists f b).choose

theorem Compose.regular_forced (h : regularValue f b z y) :
    regularMap f b z = y := (regular_exists f b).choose_spec z y h

theorem Compose.regular_motion (G : RayGradient O E Z) (D : MotionLimit O B v p q b)
    (hb : 0 ≤ b) (realizes : G.Realizes D z) :
    regularMap G.word b z = ∫ t in (0:ℝ)..b, D.N t := by
  have eq (j : ℕ) : (fun t => G.word j t z) = (D.A j).N := by
    funext t
    obtain ⟨hx,hy,he,hf,hr⟩ := realizes j t
    rw [G.word_apply,hx,hy,he,hf,hr]
    rfl
  apply regular_forced
  refine ⟨Eventually.of_forall fun j => ?_,(D.gradient.integral hb).congr' ?_⟩
  · rw [eq j]
    exact D.gradient.smear hb j
  · filter_upwards with j
    exact congrArg (fun h : ℝ → E => ∫ t in (0:ℝ)..b, h t) (eq j).symm

#print axioms XuGap.Compose.regular_add
#print axioms XuGap.Compose.regular_smul
#print axioms XuGap.Compose.regular_exists
#print axioms XuGap.Compose.regular_forced
#print axioms XuGap.Compose.regular_motion
end XuGap
