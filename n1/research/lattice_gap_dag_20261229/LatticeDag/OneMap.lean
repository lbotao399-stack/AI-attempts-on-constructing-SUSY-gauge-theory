import LatticeDag.Symmetry

/-!
# One renormalization for all dimensions

The older notes give one map from labels to lattice fields for each highest dimension `n / 2`. Here these maps are glued to one `R` that commutes exactly
with the lattice reflections and with fermion parity. The means: a mean over the finite group of the reflections. A reflection has no shift,
because a lattice polynomial is symmetric about its site.
-/

noncomputable section

open scoped BigOperators Topology
open Filter LatticeGap LatticeDag.Symmetry

namespace LatticeDag.OneMap

variable {tr : Trajectory}

/-! ## Lattice fields -/

/-- The coefficients of one lattice field on all lattices `(i, N)`: a polynomial for each derivative `γ` of the test function. -/
abbrev Fam := ℕ → ℕ → List (Fin 4) →₀ Raw

/-- The renormalized fields. -/
def fam (R : Renormalization tr) : Label →ₗ[ℂ] Fam where
  toFun V i N := R.ren i N V
  map_add' V W := by funext i N; simp
  map_smul' c V := by funext i N; simp

/-- The reflection of a lattice field. A test function with derivatives `γ` gets the sign of `γ`. -/
def frefl (μ : Fin 4) : Fam →ₛₗ[starRingEnd ℂ] Fam where
  toFun F i N := Finsupp.onFinset (F i N).support (fun γ => sign μ γ • refl μ (F i N γ)) fun γ h => by
    rw [Finsupp.mem_support_iff]; intro h0; exact h (by simp [h0])
  map_add' F G := by funext i N; ext γ; simp
  map_smul' c F := by funext i N; ext γ; simp [smul_comm (sign μ γ)]

/-- Fermion parity of a lattice field. -/
def fpar : Fam →ₗ[ℂ] Fam where
  toFun F i N := (F i N).mapRange par (map_zero par)
  map_add' F G := by funext i N; ext γ; simp
  map_smul' c F := by funext i N; ext γ; simp

/-- The renormalization commutes with the reflections and with fermion parity, on every lattice. -/
structure Covariant (R : Renormalization tr) : Prop where
  refl : ∀ μ V, fam R (lrefl μ V) = frefl μ (fam R V)
  par : ∀ V, fam R (lpar V) = fpar (fam R V)

/-! ## Mean over the reflections -/

/-- `s M t` for an operator `t` on the source and an operator `s` on the target. It is linear also when both are antilinear. -/
def conj {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    (t : A →ₛₗ[σ] A) (s : B →ₛₗ[σ] B) (M : A →ₗ[ℂ] B) : A →ₗ[ℂ] B where
  toFun V := s (M (t V))
  map_add' V W := by simp
  map_smul' c V := by simp [LinearMap.map_smulₛₗ]

/-- The mean of `M` over one involution. -/
def mean {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    (t : A →ₛₗ[σ] A) (s : B →ₛₗ[σ] B) (M : A →ₗ[ℂ] B) : A →ₗ[ℂ] B := (1 / 2 : ℂ) • (M + conj t s M)

theorem mean_apply {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    (t : A →ₛₗ[σ] A) (s : B →ₛₗ[σ] B) (M : A →ₗ[ℂ] B) (V : A) : mean t s M V = (1 / 2 : ℂ) • (M V + s (M (t V))) := rfl

/-- The reflections and parity on a space: involutions that commute, two reflections up to parity. -/
structure Ops (A : Type*) [AddCommGroup A] [Module ℂ A] where
  r : Fin 4 → A →ₛₗ[starRingEnd ℂ] A
  p : A →ₗ[ℂ] A
  rr : ∀ μ V, r μ (r μ V) = V
  pp : ∀ V, p (p V) = V
  rp : ∀ μ V, r μ (p V) = p (r μ V)
  comm : ∀ μ ν, μ ≠ ν → ∀ V, r μ (r ν V) = p (r ν (r μ V))

/-- The mean over parity and the four reflections, one after the other. A property `Q` that each single mean keeps holds for the result. -/
theorem exists_mean {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (a : Ops A) (b : Ops B)
    (Q : (A →ₗ[ℂ] B) → Prop) (hp : ∀ M, Q M → Q (mean a.p b.p M)) (hr : ∀ μ M, Q M → Q (mean (a.r μ) (b.r μ) M))
    (M : A →ₗ[ℂ] B) (hM : Q M) : ∃ M', Q M' ∧ (∀ μ V, M' (a.r μ V) = b.r μ (M' V)) ∧ ∀ V, M' (a.p V) = b.p (M' V) := by
  have key : ∀ s : Finset (Fin 4), ∃ M', Q M' ∧ (∀ μ ∈ s, ∀ V, M' (a.r μ V) = b.r μ (M' V)) ∧ ∀ V, M' (a.p V) = b.p (M' V) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_, hp M hM, by simp, fun V => ?_⟩
      rw [mean_apply, mean_apply, a.pp, map_smul, map_add, b.pp, add_comm]
    | @insert μ s hμ ih =>
      obtain ⟨M', h1, h2, h3⟩ := ih
      refine ⟨_, hr μ M' h1, fun ν hν V => ?_, fun V => ?_⟩
      · rw [mean_apply, mean_apply, LinearMap.map_smulₛₗ, map_add]
        have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [Complex.conj_ofNat]
        rw [hc]
        rcases eq_or_ne ν μ with rfl | hne
        · rw [a.rr, b.rr, add_comm]
        · have hs : ν ∈ s := (Finset.mem_insert.1 hν).resolve_left hne
          rw [h2 ν hs, b.comm ν μ hne, ← h2 ν hs (a.r μ V), a.comm ν μ hne, h3, b.rp, b.pp]
      · rw [mean_apply, mean_apply, map_smul, map_add, h3, a.rp, h3, b.rp]
  obtain ⟨M', h1, h2, h3⟩ := key Finset.univ
  exact ⟨M', h1, fun μ => h2 μ (Finset.mem_univ μ), h3⟩

theorem frefl_apply (μ : Fin 4) (F : Fam) (i N : ℕ) (γ : List (Fin 4)) : frefl μ F i N γ = sign μ γ • refl μ (F i N γ) := rfl

theorem fpar_apply (F : Fam) (i N : ℕ) (γ : List (Fin 4)) : fpar F i N γ = par (F i N γ) := rfl

theorem sign_sq (μ : Fin 4) (γ : List (Fin 4)) : sign μ γ * sign μ γ = 1 := by
  rw [sign, ← mul_pow]; simp

theorem star_sign (μ : Fin 4) (γ : List (Fin 4)) : (starRingEnd ℂ) (sign μ γ) = sign μ γ := by simp [sign]

theorem norm_sign (μ : Fin 4) (γ : List (Fin 4)) : ‖sign μ γ‖ = 1 := by simp [sign]

/-- The operators on labels. -/
def labelOps : Ops Label := ⟨lrefl, lpar, lrefl_lrefl, lpar_lpar, lrefl_lpar, fun _ _ h V => lrefl_comm h V⟩

/-- The operators on lattice fields. -/
def famOps : Ops Fam where
  r := frefl
  p := fpar
  rr μ F := by
    funext i N; ext1 γ
    rw [frefl_apply, frefl_apply, LinearMap.map_smulₛₗ, star_sign, refl_refl, smul_smul, sign_sq, one_smul]
  pp F := by funext i N; ext1 γ; rw [fpar_apply, fpar_apply, par_par]
  rp μ F := by funext i N; ext1 γ; rw [frefl_apply, fpar_apply, fpar_apply, frefl_apply, refl_par, map_smul]
  comm μ ν h F := by
    funext i N; ext1 γ
    rw [frefl_apply, frefl_apply, fpar_apply, frefl_apply, frefl_apply, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, star_sign, star_sign,
      refl_comm h, map_smul, map_smul, smul_smul, smul_smul, mul_comm]

/-! ## The dimensions of labels -/

theorem polyDim_mono {m n : ℕ} (h : m ≤ n) : polyDim m ≤ polyDim n := fun _ hP =>
  ⟨Submodule.span_mono (by rintro _ ⟨l, h1, h2, h3⟩; exact ⟨l, h1, h2.trans h, h3⟩) hP.1, hP.2⟩

theorem dim_mono {m n : ℕ} (h : m ≤ n) : Label.dim m ≤ Label.dim n :=
  Submodule.comap_mono (Submodule.map_mono (polyDim_mono h))

/-- Every label has a dimension. -/
theorem exists_dim (V : Label) : ∃ n, V ∈ Label.dim n := by
  have hd : Directed (· ≤ ·) labelsUpTo :=
    (show Monotone labelsUpTo from fun _ _ h => Submodule.map_mono (polyDim_mono h)).directed_le
  exact (Submodule.mem_iSup_of_directed _ hd).1 V.2

/-- A projection onto the labels up to dimension `n / 2` that commutes with the reflections and with parity. -/
theorem exists_proj (n : ℕ) : ∃ p : Label →ₗ[ℂ] Label, ((∀ V, p V ∈ Label.dim n) ∧ ∀ V ∈ Label.dim n, p V = V) ∧
    (∀ μ V, p (lrefl μ V) = lrefl μ (p V)) ∧ ∀ V, p (lpar V) = lpar (p V) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Label.dim n)
  refine exists_mean labelOps labelOps (fun p => (∀ V, p V ∈ Label.dim n) ∧ ∀ V ∈ Label.dim n, p V = V) ?_ ?_
    ((Label.dim n).subtype ∘ₗ Submodule.linearProjOfIsCompl _ q hq) ⟨fun V => Subtype.property _, fun V hV => ?_⟩
  · rintro M ⟨h1, h2⟩
    refine ⟨fun V => Submodule.smul_mem _ _ (add_mem (h1 V) (lpar_dim (h1 _))), fun V hV => ?_⟩
    rw [mean_apply, h2 V hV, h2 _ (show labelOps.p V ∈ _ from lpar_dim hV), labelOps.pp, ← two_smul ℂ V, smul_smul]; norm_num
  · rintro μ M ⟨h1, h2⟩
    refine ⟨fun V => Submodule.smul_mem _ _ (add_mem (h1 V) (lrefl_dim μ (h1 _))), fun V hV => ?_⟩
    rw [mean_apply, h2 V hV, h2 _ (show labelOps.r μ V ∈ _ from lrefl_dim μ hV), labelOps.rr, ← two_smul ℂ V, smul_smul]; norm_num
  · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hq ⟨V, hV⟩)

/-! ## Linear maps that are renormalizations -/

/-- The two conditions of `Renormalization`, for the label `V` as one of dimension at most `n / 2`. -/
def Good (tr : Trajectory) (n : ℕ) (F : Fam) : Prop :=
  (∀ i N γ, F i N γ ∈ polyDim (n - 2 * γ.length)) ∧ ∀ γ l, ∀ ε > 0, ∃ C, ∀ i N,
    ‖coeff l (F i N γ)‖ ≤ C * tr.a N ^ (-ε - ((n : ℝ) - 2 * γ.length - wordWeight l) / 2)

theorem coeff_add (l : List Factor) (P Q : Raw) : coeff l (P + Q) = coeff l P + coeff l Q := by rw [coeff, map_add]; rfl

theorem coeff_smul (l : List Factor) (c : ℂ) (P : Raw) : coeff l (c • P) = c * coeff l P := by rw [coeff, map_smul]; rfl

theorem Good.add {n : ℕ} {F G : Fam} (hF : Good tr n F) (hG : Good tr n G) : Good tr n (F + G) := by
  refine ⟨fun i N γ => add_mem (hF.1 i N γ) (hG.1 i N γ), fun γ l ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 γ l ε hε
  obtain ⟨D, hD⟩ := hG.2 γ l ε hε
  refine ⟨C + D, fun i N => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hC i N) (hD i N))
  rw [show (F + G) i N γ = F i N γ + G i N γ from rfl, coeff_add]
  exact norm_add_le _ _

theorem Good.smul {n : ℕ} {F : Fam} (c : ℂ) (hF : Good tr n F) : Good tr n (c • F) := by
  refine ⟨fun i N γ => Submodule.smul_mem _ c (hF.1 i N γ), fun γ l ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 γ l ε hε
  refine ⟨‖c‖ * C, fun i N => ?_⟩
  rw [show (c • F) i N γ = c • F i N γ from rfl, coeff_smul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i N) (norm_nonneg c)

theorem Good.par {n : ℕ} {F : Fam} (hF : Good tr n F) : Good tr n (fpar F) := by
  refine ⟨fun i N γ => par_dim (hF.1 i N γ), fun γ l ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hF.2 γ l ε hε
  exact ⟨C, fun i N => by rw [fpar_apply, par_coeff]; exact hC i N⟩

theorem Good.refl {n : ℕ} {F : Fam} (μ : Fin 4) (hF : Good tr n F) : Good tr n (frefl μ F) := by
  refine ⟨fun i N γ => Submodule.smul_mem _ _ (refl_dim μ (hF.1 i N γ)), fun γ l ε hε => ?_⟩
  obtain ⟨K, s, hK, hs, h⟩ := refl_coeff μ l
  choose C hC using fun l' => hF.2 γ l' ε hε
  refine ⟨K * ∑ l' ∈ s, C l', fun i N => ?_⟩
  rw [frefl_apply, coeff_smul, norm_mul, norm_sign, one_mul, mul_assoc, Finset.sum_mul]
  refine (h _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l' hl' => ?_) hK)
  rw [← hs l' hl']
  exact hC l' i N

/-- A linear map from labels to lattice fields with the two conditions of `Renormalization`. -/
def IsRen (tr : Trajectory) (M : Label →ₗ[ℂ] Fam) : Prop := ∀ n, ∀ V ∈ Label.dim n, Good tr n (M V)

theorem isRen_fam (R : Renormalization tr) : IsRen tr (fam R) := fun n V hV =>
  ⟨fun i N γ => R.ren_dim i N n V hV γ, fun γ l ε hε => R.ren_bound n V hV γ l ε hε⟩

theorem IsRen.exists_ren {M : Label →ₗ[ℂ] Fam} (h : IsRen tr M) : ∃ R : Renormalization tr, fam R = M :=
  ⟨{ ren := fun i N => { toFun := fun V => M V i N, map_add' := fun V W => by simp, map_smul' := fun c V => by simp }
     ren_dim := fun i N n V hV γ => (h n V hV).1 i N γ
     ren_bound := fun n V hV γ l ε hε => (h n V hV).2 γ l ε hε }, rfl⟩

/-- `s x - y` lies in `Z` when `x` and `y` differ from the values of one map by elements of `Z`. -/
theorem mean_mem {Z : Submodule ℂ Fam} {x y z : Fam} (h1 : x - z ∈ Z) (h2 : y - z ∈ Z) : (1 / 2 : ℂ) • (x + y) - z ∈ Z := by
  have : (1 / 2 : ℂ) • (x + y) - z = (1 / 2 : ℂ) • ((x - z) + (y - z)) := by module
  rw [this]
  exact Z.smul_mem _ (add_mem h1 h2)

/-- One renormalization that commutes modulo `Z` up to dimension `n / 2` has an exactly covariant mean, the same modulo `Z`. -/
theorem exists_sym (n : ℕ) (R : Renormalization tr) (Z : Submodule ℂ Fam) (Zrefl : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z) (Zpar : ∀ F ∈ Z, fpar F ∈ Z)
    (hrefl : ∀ μ, ∀ V ∈ Label.dim n, fam R (lrefl μ V) - frefl μ (fam R V) ∈ Z)
    (hpar : ∀ V ∈ Label.dim n, fam R (lpar V) - fpar (fam R V) ∈ Z) :
    ∃ M : Label →ₗ[ℂ] Fam, (IsRen tr M ∧ ∀ V ∈ Label.dim n, M V - fam R V ∈ Z) ∧
      (∀ μ V, M (lrefl μ V) = frefl μ (M V)) ∧ ∀ V, M (lpar V) = fpar (M V) := by
  refine exists_mean labelOps famOps (fun M => IsRen tr M ∧ ∀ V ∈ Label.dim n, M V - fam R V ∈ Z) ?_ ?_ (fam R)
    ⟨isRen_fam R, fun V _ => by rw [sub_self]; exact Z.zero_mem⟩
  · rintro M ⟨h1, h2⟩
    refine ⟨fun m V hV => ((h1 m V hV).add (h1 m _ (lpar_dim hV)).par).smul _, fun V hV => mean_mem (h2 V hV) ?_⟩
    have e := Zpar _ (add_mem (h2 _ (lpar_dim hV)) (hpar V hV))
    rwa [sub_add_sub_cancel, map_sub, show fpar (fpar (fam R V)) = fam R V from famOps.pp _] at e
  · rintro μ M ⟨h1, h2⟩
    refine ⟨fun m V hV => ((h1 m V hV).add ((h1 m _ (lrefl_dim μ hV)).refl μ)).smul _, fun V hV => mean_mem (h2 V hV) ?_⟩
    have e := Zrefl μ _ (add_mem (h2 _ (lrefl_dim μ hV)) (hrefl μ V hV))
    rwa [sub_add_sub_cancel, map_sub, show frefl μ (frefl μ (fam R V)) = fam R V from famOps.rr μ _] at e

/-! ## Gluing -/

/-- Maps `Q k` that agree on the labels up to `n₀ + k` with all later ones are the restrictions of one map. -/
theorem exists_glue (n₀ : ℕ) (Q : ℕ → Label →ₗ[ℂ] Fam) (h : ∀ k, ∀ V ∈ Label.dim (n₀ + k), Q (k + 1) V = Q k V) :
    ∃ M : Label →ₗ[ℂ] Fam, ∀ k, ∀ V ∈ Label.dim (n₀ + k), M V = Q k V := by
  have h' : ∀ k j, k ≤ j → ∀ V ∈ Label.dim (n₀ + k), Q j V = Q k V := by
    intro k j hkj V hV
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [h j V (dim_mono (by omega) hV), ih]
  choose d hd using exists_dim
  have hd' : ∀ V, V ∈ Label.dim (n₀ + d V) := fun V => dim_mono (by omega) (hd V)
  have key : ∀ k, ∀ V ∈ Label.dim (n₀ + k), Q (d V) V = Q k V := fun k V hV => by
    rw [← h' _ _ (le_max_left (d V) k) V (hd' V), h' _ _ (le_max_right (d V) k) V hV]
  refine ⟨{ toFun := fun V => Q (d V) V, map_add' := fun V W => ?_, map_smul' := fun c V => ?_ }, key⟩
  · have hV : V ∈ Label.dim (n₀ + max (d V) (d W)) := dim_mono (by omega) (hd V)
    have hW : W ∈ Label.dim (n₀ + max (d V) (d W)) := dim_mono (by omega) (hd W)
    rw [key _ _ (add_mem hV hW), key _ _ hV, key _ _ hW, map_add]
  · rw [key _ _ (Submodule.smul_mem _ c (hd' V)), map_smul]; rfl

/-- `S 0` up to `n₀ / 2`, then `S (k + 1)` on the complement given by the projection `p k`. -/
def glued (S : ℕ → Label →ₗ[ℂ] Fam) (p : ℕ → Label →ₗ[ℂ] Label) : ℕ → Label →ₗ[ℂ] Fam
  | 0 => S 0
  | k + 1 => glued S p k ∘ₗ p k + S (k + 1) ∘ₗ (LinearMap.id - p k)

theorem glued_succ (S : ℕ → Label →ₗ[ℂ] Fam) (p : ℕ → Label →ₗ[ℂ] Label) (k : ℕ) (V : Label) :
    glued S p (k + 1) V = glued S p k (p k V) + S (k + 1) (V - p k V) := rfl

/-! ## One covariant map -/

/-- **One covariant map.** `R n` are the fields of the notes up to dimension `n / 2`. `Z` is a space of fields that are 0 in the limit. Modulo
`Z` each `R n` commutes with the reflections and with parity, and a field of `R (n + 1)` with a label up to `n` is a field of `R n` with a label
up to `n`. Then there is one `R'` that commutes exactly and has all these fields modulo `Z`. Up to the first dimension `n₀` it is `R n₀` modulo `Z`.
Modulo `Z` every field of `R'` is a sum of fields of the given maps. -/
theorem exists_covariant (n₀ : ℕ) (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam) (Zrefl : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z)
    (Zpar : ∀ F ∈ Z, fpar F ∈ Z)
    (refl : ∀ n, n₀ ≤ n → ∀ μ, ∀ V ∈ Label.dim n, fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ Z)
    (par : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, fam (R n) (lpar V) - fpar (fam (R n) V) ∈ Z)
    (older : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R (n + 1)) V - fam (R n) W ∈ Z) :
    ∃ R' : Renormalization tr, Covariant R' ∧ (∀ V ∈ Label.dim n₀, fam R' V - fam (R n₀) V ∈ Z) ∧
      (∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R n) V - fam R' W ∈ Z) ∧
      ∀ V, fam R' V ∈ (⨆ n, LinearMap.range (fam (R n))) ⊔ Z := by
  choose S hS Sr Sp using fun k => exists_sym (n₀ + k) (R (n₀ + k)) Z Zrefl Zpar (refl _ (by omega)) (par _ (by omega))
  choose p hp pr pp using fun k => exists_proj (n₀ + k)
  -- the projections respect all dimensions
  have pdim : ∀ k n, ∀ V ∈ Label.dim n, p k V ∈ Label.dim n := fun k n V hV => by
    rcases le_total (n₀ + k) n with h | h
    · exact dim_mono h ((hp k).1 V)
    · rwa [(hp k).2 V (dim_mono h hV)]
  have Qren : ∀ k, IsRen tr (glued S p k) := fun k => by
    induction k with
    | zero => exact (hS 0).1
    | succ k ih => exact fun n V hV => (ih n _ (pdim k n V hV)).add ((hS (k + 1)).1 n _ (sub_mem hV (pdim k n V hV)))
  have Qr : ∀ k μ V, glued S p k (lrefl μ V) = frefl μ (glued S p k V) := fun k μ => by
    induction k with
    | zero => exact Sr 0 μ
    | succ k ih => intro V; rw [glued_succ, glued_succ, pr, ih, ← map_sub, Sr, map_add]
  have Qp : ∀ k V, glued S p k (lpar V) = fpar (glued S p k V) := fun k => by
    induction k with
    | zero => exact Sp 0
    | succ k ih => intro V; rw [glued_succ, glued_succ, pp, ih, ← map_sub, Sp, map_add]
  have Qstep : ∀ k, ∀ V ∈ Label.dim (n₀ + k), glued S p (k + 1) V = glued S p k V := fun k V hV => by
    rw [glued_succ, (hp k).2 V hV, sub_self, map_zero, add_zero]
  have SX : ∀ k, ∀ V ∈ Label.dim (n₀ + k), S k V ∈ (⨆ n, LinearMap.range (fam (R n))) ⊔ Z := fun k V hV => by
    rw [← sub_add_cancel (S k V) (fam (R (n₀ + k)) V)]
    exact add_mem (Submodule.mem_sup_right ((hS k).2 V hV))
      (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (n₀ + k) (LinearMap.mem_range_self _ V)))
  have QX : ∀ k, ∀ V ∈ Label.dim (n₀ + k), glued S p k V ∈ (⨆ n, LinearMap.range (fam (R n))) ⊔ Z := fun k => by
    induction k with
    | zero => exact SX 0
    | succ k ih => exact fun V hV => add_mem (ih _ ((hp k).1 V)) (SX (k + 1) _ (sub_mem hV (pdim k _ V hV)))
  obtain ⟨M, hM⟩ := exists_glue n₀ _ Qstep
  have hdim : ∀ V, ∃ k, V ∈ Label.dim (n₀ + k) := fun V => (exists_dim V).imp fun k h => dim_mono (by omega) h
  have Mren : IsRen tr M := fun n V hV => by rw [hM n V (dim_mono (by omega) hV)]; exact Qren n n V hV
  obtain ⟨R', rfl⟩ := Mren.exists_ren
  refine ⟨R', ⟨fun μ V => ?_, fun V => ?_⟩, fun V hV => ?_, fun n hn => ?_, fun V => ?_⟩
  · obtain ⟨k, hk⟩ := hdim V
    rw [hM k _ (lrefl_dim μ hk), hM k V hk, Qr]
  · obtain ⟨k, hk⟩ := hdim V
    rw [hM k _ (lpar_dim hk), hM k V hk, Qp]
  · rw [hM 0 V hV]; exact (hS 0).2 V hV
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero =>
      intro V hV
      refine ⟨V, hV, ?_⟩
      rw [hM 0 V hV, ← neg_sub]; exact Z.neg_mem ((hS 0).2 V hV)
    | succ k ih =>
      intro V hV
      -- the old part of `V`
      obtain ⟨W₀, hW₀, h₀⟩ := older (n₀ + k) (by omega) (p k V) ((hp k).1 V)
      obtain ⟨W₁, hW₁, h₁⟩ := ih W₀ hW₀
      -- the new part
      have hc : V - p k V ∈ Label.dim (n₀ + (k + 1)) := sub_mem hV (pdim k _ V hV)
      have h₂ := (hS (k + 1)).2 _ hc
      have e : fam R' (V - p k V) = S (k + 1) (V - p k V) := by
        rw [hM (k + 1) _ hc, glued_succ, map_sub (p k), (hp k).2 _ ((hp k).1 V), sub_self, map_zero, zero_add, sub_zero]
      refine ⟨W₁ + (V - p k V), add_mem (dim_mono (by omega) hW₁) hc, ?_⟩
      have h := sub_mem (add_mem h₀ h₁) h₂
      convert h using 1
      rw [map_add (fam R'), e, map_sub (fam (R (n₀ + (k + 1)))), show n₀ + k + 1 = n₀ + (k + 1) from rfl]
      abel
  · obtain ⟨k, hk⟩ := hdim V
    rw [hM k V hk]; exact QX k V hk

end LatticeDag.OneMap
