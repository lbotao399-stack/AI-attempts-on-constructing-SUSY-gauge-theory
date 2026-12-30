import LatticeDag.SectorNodes

/-! # Derivations on words

The charges and the momentum act on a word of fields by a rule for one field: `D((V, h) l) = (φ V, τ h) l + (σ V, h) D l` (`der`). The charges have
`φ = δ α`, `σ = par`, the momentum has `τ = -(phase) ∂_μ`. In every sector where an operator `q` satisfies this rule and kills the vector `u` at the end of
the words, the word `der X` stands for `q` applied to the word `X` (`der_at`). -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace GoT.LineDeriv
open Complex GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SectorCharge

variable {T : Theory}

/-- The empty word. -/
def one (T : Theory) : Combo T := Finsupp.single [] 1

theorem one_mem : one T ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by simp)

theorem op_single (V : T.L) (h : Test) (l : List (T.L × Test)) (c : ℂ) :
    op V h (Finsupp.single l c) = Finsupp.single ((V, h) :: l) c := by
  rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Linear maps on words agree if they agree on the empty word and the equality passes to one more field. -/
theorem ext_op {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : Combo T →ₗ[ℂ] M} (h1 : f (one T) = g (one T))
    (h2 : ∀ V h X, f X = g X → f (op V h X) = g (op V h X)) (X : Combo T) : f X = g X := by
  have w (l : List (T.L × Test)) : f (Finsupp.single l 1) = g (Finsupp.single l 1) := by
    induction l with
    | nil => exact h1
    | cons p l ih => rw [← op_single]; exact h2 _ _ _ ih
  induction X using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add X Y a b => rw [map_add, map_add, a, b]
  | single l c =>
    have : (Finsupp.single l c : Combo T) = c • Finsupp.single l 1 := by simp
    rw [this, map_smul, map_smul, w]

/-! ## The word at a vector -/

section at'
variable (F : Sector T)

/-- The combination `X` of words applied to the vector `u`. -/
def vecAt (u : F.U.smooth) : Combo T →ₗ[ℂ] F.U.smooth :=
  Finsupp.linearCombination ℂ fun l => (l.map fun p => F.field p.1 p.2).prod u

theorem vecAt_one (u : F.U.smooth) : vecAt F u (one T) = u := by
  rw [vecAt, one, Finsupp.linearCombination_single, one_smul]; rfl

theorem vecAt_op (u : F.U.smooth) (V : T.L) (h : Test) (X : Combo T) : vecAt F u (op V h X) = F.field V h (vecAt F u X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add X Y a b => simp only [map_add, a, b]
  | single l c =>
    rw [op_single, vecAt, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
    rfl

theorem vecAt_vac : vecAt F F.Ω = vec F := rfl

end at'

/-! ## Derivations -/

section der
variable (φ σ : T.L →ₗ[ℂ] T.L) (τ : Test →ₗ[ℂ] Test)

def dw : List (T.L × Test) → Combo T
  | [] => 0
  | p :: l => Finsupp.single ((φ p.1, τ p.2) :: l) 1 + op (σ p.1) p.2 (dw l)

/-- The derivation. -/
def der : Combo T →ₗ[ℂ] Combo T := Finsupp.linearCombination ℂ (dw φ σ τ)

theorem der_one : der φ σ τ (one T) = 0 := by rw [der, one, Finsupp.linearCombination_single, dw, smul_zero]

theorem der_op (V : T.L) (h : Test) (X : Combo T) :
    der φ σ τ (op V h X) = op (φ V) (τ h) X + op (σ V) h (der φ σ τ X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add X Y a b => simp only [map_add, a, b]; abel
  | single l c =>
    rw [op_single, op_single, der, Finsupp.linearCombination_single, Finsupp.linearCombination_single, dw, smul_add, map_smul]
    simp

variable {φ σ τ}

theorem der_mem (hτ : ∀ h : Test, HasCompactSupport h → HasCompactSupport (τ h)) {X : Combo T} (hX : X ∈ cpt T) : der φ σ τ X ∈ cpt T := by
  have w (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport p.2) : dw φ σ τ l ∈ cpt T := by
    induction l with
    | nil => exact zero_mem _
    | cons p l ih =>
      refine add_mem (Finsupp.single_mem_supported ℂ _ fun q hq => ?_)
        (op_mem (hl p (List.mem_cons_self ..)) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [hτ _ (hl p (List.mem_cons_self ..)), hl q (List.mem_cons_of_mem _ hq)]
  rw [der, Finsupp.linearCombination_apply]
  exact sum_mem fun l hl => Submodule.smul_mem _ _ (w l (hX hl))

/-- The derivation is the operator `q`. -/
theorem der_at {F : Sector T} {u : F.U.smooth} {q : Module.End ℂ F.U.smooth} (h0 : q u = 0)
    (hq : ∀ V h, q * F.field V h = F.field (φ V) (τ h) + F.field (σ V) h * q) (X : Combo T) :
    vecAt F u (der φ σ τ X) = q (vecAt F u X) := by
  refine ext_op (f := vecAt F u ∘ₗ der φ σ τ) (g := q ∘ₗ vecAt F u) ?_ (fun V h X e => ?_) X
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, der_one, map_zero, vecAt_one, h0]
  · have e : vecAt F u (der φ σ τ X) = q (vecAt F u X) := e
    have := LinearMap.congr_fun (hq V h) (vecAt F u X)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, der_op, map_add, vecAt_op, vecAt_op, vecAt_op, e]
    exact this.symm

end der

/-! ## Charges and momentum -/

/-- `Q_α` on words. -/
def dc (α : Fin 2) : Combo T →ₗ[ℂ] Combo T := der (T.δ α) T.par LinearMap.id
/-- `Q̄_α` on words. -/
def db (α : Fin 2) : Combo T →ₗ[ℂ] Combo T := der (T.δb α) T.par LinearMap.id
/-- The test function of `[P_μ, φ_V(h)]`. -/
def dt (μ : Fin 4) : Test →ₗ[ℂ] Test := (-(pc μ)) • (SchwartzMap.pderivCLM ℂ (EuclideanSpace.single μ (1 : ℝ))).toLinearMap
/-- `P_μ` on words. -/
def dp (μ : Fin 4) : Combo T →ₗ[ℂ] Combo T := der LinearMap.id LinearMap.id (dt μ)

theorem dc_mem (α) {X : Combo T} (hX : X ∈ cpt T) : dc α X ∈ cpt T := by
  rw [dc]; exact der_mem (τ := LinearMap.id) (fun _ h => h) hX
theorem db_mem (α) {X : Combo T} (hX : X ∈ cpt T) : db α X ∈ cpt T := by
  rw [db]; exact der_mem (τ := LinearMap.id) (fun _ h => h) hX
theorem dp_mem (μ) {X : Combo T} (hX : X ∈ cpt T) : dp μ X ∈ cpt T := by
  rw [dp]; exact der_mem (τ := dt μ) (fun h hh => deriv_cpt hh (-(pc μ)) (EuclideanSpace.single μ (1 : ℝ))) hX

theorem dp_der (φ σ : T.L →ₗ[ℂ] T.L) (μ) (X : Combo T) : dp μ (der φ σ LinearMap.id X) = der φ σ LinearMap.id (dp μ X) := by
  refine ext_op (f := dp μ ∘ₗ der φ σ LinearMap.id) (g := der φ σ LinearMap.id ∘ₗ dp μ) ?_ (fun V h X e => ?_) X
  · simp only [LinearMap.comp_apply, dp, der_one, map_zero]
  · have e : dp μ (der φ σ LinearMap.id X) = der φ σ LinearMap.id (dp μ X) := e
    rw [dp] at e
    simp only [LinearMap.comp_apply, dp, der_op, map_add, LinearMap.id_apply, e]
    abel

/-- `P_μ` kills an invariant vector. -/
theorem P_fixed {T : Theory} {u : T.U.smooth} (h : ∀ x, T.U.trans x u = u) (μ : Fin 4) : T.U.P μ u = 0 := by
  have : T.U.gen (EuclideanSpace.single μ 1) u = 0 := by
    ext
    change fderiv ℝ (fun x => T.U.trans x u) 0 _ = 0
    simp [h]
  rw [PoincareRep.P, LinearMap.smul_apply, this, smul_zero]

theorem dp_vec {F : Sector T} (hF : Fields F.theory) (μ) (X : Combo T) : vec F (dp μ X) = F.U.P μ (vec F X) := by
  refine der_at (F := F) (P_fixed (T := F.theory) hF.vacuum_trans μ) (fun V h => ?_) X
  exact sub_eq_iff_eq_add.mp (momentum_field hF μ V h)

/-- `1 + P_0` on words. -/
def de : Combo T →ₗ[ℂ] Combo T := LinearMap.id + dp 0

theorem de_vec {F : Sector T} (hF : Fields F.theory) (k : ℕ) (X : Combo T) : vec F (de^[k] X) = F.U.energy k (vec F X) := by
  induction k with
  | zero => exact (Point.energy_zero _ _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', de, LinearMap.add_apply, map_add, dp_vec hF, ← de]
    rw [Point.energy_succ, LinearMap.id_apply, ih]

theorem de_der (φ σ : T.L →ₗ[ℂ] T.L) (k : ℕ) (X : Combo T) : de^[k] (der φ σ LinearMap.id X) = der φ σ LinearMap.id (de^[k] X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, de, LinearMap.add_apply, LinearMap.add_apply, dp_der, map_add]
    rfl

/-! ## Lorentz maps -/

/-- The words moved by `A`. -/
def turnC (T : Theory) (A : SL2) : Combo T →ₗ[ℂ] Combo T := Finsupp.lmapDomain ℂ ℂ (turn T A)

theorem turnC_vec {F : Sector T} (hF : Relativity F.theory) (A : SL2) (X : Combo T) :
    vec F (turnC T A X) = GoT.lo F.theory A (vec F X) := by
  refine LinearMap.congr_fun (f := vec F ∘ₗ turnC T A) (g := GoT.lo F.theory A ∘ₗ vec F) (Finsupp.lhom_ext fun l c => ?_) X
  have o : GoT.lo F.theory A F.Ω = F.Ω := Subtype.ext (hF.vacuum_lor A)
  have := lor_prod hF A l F.Ω
  rw [o] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, turnC, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, map_smul]
  exact congrArg (c • ·) this.symm

theorem turnC_mem (A : SL2) {X : Combo T} (hX : X ∈ cpt T) : turnC T A X ∈ cpt T := by
  have : cpt T ≤ (cpt T).comap (turnC T A) := by
    rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.span_le,
      ← Finsupp.supported_eq_span_single]
    rintro _ ⟨l, hl, rfl⟩
    change turnC T A (Finsupp.single l 1) ∈ cpt T
    rw [turnC, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine Finsupp.single_mem_supported ℂ _ ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    let e : E4 ≃L[ℝ] E4 := ((LinearEquiv.ofLinear (lorentz A⁻¹) (lorentz A)
      (by ext1 x; exact lorentz_inv A x)
      (by ext1 x; have := lorentz_inv A⁻¹ x; rw [inv_inv] at this; exact this)).toContinuousLinearEquiv)
    exact (hl q hq).comp_homeomorph e.toHomeomorph
  exact this hX

end SectorCharge
