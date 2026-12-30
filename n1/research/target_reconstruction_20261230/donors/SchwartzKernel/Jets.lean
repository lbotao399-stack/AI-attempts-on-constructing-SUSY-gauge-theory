import SchwartzKernel.Basic

/-! # Schwartz functions inside a Banach space

`J m` sends a Schwartz function to its weighted derivatives with weight and order at most `m`. Its norm is `sn m`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology BoundedContinuousFunction

open MeasureTheory Filter

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Values of the `n`-th derivative. -/
abbrev MM (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ

instance (n : ℕ) : NormedAddCommGroup (MM V n) := inferInstance

instance (n : ℕ) : NormedSpace ℂ (MM V n) := inferInstance

instance (n : ℕ) : NormedSpace ℝ (MM V n) := inferInstance

instance (n : ℕ) : CompleteSpace (MM V n) := inferInstance

/-- Bounded continuous weighted derivatives up to order and weight `m`. -/
def Jets (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (m : ℕ) := (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2

instance (m : ℕ) : NormedAddCommGroup (Jets V m) := inferInstanceAs (NormedAddCommGroup ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))

instance (m : ℕ) : NormedSpace ℂ (Jets V m) := inferInstanceAs (NormedSpace ℂ ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))

instance (m : ℕ) : CompleteSpace (Jets V m) := inferInstanceAs (CompleteSpace ((p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2))

theorem jet_bound {m : ℕ} (p : Finset.Iic (m, m)) (f : 𝓢(V, ℂ)) (x : V) :
    ‖(‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2)‖ ≤ sn m f := by
  obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp p.2)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact le_sn h1 h2 f x

/-- The weighted derivatives of a Schwartz function. -/
def jet (m : ℕ) (f : 𝓢(V, ℂ)) : Jets V m := fun p =>
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2))
    ((continuous_norm.pow _).smul ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)))
    (sn m f) (jet_bound p f)

/-- Evaluation of one weighted derivative at a point. -/
def ev (m : ℕ) (p : Finset.Iic (m, m)) (x : V) : Jets V m →L[ℂ] MM V p.1.2 :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun p : Finset.Iic (m, m) => V →ᵇ MM V p.1.2) p)

theorem ev_jet (m : ℕ) (f : 𝓢(V, ℂ)) (p : Finset.Iic (m, m)) (x : V) :
    ev m p x (jet m f) = (‖x‖ ^ p.1.1 : ℝ) • (iteratedFDeriv ℝ p.1.2 f x : MM V p.1.2) := rfl

theorem Jets.ext {m : ℕ} {u v : Jets V m} (h : ∀ p x, ev m p x u = ev m p x v) : u = v :=
  funext fun p => BoundedContinuousFunction.ext fun x => h p x

theorem norm_ev_le (m : ℕ) (p : Finset.Iic (m, m)) (x : V) (u : Jets V m) : ‖ev m p x u‖ ≤ ‖u‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm (u p) x).trans
    (norm_le_pi_norm (f := (u : (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2)) p)

theorem norm_jet_le (m : ℕ) (f : 𝓢(V, ℂ)) : ‖jet m f‖ ≤ sn m f :=
  (pi_norm_le_iff_of_nonneg (x := (jet m f : (p : Finset.Iic (m, m)) → V →ᵇ MM V p.1.2)) (sn_nonneg m f)).mpr
    fun p => (BoundedContinuousFunction.norm_le (sn_nonneg m f)).mpr (jet_bound p f)

theorem sn_le_norm_jet (m : ℕ) (f : 𝓢(V, ℂ)) : sn m f ≤ ‖jet m f‖ := by
  refine sn_le (norm_nonneg _) fun k hk n hn x => ?_
  have h := norm_ev_le m ⟨(k, n), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hk, hn⟩)⟩ x (jet m f)
  rwa [ev_jet, norm_smul, Real.norm_of_nonneg (by positivity)] at h

theorem jet_add (m : ℕ) (f h : 𝓢(V, ℂ)) : jet m (f + h) = jet m f + jet m h := Jets.ext fun p x => by
  have e : ((f + h : 𝓢(V, ℂ)) : V → ℂ) = (f : V → ℂ) + h := rfl
  rw [map_add, ev_jet, ev_jet, ev_jet, e, iteratedFDeriv_add_apply (f.smooth _).contDiffAt (h.smooth _).contDiffAt, smul_add]

theorem jet_smul (m : ℕ) (c : ℂ) (f : 𝓢(V, ℂ)) : jet m (c • f) = c • jet m f := Jets.ext fun p x => by
  have e : ((c • f : 𝓢(V, ℂ)) : V → ℂ) = c • (f : V → ℂ) := rfl
  rw [map_smul, ev_jet, ev_jet, e, iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, smul_comm]

/-- The embedding as a continuous linear map. -/
def J (m : ℕ) : 𝓢(V, ℂ) →L[ℂ] Jets V m :=
  clmOf { toFun := jet m, map_add' := jet_add m, map_smul' := jet_smul m } 1 m zero_le_one
    fun f => (norm_jet_le m f).trans (one_mul _).ge

theorem J_apply (m : ℕ) (f : 𝓢(V, ℂ)) : J m f = jet m f := rfl

end SchwartzKernel
