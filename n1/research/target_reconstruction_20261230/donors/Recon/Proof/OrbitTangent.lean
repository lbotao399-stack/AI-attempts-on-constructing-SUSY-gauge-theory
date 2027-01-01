import Recon.Proof.OrbitSmooth

/-! # `OrbitTangent`: the derivative of a moved word is linear in the first derivative of the motion

The scalar product of the derivative with the vector of a positive word `L` is the derivative of the Gram function at the unit motion. These vectors
are total. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology

open Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon.Orbit


/-- The unit motion. -/
theorem rigid_one (o : Ops Label) (F : Wd Label) : Rigid o 1 1 0 F F :=
  List.forall₂_same.2 fun p _ => ⟨by rw [show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl, fun x x' h => by
    have : euc x' = euc x := by simpa using h
    rw [Plane.euc_inj' this, add_zero]⟩

theorem one_unitary : (1 : SL2).1 ∈ unitaryGroup (Fin 2) ℂ := one_mem (unitaryGroup (Fin 2) ℂ)

/-- A word that is moved by the unit motion is at positive times. -/
theorem positive_one {o : Ops Label} {F F' : Wd Label} (r : Rigid o 1 1 0 F F') (h : Positive F) : Positive F' :=
  (positive_moved one_unitary one_unitary r h.1.1).2 ((positive_moved one_unitary one_unitary (rigid_one o F) h.1.1).1 h)

end Recon.Orbit

namespace Recon

open Orbit

theorem orbitTangent_of (g : OrbitGram Label) (os : OrbitSmooth Label) : OrbitTangent Label := by
  intro S G o ax K F pF A B y Ft a b sm u z r dA dB dy
  have p0 (i) : Positive (Ft i 0) := by
    have := r i 0
    rw [(z i).1, (z i).2.1, (z i).2.2] at this
    exact positive_one this pF
  -- The curves have derivatives at 0.
  have key (i) : (∀ᶠ t in 𝓝 (0 : ℝ), Positive (Ft i t)) ∧ HasDerivAt (fun t => K.cls (Ft i t)) (deriv (fun t => K.cls (Ft i t)) 0) 0 := by
    have := os S G o ax K (fun p => A i p.1) (fun p => B i p.1) (fun p => y i p.1) (fun j k => ((sm i).1 j k).comp contDiff_fst)
      (fun j k => ((sm i).2.1 j k).comp contDiff_fst) ((sm i).2.2.comp contDiff_fst) (fun p => u i p.1) F (fun p => Ft i p.1) pF
      (fun p => r i p.1) (0, 0) (p0 i)
    have c : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
    refine ⟨(c.continuous.tendsto 0).eventually this.1, ?_⟩
    exact ((ContDiffAt.comp (g := fun q : ℝ × ℝ => K.cls (Ft i q.1)) (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) this.2
      c.contDiffAt).differentiableAt (by simp)).hasDerivAt
  let m (i : Fin 3) (t : ℝ) : Mot := mot (A i t) (B i t) (y i t)
  let m' (i : Fin 3) : Mot := (fun j k => deriv (fun t => (A i t).1 j k) 0, fun j k => deriv (fun t => (B i t).1 j k) 0, deriv (y i) 0)
  have dm (i) : HasDerivAt (m i) (m' i) 0 :=
    (hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun k => (((sm i).1 j k).differentiable (by simp) 0).hasDerivAt).prodMk
      ((hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun k => (((sm i).2.1 j k).differentiable (by simp) 0).hasDerivAt).prodMk
        (((sm i).2.2.differentiable (by simp) 0).hasDerivAt))
  have lin : m' 0 = a • m' 1 + b • m' 2 := by
    refine Prod.ext (funext fun j => funext fun k => ?_) (Prod.ext (funext fun j => funext fun k => ?_) dy)
    · simpa [m'] using dA j k
    · simpa [m'] using dB j k
  rw [← sub_eq_zero]
  refine K.dense.eq_zero_of_inner_right (𝕜 := ℂ) fun v hv => ?_
  induction hv using Submodule.span_induction with
  | zero => exact inner_zero_left _
  | add v w _ _ hv hw => rw [inner_add_left, hv, hw, add_zero]
  | smul c v _ hv => rw [inner_smul_left, hv, mul_zero]
  | mem v hv =>
    obtain ⟨L, pL, rfl⟩ := hv
    obtain ⟨Φ, hΦ⟩ := g S G o ax K L F pL pF
    have h (i t) (p : Positive (Ft i t)) := hΦ _ _ _ _ _ _ _ _ one_unitary one_unitary (u i t).1 (u i t).2 (rigid_one o L) (r i t) pL p
    let e : Mot := mot 1 1 0
    have m0 (i) : m i 0 = e := by simp only [m, e, (z i).1, (z i).2.1, (z i).2.2]
    have dΦ : HasFDerivAt Φ (fderiv ℝ Φ (e, e)) (e, e) := by
      have := (h 0 0 (p0 0)).1
      change ContDiffAt ℝ ∞ Φ (e, m 0 0) at this
      rw [m0] at this
      exact (this.differentiableAt (by simp)).hasFDerivAt
    have d (i) : ⟪K.cls L, deriv (fun t => K.cls (Ft i t)) 0⟫_ℂ = fderiv ℝ Φ (e, e) (0, m' i) := by
      have l := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) dΦ ((hasDerivAt_const (0 : ℝ) e).prodMk (dm i)) (by rw [m0])
      have q := (hasDerivAt_const (0 : ℝ) (K.cls L)).inner ℂ (key i).2
      simp only [inner_zero_left, add_zero] at q
      refine q.unique (l.congr_of_eventuallyEq ?_)
      filter_upwards [(key i).1] with t p using (h i t p).2
    have s (c : ℝ) (x y : K.H) : ⟪x, c • y⟫_ℂ = c • ⟪x, y⟫_ℂ := by rw [← Complex.coe_smul, inner_smul_right, Complex.real_smul]
    simp only [inner_sub_right, inner_add_right, s, d, lin]
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
    simp

end Recon
