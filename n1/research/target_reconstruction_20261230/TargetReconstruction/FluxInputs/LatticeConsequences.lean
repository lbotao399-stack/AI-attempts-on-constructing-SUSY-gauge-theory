import TargetReconstruction.FluxInputs.LatticeScale
import TargetReconstruction.FluxInputs.LatticeParts

namespace TargetReconstruction.Flux.Lattice
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 400000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {Ω : T.domain} {J : V} {D : V →ₗ[ℂ] V}


def mass (c : X → ℝ) := ∑ᶠ m : Z, c (pt m)^2

/-- The dilated cutoff equal to one in the unit box has at least cubic mass. -/
theorem mass_lower (n : ℕ) (hn : 1 ≤ (n : ℝ)) :
    (n : ℝ)^3 ≤ mass (dil (cut 1) n) := by
  obtain ⟨B,hB,h⟩ := radius (cut_compact 1)
  obtain ⟨M,hM⟩ := exists_nat_ge (B*n + n)
  have hs : Function.support (fun m => dil (cut 1) n (pt m)^2) ⊆ (box M : Set Z) := by
    intro m hm
    apply mem_box.mpr
    by_contra! e
    exact hm (by dsimp only; rw [dil_out h hn _ (by linarith), zero_pow (by decide : 2 ≠ 0)])
  rw [mass, finsum_eq_sum_of_support_subset _ hs]
  have hsub : box n ⊆ box M := fun m hm => mem_box.mpr ((mem_box.mp hm).trans (by nlinarith))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  have e (m : Z) (hm : m ∈ box n) : dil (cut 1) n (pt m)^2 = 1 := by
    have hn' : 0 < (n : ℝ) := by linarith
    have a : ‖(n : ℝ)⁻¹ • pt m‖ ≤ ((1 : ℕ) : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, Nat.cast_one]
      exact (div_le_one hn').mpr (mem_box.mp hm)
    rw [dil, unity a, one_pow]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one, card_box]
  gcongr; linarith

/-- The product of the dilated cutoff with the time test satisfies the scaled estimate. -/
theorem scale_result (L : LatticeNode) (W : Wightman o T) (R : Regular T) (hj : o.par J = -J)
    (hd : Commutes o T J D) (hΩ : (Ω:T.H) = T.vacuum)
    {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (st : HasCompactSupport t) (it : ∫ s, t s = 1)
    {b : X → ℝ} (hb : ContDiff ℝ ∞ b) (sb : HasCompactSupport b) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ a : X, ‖a‖ ≤ r → ∀ h : Test,
      (∀ x, h x = ↑(t (x 3) * dil b r (space x))) →
      size o T Ω J h ≤ 2 * (number T (D (o.star J))).re * mass (dil b r) + C*r ∧
      ∀ g : Test, (∀ x, g x = ↑(t (x 3) * diff (dil b r) a (space x))) →
      size o T Ω J g ≤ 2 * (number T (D (o.star J))).re * mass (diff (dil b r) a) + C*‖a‖^2/r := by
  obtain ⟨C,A,k,hC,hA,u⟩ := (L V o T W R J D hj hd Ω hΩ).2 t ht st it
  obtain ⟨B,hB,bs⟩ := radius sb
  obtain ⟨M,hM,d⟩ := bounds hb sb (k+1)
  refine ⟨C * (2*(B+1+A)+3)^3 * M^2, ?_⟩
  intro r hr a ha f hf
  have hr0 : 0 < r := by linarith
  have e := both_out bs hr ha
  have c1 := fun x hx => (e x hx).1
  have c2 := fun x hx => (e x hx).2
  have h1 : 0 ≤ B+1 := by linarith
  constructor
  · obtain ⟨q,hq,dq,v⟩ := majorant (k := k) hA h1 hr c1
      (fun i hi hk => derivative hb hr hM d i 1 hi (by omega))
    refine (u _ (dil_smooth hb r) (compact_of_out c1) q hq dq f (fun x => by rw [hf, ofReal_mul]; rfl)).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left v hC).trans_eq ?_))
    field_simp
  · intro g hg
    obtain ⟨q,hq,dq,v⟩ := majorant (k := k) hA h1 hr c2 (derivative_diff hb hr hM d a)
    refine (u _ (diff_smooth (dil_smooth hb r) a) (compact_of_out c2) q hq dq g (fun x => by rw [hg, ofReal_mul]; rfl)).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left v hC).trans_eq ?_))
    field_simp

/-- Negative volume density contradicts the linear bound for sufficiently large boxes. -/
theorem nonnegative (z C : ℝ) (h : ∀ n : ℕ, 1 ≤ (n : ℝ) →
    0 ≤ 2*z * mass (dil (cut 1) n) + C*n) : 0 ≤ z := by
  by_contra! hz
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C / (-(2*z))))
  have hn2 := (max_lt_iff.mp hn).1
  have hC := (div_lt_iff₀ (by linarith : 0 < -(2*z))).mp (max_lt_iff.mp hn).2
  have hn3 : (n:ℝ)^2 ≤ mass (dil (cut 1) n) :=
    (pow_le_pow_right₀ hn2.le (by decide : 2 ≤ 3)).trans (mass_lower n hn2.le)
  linarith only [h n hn2.le, mul_le_mul_of_nonpos_left hn3 hz.le,
    mul_lt_mul_of_pos_right hC (by linarith : 0 < (n:ℝ))]

end
end TargetReconstruction.Flux.Lattice

namespace TargetReconstruction.Flux
open Lattice MeasureTheory Paper
open scoped ContDiff

/-- Cubic growth of the volume term forces a nonnegative real variation number. -/
theorem positiveNode_of : LatticeNode → PositiveNode := by
  intro L V _ _ o T W R J D hj hd
  let Ω : T.domain := ⟨T.vacuum,W.vacuum_mem⟩
  refine ⟨(L V o T W R J D hj hd Ω rfl).1, ?_⟩
  obtain ⟨t,ht,st,it⟩ := time_exists
  have hc : ContDiff ℝ ∞ (cut 1) :=
    ContDiff.sum fun m _ => smooth.comp (contDiff_id.sub contDiff_const)
  obtain ⟨C,e⟩ := scale_result L W R hj hd (Ω := Ω) rfl ht st it hc (cut_compact 1)
  refine nonnegative _ C fun n hn => ?_
  obtain ⟨B,_,bs⟩ := radius (cut_compact 1)
  have cs := compact_of_out (dil_out bs hn)
  obtain ⟨f,_,hf⟩ := profile ht st (dil_smooth hc n) cs
  exact le_trans (by unfold size; positivity)
    (e n hn 0 (by rw [norm_zero]; linarith) f hf).1

/-- At zero volume density the cutoff and its shift obey the two surface estimates. -/
theorem normNode_of : LatticeNode → NormNode := by
  intro L V _ _ o T W R J D hj hd hz Ω hΩ t ht st it b hb sb
  obtain ⟨C,e⟩ := scale_result L W R hj hd hΩ ht st it hb sb
  refine ⟨C, fun r hr a ha h h' hf hf' => ?_⟩
  have d (x : Space) : dil b r (space x) = b (fun i => x i.castSucc / r) := by
    unfold dil; congr 1; ext i
    change r⁻¹ * x i.castSucc = _
    rw [div_eq_inv_mul]
  have d' (x : Space) : dil b r (space x-a) = b (fun i => (x i.castSucc - a i) / r) := by
    unfold dil; congr 1; ext i
    change r⁻¹ * (x i.castSucc - a i) = _
    rw [div_eq_inv_mul]
  obtain ⟨e1,e2⟩ := e r hr a ha h (fun x => by rw [hf, d, Complex.ofReal_mul])
  have e3 := e2 (h'-h) (fun x => by
    rw [sub_apply, hf', hf, diff, d', d, mul_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul])
  simpa [hz] using And.intro e1 e3

end TargetReconstruction.Flux

