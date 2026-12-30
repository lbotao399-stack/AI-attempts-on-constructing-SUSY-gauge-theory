import Paper.Stencil
import Paper.Discard
import Paper.Step07

/-! # Local fluctuation operators for the centered block

Both the constraint and the Gaussian penalty use the same projection.
The operator is expressed on matter links, with the domain restricted
to the image of the small-plaquette fine backgrounds. -/
namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {N : ℕ+}

lemma overlap_bounds {r : ℝ} (hr : 0 < r) (lr : r < 1) (e : r^2=511/512)
    {S : Set (GaugeField N)} (h : ∀ U ∈ S, Regular U) (cut : Lattice N) :
    Localized S (overlap cut) (512*r⁻¹^2) r := by
  have step (m k : ℕ) (u : m ≤ 2*k+2) : (511/512:ℝ)^k ≤ r⁻¹^2*r^m := by
    rw [← e,← pow_mul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_of_le_one hr.le lr.le (by omega)
  constructor
  · intro U hu p q
    refine ((step02 cut U (h U hu)).2.2.2.2 p q).trans ?_
    rw [mul_assoc]
    gcongr
    · norm_num
    · exact step _ _ (by omega)
  · intro U hu V hv p q R a
    rcases Nat.eq_zero_or_pos R with z | z
    · subst z
      refine (norm_sub_le _ _).trans ((add_le_add (entry_near cut U (h U hu) p q)
        (entry_near cut V (h V hv) p q)).trans ?_)
      have := one_le_pow₀ (n:=2) ((one_le_inv₀ hr).mpr lr.le)
      rw [pow_zero,mul_one]
      linarith
    · refine (overlap_local cut U V (h U hu) (h V hv) p q ((R-1)/2)
        (fun y i d => a y i (d.trans (by omega)))).trans ?_
      rw [mul_assoc]
      gcongr
      exact step _ _ (by omega)

lemma projection_bounds {r : ℝ} (hr : 0 < r) (lr : r < 1) (S : Set (GaugeField (N*3))) :
    Localized S projection (2*3*r⁻¹^8) r ∧
    Localized S (fun W => 1-projection W) (2*4*r⁻¹^8) r := by
  have e := finite_range (S:=S) (K:=projection) (by norm_num : (0:ℝ) ≤ 3) hr lr 8
    (fun U _ p q => (stencil U p q).1)
    (fun U _ p q => (stencil U p q).2.1) (fun U _ V _ p q => (stencil U p q).2.2 V)
  have f := finite_range (S:=S) (K:=fun W => 1-projection W) (by norm_num : (0:ℝ) ≤ 4) hr lr 8
    (fun U _ p q => by
      rw [Matrix.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      have g := (stencil U p q).1
      rw [Matrix.one_apply]
      split <;> simp <;> linarith)
    (fun U _ p q h => by
      have k : p ≠ q := by intro a; subst q; rw [distance_self] at h; omega
      rw [Matrix.sub_apply,Matrix.one_apply_ne k,(stencil U p q).2.1 h,sub_zero])
    (fun U _ V _ p q h => by rw [Matrix.sub_apply,Matrix.sub_apply,(stencil U p q).2.2 V h])
  exact ⟨⟨e.1,e.2⟩,⟨f.1,f.2⟩⟩

def backgrounds (N : ℕ+) : Set (GaugeField (N*3*2)) :=
  {U | ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30}

/-- The constrained matrix acts by one on the copied output. -/
def discarded (cut : Lattice (N*3)) (W : GaugeField (N*3)) : FieldOp (N*3) :=
  (1-projection W)*overlap cut W*(1-projection W)+projection W

def penalized (cut : Lattice (N*3)) (W : GaugeField (N*3)) : FieldOp (N*3) :=
  overlap cut W+projection W

lemma fits (cut : Lattice (N*3)) (U : GaugeField (N*3*2)) :
    let Q := blockGluino U
    let D := overlap cut (fermionLinks U)
    let B := 1-Qᵀ*Q
    discarded cut (fermionLinks U)=B*D*B+Qᵀ*Q ∧ penalized cut (fermionLinks U)=D+Qᵀ*Q := by
  simp only [discarded,penalized,projection,average_links,and_self]

private lemma both_gaps (cut : Lattice (N*3)) (W : GaugeField (N*3))
    (hw : W ∈ fermionLinks '' backgrounds N) :
    HasGap (1/2^30) (discarded cut W) ∧ HasGap (1/2^30) (penalized cut W) := by
  obtain ⟨U,hU,rfl⟩ := hw
  rw [(fits cut U).1,(fits cut U).2]
  have g := penalty_gap cut U hU
  exact ⟨discard_gap _ _ _ (orthonormal U) (real U) rfl (by norm_num) g,g⟩

/-- A single rate and prefactor for both fluctuation matrices, their inverses
and the local determinant terms, uniform in the period and seam. -/
theorem controlled :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (N : ℕ+) (cut : Lattice (N*3)),
      Controlled (fermionLinks '' backgrounds N) (discarded cut) (1/2^30) C r ∧
      Controlled (fermionLinks '' backgrounds N) (penalized cut) (1/2^30) C r := by
  obtain ⟨r,hr,lr,er⟩ := half_rate
  let s := √r
  let t := √s
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have ls : s < 1 := by unfold s; rw [Real.sqrt_lt' one_pos]; linarith
  have es : s^2=r := Real.sq_sqrt hr.le
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have lt : t < 1 := by unfold t; rw [Real.sqrt_lt' one_pos]; linarith
  have et : t^2=s := Real.sq_sqrt hs.le
  have rs : r ≤ s := by nlinarith
  have st : s ≤ t := by nlinarith
  obtain ⟨M,m,wm⟩ := Localized.weight hs ls
  obtain ⟨L,l,wl⟩ := Localized.weight ht lt
  let a := 512*r⁻¹^2
  let b := 2*4*r⁻¹^8
  let p := 2*3*r⁻¹^8
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hp : 0 < p := by unfold p; positivity
  have gap : (0:ℝ)<1/2^30 := by norm_num
  obtain ⟨A,x,a0,x0,x1,X⟩ := controlled_of_gap (Fin 4 × Fin 3) gap
    (show 0 < 3*(3*b*a*M)*b*L+p by positivity) ht lt
  obtain ⟨D,y,d0,y0,y1,Y⟩ := controlled_of_gap (Fin 4 × Fin 3) gap (add_pos ha hp) hr lr
  refine ⟨max A D,max x y,lt_max_of_lt_left a0,lt_max_of_lt_left x0,max_lt x1 y1,fun N cut => ?_⟩
  let S := fermionLinks '' backgrounds N
  have reg : ∀ W ∈ S, Regular W := by
    rintro W ⟨U,hU,rfl⟩
    exact regular U hU
  have f := overlap_bounds hr lr er reg cut
  obtain ⟨u,v⟩ := projection_bounds hr lr S
  have m1 := Localized.mul hs ls es hb.le ha.le (wm _) v f
  have m2 := Localized.mul ht lt et (by positivity) hb.le (wl _) m1 (v.slower hb.le hr.le rs)
  have i := m2.add (u.slower hp.le hr.le (rs.trans st))
  have j := f.add u
  have g := X _ S (discarded cut) (fun W h => (both_gaps cut W h).1) i.entries i.change
  have h := Y _ S (penalized cut) (fun W h => (both_gaps cut W h).2) j.entries j.change
  exact ⟨g.mono (Set.Subset.refl _) le_rfl (le_max_left _ _) a0.le x0.le (le_max_left _ _),
    h.mono (Set.Subset.refl _) le_rfl (le_max_right _ _) d0.le y0.le (le_max_right _ _)⟩

end
end Paper.Center
