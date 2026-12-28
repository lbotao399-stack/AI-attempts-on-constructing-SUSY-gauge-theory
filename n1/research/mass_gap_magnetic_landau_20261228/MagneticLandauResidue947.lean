import Mathlib

namespace XuGap.MagneticLandauResidue947
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Fourier mode indexed by residue r and interval n. The minus sign in n
matches the actual u_k(x+1)=u_{k-m}(x) magnetic transition convention. -/
def modeIndex (m : ℕ) (p : Fin m × ℤ) : ℤ := (p.1.val : ℤ) - (m:ℤ)*p.2

def modeEquiv (m : ℕ) (hm : 0 < m) : (Fin m × ℤ) ≃ ℤ where
  toFun := modeIndex m
  invFun k := (⟨(k % (m:ℤ)).toNat, by
    have h : 0 < (m:ℤ) := by exact_mod_cast hm
    have h0 := Int.emod_nonneg k h.ne'
    have h1 := Int.emod_lt_of_pos k h
    omega⟩, -(k/(m:ℤ)))
  left_inv p := by
    obtain ⟨r,n⟩ := p
    have h : 0 < (m:ℤ) := by exact_mod_cast hm
    have h0 : 0 ≤ (r.val:ℤ) := by positivity
    have h1 : (r.val:ℤ) < m := by exact_mod_cast r.isLt
    have hh := (Int.ediv_emod_unique
      (a := (r.val:ℤ)-(m:ℤ)*n) (b := (m:ℤ)) (r := (r.val:ℤ))
      (q := -n) h).mpr ⟨by ring,h0,h1⟩
    apply Prod.ext
    · apply Fin.ext
      change (((r.val:ℤ)-(m:ℤ)*n) % (m:ℤ)).toNat = r.val
      rw [hh.2]
      simp
    · change -(((r.val:ℤ)-(m:ℤ)*n)/(m:ℤ)) = n
      rw [hh.1,neg_neg]
  right_inv k := by
    have h : 0 < (m:ℤ) := by exact_mod_cast hm
    change ((k%(m:ℤ)).toNat:ℤ) - (m:ℤ)*(-(k/(m:ℤ))) = k
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k h.ne')]
    calc
      _ = k%(m:ℤ)+(m:ℤ)*(k/(m:ℤ)) := by ring
      _ = k := Int.emod_add_ediv k (m:ℤ)

/-- Unwrap one residue to the real line, with integer intervals
t=n+x, 0≤x<1. This is a measurable norm-density version of the actual
Fourier component u_k. -/
def unwrap (m : ℕ) (U : ℤ × ℝ → ℝ≥0∞) (r : Fin m) (t : ℝ) : ℝ≥0∞ :=
  U (modeIndex m (r,⌊t⌋),Int.fract t)

theorem measurable_unwrap (m : ℕ) (U : ℤ × ℝ → ℝ≥0∞)
    (hU : Measurable U) (r : Fin m) : Measurable (unwrap m U r) := by
  have hmode : Measurable (fun t : ℝ => modeIndex m (r,⌊t⌋)) := by
    change Measurable (fun t : ℝ => (r.val:ℤ)-(m:ℤ)*⌊t⌋)
    fun_prop
  exact hU.comp (hmode.prodMk measurable_fract)

theorem unwrap_on_interval (m : ℕ) (U : ℤ × ℝ → ℝ≥0∞)
    (r : Fin m) (n : ℤ) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    unwrap m U r (x+n) = U (modeIndex m (r,n),x) := by
  have he := Int.floor_eq_zero_iff.mpr hx
  have hfloor : ⌊x+(n:ℝ)⌋ = n := by rw [Int.floor_add_intCast,he,zero_add]
  unfold unwrap Int.fract
  rw [hfloor]
  congr 1
  congr 1
  ring

/-- Partition of the actual real line into integer half-open intervals gives
the exact nonnegative integral sum, with no omitted boundary. -/
theorem lintegral_integer_intervals (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' n : ℤ, ∫⁻ x in Ico (n:ℝ) (n+1), f x := by
  have hall : (⋃ n : ℤ, Ico (n:ℝ) (n+1)) = univ := by
    ext x
    simp only [mem_iUnion,mem_Ico,mem_univ,true_iff]
    constructor
    · intro _; trivial
    · intro _
      exact ⟨⌊x⌋,Int.floor_le x,Int.lt_floor_add_one x⟩
  have hdis : Pairwise (fun n k : ℤ => Disjoint
      (Ico (n:ℝ) (n+1)) (Ico (k:ℝ) (k+1))) := by
    intro n k hne
    rw [Set.disjoint_left]
    intro x hn hk
    exact hne ((Int.floor_eq_on_Ico n x hn).symm.trans (Int.floor_eq_on_Ico k x hk))
  rw [←setLIntegral_univ,←hall]
  exact lintegral_iUnion (fun _ => measurableSet_Ico) hdis f

/-- One interval is a translated unit interval, and unwrapping recovers its
original Fourier mode on that interval. -/
theorem unwrap_interval_integral (m : ℕ) (U : ℤ × ℝ → ℝ≥0∞)
    (hU : Measurable U) (r : Fin m) (n : ℤ) :
    (∫⁻ t in Ico (n:ℝ) (n+1), unwrap m U r t) =
      ∫⁻ x in Ico (0:ℝ) 1, U (modeIndex m (r,n),x) := by
  have hpre : (fun x : ℝ => x+(n:ℝ)) ⁻¹' Ico (n:ℝ) (n+1) = Ico (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (n:ℝ)).restrict_preimage
    (s := Ico (n:ℝ) (n+1)) measurableSet_Ico
  rw [hpre] at hp
  rw [←hp.lintegral_comp (measurable_unwrap m U hU r)]
  apply setLIntegral_congr_fun measurableSet_Ico
  exact ae_of_all _ (fun x hx => unwrap_on_interval m U r n x hx)

/-- Exact Fourier-residue unwrapping isometry for the nonnegative
L² densities, after the usual Fourier Parseval in the y coordinate.
No summability assumption is needed for ENNReal (it is equality even
when infinite). For the actual magnetic component substitute squared
norm of each Fourier coefficient as U. -/
theorem residue_norm_isometry (m : ℕ) (hm : 0 < m)
    (U : ℤ × ℝ → ℝ≥0∞) (hU : Measurable U) :
    (∑' r : Fin m, ∫⁻ t, unwrap m U r t) =
      ∑' k : ℤ, ∫⁻ x in Ico (0:ℝ) 1, U (k,x) := by
  simp_rw [lintegral_integer_intervals (unwrap m U _)] 
  simp_rw [unwrap_interval_integral m U hU]
  calc
    _ = ∑' p : Fin m × ℤ, ∫⁻ x in Ico (0:ℝ) 1, U (modeIndex m p,x) :=
      (ENNReal.tsum_prod' (f := fun p : Fin m × ℤ =>
        ∫⁻ x in Ico (0:ℝ) 1, U (modeIndex m p,x))).symm
    _ = _ := Equiv.tsum_eq (modeEquiv m hm) (fun k => ∫⁻ x in Ico (0:ℝ) 1, U (k,x))

/-- The magnetic cocycle on every integer translate identifies the
unwrapped value with the single residue function on the full real line.
This is also the smooth gluing identity when the Fourier coefficients
are smooth on the cover; hence no artificial jump at cell boundaries. -/
theorem magnetic_translate_value {β : Type*} (m r n : ℤ)
    (u : ℤ → ℝ → β)
    (h : ∀ k x, u k (x+1) = u (k-m) x) (t : ℝ) :
    u (r-m*n) (t-(n:ℝ)) = u r t := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro i hi
    calc
      _ = u ((r-m*(i:ℤ))-m) (t-(i:ℝ)-1) := by congr 1 <;> push_cast <;> ring
      _ = u (r-m*(i:ℤ)) ((t-(i:ℝ)-1)+1) := (h _ _).symm
      _ = u (r-m*(i:ℤ)) (t-(i:ℝ)) := by congr 1; ring
      _ = _ := hi
  · intro i hi
    calc
      _ = u ((r-m*(-(i:ℤ)))+m) ((t-(-(i:ℝ)))+1) := by
        congr 1 <;> push_cast <;> ring
      _ = u ((r-m*(-(i:ℤ)))+m-m) (t-(-(i:ℝ))) := h _ _
      _ = u (r-m*(-(i:ℤ))) (t-(-(i:ℝ))) := by congr 1; ring
      _ = _ := by simpa using hi

/-- Exact affine oscillator potential after residue unwrapping. The
positive flux m gives slope 2πm and center r/m (shifted coordinate
form below avoids division). -/
theorem unwrapped_potential (m : ℕ) (r : Fin m) (n : ℤ) (x : ℝ) :
    2*Real.pi*((m:ℝ)*x - (modeIndex m (r,n):ℝ)) =
      2*Real.pi*((m:ℝ)*(x+(n:ℝ))-(r.val:ℝ)) := by
  unfold modeIndex
  push_cast
  ring

end
end XuGap.MagneticLandauResidue947

#print axioms XuGap.MagneticLandauResidue947.measurable_unwrap
#print axioms XuGap.MagneticLandauResidue947.unwrap_on_interval
#print axioms XuGap.MagneticLandauResidue947.lintegral_integer_intervals
#print axioms XuGap.MagneticLandauResidue947.unwrap_interval_integral
#print axioms XuGap.MagneticLandauResidue947.residue_norm_isometry

#print axioms XuGap.MagneticLandauResidue947.magnetic_translate_value
#print axioms XuGap.MagneticLandauResidue947.unwrapped_potential
#print axioms XuGap.MagneticLandauResidue947.modeEquiv
