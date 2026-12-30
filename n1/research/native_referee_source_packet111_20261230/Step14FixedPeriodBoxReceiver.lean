import Paper.Target
namespace Paper.FixedPeriod
open Set Matrix
open scoped Topology SchwartzMap ContDiff BigOperators
noncomputable section

/-- Exact one-position joint profile carrier used by the physical source. -/
abbrev Profile := 𝓢(Fin 1 → Paper.Space, ℂ)
abbrev Point := Fin 1 → Paper.Space

def jet (m : ℕ) : Seminorm ℂ Profile :=
  (Finset.range (m+1)).sup (SchwartzMap.seminorm ℂ 0)

def translate (v : Paper.Space) : Profile →L[ℂ] Profile :=
  SchwartzMap.compSubConstCLM ℂ (fun _ : Fin 1 => v)

theorem jet_deriv_le (m n : ℕ) (hn : n ≤ m) (f : Profile) (x : Point) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ jet m f :=
  (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n x).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem jet_translate_le (m : ℕ) (v : Paper.Space) (f : Profile) :
    jet m (translate v f) ≤ jet m f := by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro n hn
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (apply_nonneg _ _)
  intro x
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ n (fun z : Point => f (z-(fun _ => v))) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact jet_deriv_le m n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) f _

/-- Integer lattice of periods in the actual four-coordinate physical space. -/
def periodShift (d : ℝ) (n : Fin 4 → ℤ) : Paper.Space :=
  WithLp.toLp 2 (fun μ => d*(n μ : ℝ))

def recenterIndex (d : ℝ) (v : Paper.Space) : Fin 4 → ℤ :=
  fun μ => ⌊v μ/d⌋

theorem recentered_coord (d : ℝ) (hd : 0<d) (v : Paper.Space) (μ : Fin 4) :
    0 ≤ v μ-periodShift d (recenterIndex d v) μ ∧
      v μ-periodShift d (recenterIndex d v) μ < d := by
  change 0 ≤ v μ-d*((⌊v μ/d⌋ : ℤ):ℝ) ∧ v μ-d*((⌊v μ/d⌋ : ℤ):ℝ)<d
  have h₀ := (le_div_iff₀ hd).mp (Int.floor_le (v μ/d))
  have h₁ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (v μ/d))
  constructor <;> nlinarith

/-- One compact common support box after independent integer recentering.
It depends on the physical period d, NEVER on the original box centers. -/
def commonBox (d : ℝ) : Set Point :=
  (fun z : Fin 4→ℝ => fun _ : Fin 1 => WithLp.toLp 2 z) ''
    Set.pi Set.univ (fun _ : Fin 4 => Icc (-8:ℝ) (d+8))

theorem commonBox_compact (d : ℝ) : IsCompact (commonBox d) := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Icc (-8:ℝ) (d+8))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hc.image (continuous_pi fun _ => PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))

/-- An independently shifted side-16 box is brought into the COMMON compact
set by its own full-period shift. No support size or separation restriction
on the original center. -/
theorem recenter_support (d : ℝ) (hd : 0<d) (v : Paper.Space) (f : Profile)
    (hf : ∀x∈tsupport f,∀ μ,|x 0 μ-v μ|≤8) :
    tsupport (translate (-periodShift d (recenterIndex d v)) f) ⊆ commonBox d := by
  intro x hx
  let p := periodShift d (recenterIndex d v)
  have hpre : x-(fun _ : Fin 1 => -p) ∈ tsupport f :=
    tsupport_comp_subset_preimage (g := (f : Point→ℂ))
      (f := fun z : Point => z-(fun _ => -p)) (continuous_id.sub continuous_const) hx
  refine ⟨fun μ=>x 0 μ,?_ ,?_⟩
  · intro μ hm
    have hbox := abs_le.mp (hf _ hpre μ)
    have hcenter := recentered_coord d hd v μ
    change -8 ≤ x 0 μ-(-p μ)-v μ ∧ x 0 μ-(-p μ)-v μ≤8 at hbox
    change 0≤v μ-p μ ∧ v μ-p μ<d at hcenter
    exact ⟨by linarith [hbox.1,hcenter.1],by linarith [hbox.2,hcenter.2]⟩
  · funext j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl

/-- Actual fixed-period source coefficient on a given ordered array of
physical Paper.Field labels.  The independently periodic/antiperiodic lift
gives equality of its norm under each position's own integer-period shift.
The modulus-one phase may be negative for odd fields. -/
def PeriodicNorm {k : ℕ} (d : ℝ) (F : (Fin k→Profile)→ℂ) : Prop :=
  ∀ (n : Fin k→Fin 4→ℤ) (f : Fin k→Profile),
    ‖F (fun j => translate (-periodShift d (n j)) (f j))‖=‖F f‖

/-- At a FIXED physical period, an actual compact local product bound is
enough for the uniform translated-box hypothesis of the Fourier receiver.
The constant may depend on d; no uniform volume estimate is inferred. -/
theorem fixed_period_uniform_box {k : ℕ} (d : ℝ) (hd : 0<d)
    (F : (Fin k→Profile)→ℂ) (hp : PeriodicNorm d F)
    (m : ℕ) (C : ℝ) (hC : 0≤C)
    (hlocal : ∀ (f : Fin k→Profile), (∀j,tsupport (f j)⊆commonBox d) →
      ‖F f‖≤C*∏ j,jet m (f j)) :
    ∀ (v : Fin k→Paper.Space) (f : Fin k→Profile),
      (∀j x,x∈tsupport (f j) → ∀ μ,|x 0 μ-v j μ|≤8) →
      ‖F f‖≤C*∏j,jet m (f j) := by
  intro v f hf
  let n := fun j => recenterIndex d (v j)
  rw [← hp n f]
  apply (hlocal _ ?_).trans
  · apply mul_le_mul_of_nonneg_left _ hC
    exact Finset.prod_le_prod (fun _ _ => apply_nonneg _ _)
      (fun j _=>jet_translate_le m (-periodShift d (n j)) (f j))
  · intro j
    exact recenter_support d hd (v j) (f j) (hf j)

/-- Actual tagged product receiver, same shape as the previous translated-box
condition after identifying the literal ordered label list. All ordered
Paper.Field arrays use their own finite derivative order and constant. -/
abbrev SourceFamily := (k : ℕ) → (Fin k→Paper.Field) → (Fin k→Profile) → ℂ

theorem fixed_period_source_uniform_boxes (d : ℝ) (hd : 0<d) (F : SourceFamily)
    (hp : ∀ k a,PeriodicNorm d (F k a))
    (hl : ∀ (k : ℕ) (a : Fin k→Paper.Field) (K : Set Point),
      IsCompact K → ∃m : ℕ, ∃C : ℝ, 0≤C ∧ ∀ f : Fin k→Profile,
        (∀j,tsupport (f j)⊆K) → ‖F k a f‖≤C*∏j,jet m (f j)) :
    ∀ (k : ℕ) (a : Fin k→Paper.Field), ∃m : ℕ, ∃ C : ℝ,0≤C ∧
      ∀ (v : Fin k→Paper.Space) (f : Fin k→Profile),
        (∀j x,x∈tsupport (f j) → ∀μ,|x 0 μ-v j μ|≤8) →
        ‖F k a f‖≤C*∏j,jet m (f j) := by
  intro k a
  obtain ⟨m,C,hC,h⟩ := hl k a (commonBox d) (commonBox_compact d)
  exact ⟨m,C,hC,fixed_period_uniform_box d hd (F k a) (hp k a) m C hC h⟩

#print axioms jet_translate_le
#print axioms recentered_coord
#print axioms commonBox_compact
#print axioms recenter_support
#print axioms fixed_period_uniform_box
#print axioms fixed_period_source_uniform_boxes
end
end Paper.FixedPeriod
