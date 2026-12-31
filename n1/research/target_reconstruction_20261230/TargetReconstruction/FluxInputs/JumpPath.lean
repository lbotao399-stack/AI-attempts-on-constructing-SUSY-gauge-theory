import TargetReconstruction.FluxInputs.JumpGeometry
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

def base (p : P k) (j : Fin k) : Space :=
  WithLp.toLp 2 fun μ => if μ = 3 then -(p j 3).im else (p j μ).re

def drift (p : P k) (j : Fin k) : Space :=
  WithLp.toLp 2 fun μ => if μ = 3 then (p j 3).re else (p j μ).im

def along (p : P k) (z : ℂ) := euclidean (base p) + z • euclidean (drift p)

def arc := (fun a : ℝ => (a:ℂ)*I) '' Icc 0 1

def curve (p : P k) (s t : ℝ) (z : ℂ) : Q k := (along p z, t + z*s)

/-- Real parameters on the line correspond to Euclidean configurations. -/
@[simp] theorem along_real (p : P k) (a : ℝ) :
    along p a = euclidean (base p + a • drift p) := by
  funext j μ
  by_cases h : μ = 3
  · subst h; simp [along, euclidean]; ring
  · simp [along, euclidean, h]

/-- The parameter I recovers the original configuration. -/
@[simp] theorem along_I (p : P k) : along p I = p := by
  funext j μ
  by_cases h : μ = 3
  · subst h; apply Complex.ext <;> simp [along, euclidean, base, drift]
  · apply Complex.ext <;> simp [along, euclidean, base, drift, h]

/-- Evaluation along the line depends continuously on the data and parameter. -/
@[fun_prop] theorem along_cont :
    Continuous fun w : P k × ℂ => along w.1 w.2 := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro μ
  by_cases h : μ = 3 <;> simp [along, euclidean, base, drift, h] <;> fun_prop

/-- The combined configuration and insertion time vary holomorphically. -/
@[fun_prop] theorem curve_diff (p : P k) (s t : ℝ) : Differentiable ℂ (curve p s t) := by
  unfold curve along; fun_prop

/-- The imaginary segment is compact. -/
theorem arc_compact : IsCompact arc :=
  isCompact_Icc.image (by fun_prop)

/-- Zero belongs to the segment. -/
theorem arc_zero : (0:ℂ) ∈ arc := ⟨0,left_mem_Icc.mpr zero_le_one,by simp⟩
/-- The segment ends at I. -/
theorem arc_I : I ∈ arc := ⟨1,right_mem_Icc.mpr zero_le_one,by simp⟩

variable {p : P k} {i : Fin k} {y : Space}

/-- The segment stays in the tube by convexity. -/
theorem along_tube (hp : p ∈ tube k) {z : ℂ} (hz : z ∈ arc) : along p z ∈ tube k := by
  obtain ⟨a,ha,rfl⟩ := hz
  have h : euclidean (base p) ∈ tube k := by
    apply Deriv.euclidean_tube
    intro i j hij
    have := (hp i j hij).1
    simp only [sub_im] at this
    simp [base]; linarith
  have eq : along p (a*I) = (1-a) • euclidean (base p) + a • along p I := by
    funext j μ
    simp [along, real_smul]; ring
  rw [eq, along_I]
  exact Wick.convex_tube h hp (sub_nonneg.mpr ha.2) ha.1 (by ring)

/-- The distinguished spatial coordinates stay fixed throughout the complex line. -/
theorem along_flat (hi : p i = fun μ => (y μ : ℂ)) (s t : ℝ) (z : ℂ) :
    Flat i (curve p s t z) := by
  intro a
  have ne : a.castSucc ≠ 3 := Fin.castSucc_ne_last a
  simp [curve, along, euclidean, base, drift, hi, ne]

/-- The gap along the segment depends affinely on the real part of the parameter. -/
@[simp] theorem curve_gap (hi : p i = fun μ => (y μ : ℂ)) (s t : ℝ) (z : ℂ) :
    gap i (curve p s t z) = t + z.re * (s - y 3) := by
  simp [gap, curve, along, euclidean, base, drift, hi]; ring

def mk (t : ℝ) (ξ : X) : Space := WithLp.toLp 2 (Fin.snoc (α:=fun _ => ℝ) ξ t)
/-- The last coordinate is the specified time. -/
@[simp] theorem mk_time (t : ℝ) (ξ : X) : mk t ξ 3 = t :=
  Fin.snoc_last (n:=3) (α:=fun _ => ℝ) t ξ
/-- The first three coordinates are the specified spatial ones. -/
@[simp] theorem mk_space (t : ℝ) (ξ : X) (a : Fin 3) : mk t ξ a.castSucc = ξ a := by
  simp [mk]

/-- The distinguished point stays real along the segment. -/
theorem along_at (hi : p i = fun μ => (y μ : ℂ)) (a : ℝ) :
    along p (a*I) i = fun μ => ((mk (a*y 3) (fun j => y j.castSucc) μ : ℝ) : ℂ) := by
  funext μ
  induction μ using Fin.lastCases with
  | last =>
    simp [show Fin.last 3 = 3 from rfl, along, euclidean, base, drift, hi, ← mul_assoc]
    ring_nf
    simp [I_sq]
  | cast j =>
    have ne : j.castSucc ≠ 3 := Fin.castSucc_ne_last j
    simp [along, euclidean, base, drift, hi, ne]

/-- At the centre of the strip all inequalities with the other fields are strict. -/
theorem room_zero (hp : p ∈ tube k) (hi : p i = fun μ => (y μ : ℂ)) (s : ℝ)
    {z : ℂ} (hz : z ∈ arc) : Room i (curve p s 0 z) := by
  have ht := along_tube hp hz
  obtain ⟨a,_,rfl⟩ := hz
  have eq (μ : Fin 4) : (ev 0 (curve p s 0 (a*I)).2 μ).im = (along p (a*I) i μ).im := by
    rw [along_at hi]
    induction μ using Fin.lastCases with
    | last => simp [show Fin.last 3 = 3 from rfl, curve]
    | cast => simp
  refine ⟨ht, fun n hn => ?_, fun n hn => ?_⟩
  · simp only [before, sub_im, eq]
    simpa only [sub_im, curve] using Wick.mem_tube.mp ht n i hn
  · simp only [before, sub_im, eq]
    simpa only [sub_im, curve] using Wick.mem_tube.mp ht i n hn

/-- Compactness gives a single thickness for the full family of segments. -/
theorem thickness {K : Set (P k)} (hK : IsCompact K) (ht : K ⊆ tube k)
    (hi : ∀ p ∈ K, ∃ y : Space, p i = fun μ => (y μ : ℂ)) (τ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∀ t : ℝ, |t| < d →
      ∀ z ∈ arc, Room i (curve p s t z) := by
  let f : ℝ × P k × ℝ × ℂ → Q k := fun w => curve w.2.1 w.2.2.1 w.1 w.2.2.2
  have c : Continuous f :=
    (along_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd)).prodMk (by fun_prop)
  obtain ⟨U,B,ho,_,hu,hb,h⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
    (hK.prod (isCompact_Icc.prod arc_compact)) ((room_open i).preimage c)
    (show {(0:ℝ)} ×ˢ K ×ˢ Icc (-τ) τ ×ˢ arc ⊆ _ by
      rintro ⟨t,p,s,z⟩ ⟨(rfl : t = 0),hp,_,hz⟩
      obtain ⟨y,hy⟩ := hi p hp
      exact room_zero (ht hp) hy s hz)
  obtain ⟨d,hd,hU⟩ := Metric.isOpen_iff.mp ho 0 (hu rfl)
  exact ⟨d,hd,fun p hp s hs t ht z hz =>
    @h (t,p,s,z) ⟨hU (by simpa [Real.dist_eq] using ht),hb ⟨hp,hs,hz⟩⟩⟩


def sp (x : Space) : X := fun a => x a.castSucc

/-- The spatial projection recovers the input triple. -/
@[simp] theorem sp_mk (t : ℝ) (ξ : X) : sp (mk t ξ) = ξ := by
  ext; simp [sp]

/-- The squared norm splits into space and time contributions. -/
theorem norm_sp (x : Space) :
    ‖x‖ ^ 2 = (∑ j, sp x j ^ 2) + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [sp, Real.norm_eq_abs, sq_abs]

/-- Outside the cutoff ball, every current insertion on the real segment is spacelike. -/
theorem spacelike {s τ ρ r a : ℝ} {ξ : X}
    (hh : τ + 2 * ρ < r) (hy : ‖y‖ ≤ ρ) (hs : |s| ≤ τ) (ha : a ∈ Icc 0 1)
    (hout : r ^ 2 ≤ ∑ j, ξ j ^ 2) :
    lorentzForm (mk (a*s) ξ - mk (a*y 3) (sp y))
      (mk (a*s) ξ - mk (a*y 3) (sp y)) < 0 := by
  have ny : ‖mk 0 (sp y)‖ ≤ ρ := by
    apply le_trans _ hy
    apply le_of_sq_le_sq _ (norm_nonneg y)
    rw [norm_sp, norm_sp y, mk_time, sp_mk]; nlinarith
  have nx : r ≤ ‖mk 0 ξ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sp, mk_time, sp_mk]; simpa
  have hd : τ + ρ < ‖mk 0 ξ - mk 0 (sp y)‖ :=
    by linarith [norm_sub_norm_le (mk 0 ξ) (mk 0 (sp y))]
  have h3 : |y 3| ≤ ρ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y 3 : |y 3| ≤ ‖y‖).trans hy
  have hs' : |a*s - a*y 3| ≤ τ + ρ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans
      ((abs_sub _ _).trans (add_le_add hs h3))
  have lt := (sq_lt_sq' (by linarith [abs_le.mp hs' |>.1]) (by linarith [abs_le.mp hs' |>.2]) :
    (a*s - a*y 3)^2 < ‖mk 0 ξ - mk 0 (sp y)‖^2)
  rw [norm_sp] at lt
  simp only [sp, PiLp.sub_apply, mk_space, mk_time, Fin.sum_univ_three] at lt
  rw [Wick.form_eq]
  simp only [Pi.sub_apply, mk_time, show (0:Fin 4) = (0:Fin 3).castSucc from rfl,
    show (1:Fin 4) = (1:Fin 3).castSucc from rfl, show (2:Fin 4) = (2:Fin 3).castSucc from rfl,
    mk_space, sp]
  linarith


end TargetReconstruction.Flux.Jump
end
