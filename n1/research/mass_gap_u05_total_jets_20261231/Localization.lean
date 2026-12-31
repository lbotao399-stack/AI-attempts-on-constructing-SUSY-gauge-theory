import TotalJets.Translation
import TotalJets.Covariant
import TotalJets.Derivatives
import GoT.Compat

/-! # Compactly supported scalar probes of the full quotient -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {a : Fin 3}
variable {w : R4 → Fin 3 → ℂ}

/-! Two smooth inputs that agree near a point have the same jets there. -/

variable {w' z z' : R4 → Fin 3 → ℂ}


theorem partial_local (μ : Fin 4) (h : w =ᶠ[𝓝 x] w') :
    partialD μ w =ᶠ[𝓝 x] partialD μ w' := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun T : R4 →L[ℝ] (Fin 3 → ℂ) => T (Pi.single μ 1)) hy

theorem cross_local (h : w =ᶠ[𝓝 x] w') (g : z =ᶠ[𝓝 x] z') :
    (fun y => cross (w y) (z y)) =ᶠ[𝓝 x] fun y => cross (w' y) (z' y) := by
  filter_upwards [h,g] with y e d
  exact congrArg₂ cross e d

theorem curvature_local {Ψ : Smooth} (h : ∀ μ, Φ.pot μ =ᶠ[𝓝 x] Ψ.pot μ) (ρ σ : Fin 4) :
    Φ.curvature ρ σ =ᶠ[𝓝 x] Ψ.curvature ρ σ :=
  ((partial_local ρ (h σ)).sub (partial_local σ (h ρ))).add (cross_local (h ρ) (h σ))

theorem covs_local {Ψ : Smooth} (h : ∀ μ, Φ.pot μ =ᶠ[𝓝 x] Ψ.pot μ)
    (g : w =ᶠ[𝓝 x] w') (ds : List (Fin 4)) :
    Φ.covs ds w =ᶠ[𝓝 x] Ψ.covs ds w' := by
  induction ds with
  | nil => exact g
  | cons μ ds ih => exact (partial_local μ ih).add (cross_local (h μ) ih)

/-! Cut a smooth field off near a second point without altering any germ at the first. -/

variable {V W W' : Label}

variable {r : R4 → ℝ}


def trim (Φ : Smooth) (r : R4 → ℝ) (s : ContDiff ℝ ∞ r) : Smooth where
  A μ y := r y • Φ.A μ y
  A_smooth μ := s.smul (Φ.A_smooth μ)
  size := Φ.size
  ψ k α y := r y • Φ.ψ k α y
  ψ_smooth k α := s.smul (Φ.ψ_smooth k α)

theorem trim_pot (Φ : Smooth) (s : ContDiff ℝ ∞ r) (μ : Fin 4) (y : R4) :
    (trim Φ r s).pot μ y = (r y : ℂ) • Φ.pot μ y := by
  funext a
  simp [Smooth.pot, trim]

theorem trim_same (Φ : Smooth) (s : ContDiff ℝ ∞ r) (h : r =ᶠ[𝓝 x] fun _ => 1) :
    ∀ P : Raw, atPoint (trim Φ r s) x P = atPoint Φ x P := by
  suffices e : atPoint (trim Φ r s) x = atPoint Φ x by exact DFunLike.congr_fun e
  have p (μ) : (trim Φ r s).pot μ =ᶠ[𝓝 x] Φ.pot μ := by
    filter_upwards [h] with y hy
    rw [trim_pot, hy, Complex.ofReal_one, one_smul]
  have g (k : Fin Φ.size) (α) : (trim Φ r s).ψ k α =ᶠ[𝓝 x] Φ.ψ k α := by
    filter_upwards [h] with y hy
    exact show r y • Φ.ψ k α y = Φ.ψ k α y by rw [hy, one_smul]
  apply FreeAlgebra.hom_ext
  funext u
  simp only [Function.comp_apply, atPoint_letter]
  obtain ⟨_ | _, a⟩ := u
  · rename_i ds ρ σ
    simp only [atLetter, (covs_local p (curvature_local p ρ σ) ds).eq_of_nhds]
  rename_i ds α
  simp only [atLetter]
  apply congrArg
  funext k
  rw [(covs_local p (g k α) ds).eq_of_nhds]

theorem trim_germ (Φ : Smooth) (s : ContDiff ℝ ∞ r) (h : r =ᶠ[𝓝 x] fun _ => 1)
    (V : Label) : germ (trim Φ r s) x V = germ Φ x V := by
  obtain ⟨P,e⟩ := exists_raw V
  rw [germ_rep _ _ e, germ_rep _ _ e, trim_same Φ s h]

/-! Every label vanishes on a germ of the zero configuration. -/

variable {V W W' : Label}

variable {r : R4 → ℝ}


theorem partial_zero (μ : Fin 4) (h : w =ᶠ[𝓝 x] fun _ => 0) :
    partialD μ w =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [partial_local μ h] with y e
  rw [e]
  simp [partialD]

theorem covs_zero (Φ : Smooth) (ds : List (Fin 4)) (h : w =ᶠ[𝓝 x] fun _ => 0) :
    Φ.covs ds w =ᶠ[𝓝 x] fun _ => 0 := by
  induction ds with
  | nil => exact h
  | cons μ ds ih =>
    filter_upwards [partial_zero μ ih, ih] with y e d
    change partialD μ (Φ.covs ds w) y + cross _ (Φ.covs ds w y) = 0
    rw [e,d]
    ext a
    fin_cases a <;> simp [cross]

theorem curvature_zero (h : ∀ μ, Φ.pot μ =ᶠ[𝓝 x] fun _ => 0) (ρ σ : Fin 4) :
    Φ.curvature ρ σ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [partial_zero ρ (h σ), partial_zero σ (h ρ), h ρ, h σ] with y e d p g
  rw [Smooth.curvature, e, d, p, g]
  ext a
  fin_cases a <;> simp [cross]

theorem trim_empty (Φ : Smooth) (s : ContDiff ℝ ∞ r) (h : r =ᶠ[𝓝 x] fun _ => 0)
    (u : Factor) : atLetter (trim Φ r s) x u = 0 := by
  have p (μ) : (trim Φ r s).pot μ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    rw [trim_pot, hy, Complex.ofReal_zero, zero_smul]
  have g (k α) : (trim Φ r s).ψ k α =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    exact show r y • Φ.ψ k α y = 0 by rw [hy, zero_smul]
  obtain ⟨_ | _, a⟩ := u
  · rename_i ds ρ σ
    simp only [atLetter, (covs_zero _ ds (curvature_zero p ρ σ)).eq_of_nhds,
      Pi.zero_apply, map_zero]
  rename_i ds α
  have e : (fun k => (trim Φ r s).covs ds ((trim Φ r s).ψ k α) x a) = 0 := by
    funext k
    rw [(covs_zero _ ds (g k α)).eq_of_nhds]
    rfl
  simp only [atLetter, e, map_zero]

theorem trim_zero (Φ : Smooth) (s : ContDiff ℝ ∞ r) (h : r =ᶠ[𝓝 x] fun _ => 0)
    (V : Label) : germ (trim Φ r s) x V = 0 := by
  obtain ⟨n,P,hP,rfl⟩ := label_rep V
  rw [germ_rep _ _ (P := P) rfl]
  have a := hP.1
  clear hP
  induction a using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨_ | ⟨l, ls⟩, hn, -, rfl⟩ := a
    · exact (hn rfl).elim
    rw [word_cons, map_mul, atPoint_letter, trim_empty Φ s h, zero_mul]
  | zero => rw [map_zero]
  | add _ _ _ _ e d => rw [map_add, e, d, add_zero]
  | smul c _ _ e => rw [map_smul, e, smul_zero]

/-! Smooth compactly supported observations separating the polynomial labels. -/

variable {V W W' : Label}

open GoT
open scoped SchwartzMap InnerProductSpace GoT.FourierTransform GoT.LineDeriv


def chart : E4 ≃L[ℝ] R4 := EuclideanSpace.equiv (Fin 4) ℝ

def bump : ContDiffBump (0 : R4) := ⟨1, 2, by norm_num, by norm_num⟩

def cutoff (Φ : Smooth) : Smooth := trim Φ bump bump.contDiff

variable (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size))

def view (V : Label) (x : R4) : ℂ := L (germ (cutoff Φ) x V)

theorem view_smooth (V : Label) : ContDiff ℝ ∞ (view Φ L V) :=
  ((deriv_germ 0 V (cutoff Φ) 0).scalar L).1

theorem view_compact (V : Label) : HasCompactSupport (view Φ L V) := by
  refine HasCompactSupport.intro (K := tsupport ⇑bump) bump.hasCompactSupport (fun x hx => ?_)
  have e := trim_zero Φ (r := ⇑bump) bump.contDiff
    (not_mem_tsupport_iff_eventuallyEq.mp hx) V
  exact (congrArg L e).trans (map_zero L)

def observe : Label →ₗ[ℂ] Test where
  toFun V := ((view_compact Φ L V).comp_homeomorph chart.toHomeomorph).toSchwartzMap
    ((view_smooth Φ L V).comp chart.contDiff)
  map_add' U V := by
    ext y
    change view Φ L (U+V) (chart y) = view Φ L U (chart y) + view Φ L V (chart y)
    simp [view]
  map_smul' c V := by
    ext y
    change view Φ L (c • V) (chart y) = c • view Φ L V (chart y)
    simp [view]

theorem observe_apply (V : Label) (y : E4) :
    observe Φ L V y = view Φ L V (chart y) := rfl

theorem observe_origin (V : Label) : observe Φ L V 0 = L (germ Φ 0 V) := by
  rw [observe_apply, map_zero]
  exact congrArg L (trim_germ Φ bump.contDiff bump.eventuallyEq_one V)

theorem separating (h : ∀ (Φ : Smooth) (L : Module.Dual ℂ (Grassmann Φ.size)), observe Φ L V = 0) :
    V = 0 := by
  apply germ_zero
  intro Ψ
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [← observe_origin, h]
  rfl

#print axioms TotalJets.partial_local
#print axioms TotalJets.cross_local
#print axioms TotalJets.curvature_local
#print axioms TotalJets.covs_local
#print axioms TotalJets.trim
#print axioms TotalJets.trim_pot
#print axioms TotalJets.trim_same
#print axioms TotalJets.trim_germ
#print axioms TotalJets.partial_zero
#print axioms TotalJets.covs_zero
#print axioms TotalJets.curvature_zero
#print axioms TotalJets.trim_empty
#print axioms TotalJets.trim_zero
#print axioms TotalJets.chart
#print axioms TotalJets.bump
#print axioms TotalJets.cutoff
#print axioms TotalJets.view
#print axioms TotalJets.view_smooth
#print axioms TotalJets.view_compact
#print axioms TotalJets.observe
#print axioms TotalJets.observe_apply
#print axioms TotalJets.observe_origin
#print axioms TotalJets.separating

end TotalJets
end
