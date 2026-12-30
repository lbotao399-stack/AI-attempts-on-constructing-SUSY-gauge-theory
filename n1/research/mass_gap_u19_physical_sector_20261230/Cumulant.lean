import PhysicalSector.Reflection
import PhysicalSector.Profiles
import PhysicalSector.Ultraviolet

/-! The signed four-field test in almost every component, from ordinary
four-field and reflected eight-field estimates on the mixture alone. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap
open scoped Topology ComplexConjugate
namespace PhysicalSector
variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger}
    {v : Vacua} {σ : Label → Label}

theorem later_move {f : Fin 4 → Test} {a : E4} (hf : Later f) (ha : a 0 = 0)
    (y : Fin 4 → ℤ) : Later (moved f (offset a y)) := by
  have sp : spatial (offset a y) := by intro j; simp [offset, ha]
  refine ⟨moved_ordered hf.1 sp, fun j x hx => ?_⟩
  have h := hf.2 j _ (moved_support hx)
  simpa only [PiLp.sub_apply, sp j, sub_zero] using h

/-- Width n, time offset t, short-distance scale q. At fixed n and t
only mixed Schwinger values of length four and eight occur. -/
def MixedCluster (S : Schwinger) (σ : Label → Label) : Prop :=
  ∃ (V : ℕ → Fin 4 → Label) (f : ℕ → ℕ → ℕ → Fin 4 → Test) (a : ℕ → E4)
    (G : ℕ → (Fin 4 → ℤ) → ℂ),
    (∀ q j, V q j ∈ Label.dim 6) ∧ (∀ n t q, Later (f n t q)) ∧
    (∀ q, a q 0 = 0) ∧ ∀ y ∈ sites grid 0,
      (∀ n, let u := fun t q => moved (f n t q) (offset (a q) y)
            (∀ t, Tendsto (fun q => S 4 (V q) (u t q)) atTop (𝓝 (G n y))) ∧
            ∃ b : ℕ → ℝ, (∀ t, Tendsto (fun q =>
              (S 8 (reflected σ (V q)) (reflected adjoint (u t q))).re) atTop (𝓝 (b t))) ∧
              Tendsto b atTop (𝓝 (‖G n y‖^2))) ∧
      Tendsto (fun n => G n y) atTop (𝓝 ((wick y : ℂ) / (Real.pi : ℂ)^8))

theorem mixed_wick (h : MixedCluster S σ) : MixedWick S := by
  obtain ⟨V, f, a, G, hv, hf, ha, lim⟩ := h
  exact ⟨V, fun n => f n 0, a, G, hv, fun n q => (hf n 0 q).1, ha, fun y hy =>
    ⟨fun n => ((lim y hy).1 n).1 0, (lim y hy).2⟩⟩

def FourEstimate (v : Vacua) (S : Schwinger) (σ : Label → Label) : Prop :=
  ∀ (V : Fin 4 → Label) (f : Fin 4 → Test), Later f → ∀ c : ℂ,
    Integrable (fun l => ‖v.corr l V f - c‖^2) v.μ ∧
      (∫ l, ‖v.corr l V f - c‖^2 ∂v.μ) ≤
        (S 8 (reflected σ V) (reflected adjoint f)).re + ‖c‖^2 -
          2 * (S 4 V f * conj c).re

def signedValue : ℂ := (-10695463 / 63375000 : ℂ) / (Real.pi : ℂ)^8

theorem signed_eq :
    cube grid (fun z => (wick z : ℂ) / (Real.pi : ℂ)^8) 0 = signedValue := by
  rw [cube_rat, wick_value]
  norm_num [signedValue]

def Signed (v : Vacua) (S : Schwinger) : Prop :=
  ∃ (V : ℕ → Fin 4 → Label) (f : ℕ → Fin 4 → Test) (u : ℕ → Fin 7 → E4),
    (∀ i j, V i j ∈ Label.dim 6) ∧ (∀ i, Later (f i)) ∧ (∀ i j, u i j 0 = 0) ∧
    Tendsto (fun i => differences (shifts (u i)) (fun y => S 4 (V i) (moved (f i) y)) 0)
      atTop (𝓝 signedValue) ∧
    ∀ᵐ l ∂v.μ, Tendsto (fun i => component v l (V i) (f i) (u i)) atTop (𝓝 signedValue)

set_option maxHeartbeats 800000 in
theorem signed (est : FourEstimate v S σ) (h : MixedCluster S σ) : Signed v S := by
  classical
  obtain ⟨V, f, a, G, hV, hf, ha, lim⟩ := h
  let Y := (sites grid 0).toFinset
  let u (n t q) (y : Fin 4 → ℤ) := moved (f n t q) (offset (a q) y)
  let F (n t q) (y : ↥Y) (l : v.Λ) := v.corr l (V q) (u n t q y)
  let A (n t q) (y : ↥Y) := S 4 (V q) (u n t q y)
  have bound (n t q) (y : ↥Y) := est (V q) _ (later_move (hf n t q) (ha q) y.val) (G n y.val)
  have small n (y : ↥Y) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ t in atTop, ∀ᶠ q in atTop, (∫ l, ‖F n t q y l - G n y‖^2 ∂v.μ) < ε := by
    obtain ⟨h4, b, h8, hb⟩ := (lim y (List.mem_toFinset.mp y.property)).1 n
    filter_upwards [clustered h4 h8 hb he] with t ht
    exact ht.mono fun q hq => (bound n t q y).2.trans_lt hq
  let z (y : Fin 4 → ℤ) := (wick y : ℂ) / (Real.pi : ℂ)^8
  obtain ⟨r, t, q, _, _, _, avg, good⟩ := profiles F A (fun n y => G n y) (fun y => z y)
    (fun y => (lim y (List.mem_toFinset.mp y.property)).2)
    (fun n y => ((lim y (List.mem_toFinset.mp y.property)).1 n).1)
    (fun n t q y => (bound n t q y).1) small
  refine ⟨fun i => V (q i), fun i => f (r i) (t i) (q i), fun i _ => a (q i),
    fun i => hV _, fun i => hf _ _ _, fun i _ => ha _, ?_, ?_⟩
  · have m := cube_limit (l := grid) (y := 0)
      (f := fun i y => S 4 (V (q i)) (u (r i) (t i) (q i) y)) (g := z)
      (fun y hy => avg ⟨y, List.mem_toFinset.mpr hy⟩)
    rw [← signed_eq]
    exact m.congr fun _ => cube_grid _ _
  · filter_upwards [good] with l hl
    have m := cube_limit (l := grid) (y := 0)
      (f := fun i y => v.corr l (V (q i)) (u (r i) (t i) (q i) y)) (g := z)
      (fun y hy => hl ⟨y, List.mem_toFinset.mpr hy⟩)
    rw [← signed_eq]
    exact m.congr fun _ => cube_grid _ _

theorem cumulant (hv : IsLatticeLimit R v) (hw : ∀ᵐ l ∂v.μ, Wightman (v.T l))
    (h : Signed v S) : ∀ᵐ l ∂v.μ, ¬ GaussFour (v.T l) := by
  obtain ⟨V, f, u, hV, hf, hu, _, good⟩ := h
  filter_upwards [good, hw, hv.continues, hv.dim] with l conv w cont dim
  intro hg
  have z (i) : component v l (V i) (f i) (u i) = 0 := by
    have mem (j) : v.read l (V i j) ∈ (v.T l).dim 6 := by
      rw [dim]
      exact ⟨V i j, hV _ _, rfl⟩
    exact gaussian_euclidean w hg mem (cont _ _) (hf i).1 (hu i)
  exact wick_ne (signed_eq.trans
    (tendsto_nhds_unique conv (tendsto_const_nhds.congr fun i => (z i).symm)))

#print axioms PhysicalSector.later_move
#print axioms PhysicalSector.MixedCluster
#print axioms PhysicalSector.mixed_wick
#print axioms PhysicalSector.FourEstimate
#print axioms PhysicalSector.signedValue
#print axioms PhysicalSector.signed_eq
#print axioms PhysicalSector.Signed
#print axioms PhysicalSector.signed
#print axioms PhysicalSector.cumulant
end PhysicalSector
