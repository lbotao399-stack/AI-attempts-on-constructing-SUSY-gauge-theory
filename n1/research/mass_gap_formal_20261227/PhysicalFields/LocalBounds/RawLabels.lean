import LocalBounds.SiteDiamond
import LocalBounds.BandLaw

/-!
# Finite linear combinations of genuine point labels

The weight relation is imposed on the original sum of point forms.
No individual basis element needs to be a boost eigenvector.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

local notation "OpH" => H →L[ℂ] H
variable {R M N : ℝ} {d d' : ℕ} {P Q : ℕ → Ops D} {A B : Ops D}


variable {k : ℕ} {l : Fin k → Λ} {z : Fin k → ℂ} {X : ℝ → H →L[ℂ] H}

def Compose.labelBlock (F : PointFamily m Λ) (l : Fin k → Λ) (z : Fin k → ℂ) (e : ℝ) : OpH :=
  ∑ i, z i • (F.point (l i)).block e

def Compose.labelForm (F : PointFamily m Λ) (l : Fin k → Λ) (z : Fin k → ℂ) (u v : D) : ℂ :=
  ∑ i, z i * (F.point (l i)).form u v

theorem Compose.label_band (F : PointFamily m Λ) (l : Fin k → Λ) (z : Fin k → ℂ)
    (he : 0 < e) {u v : D} (hu : s.P e u = (u:H)) (hv : s.P e v = (v:H)) :
    ⟪(u:H),labelBlock F l z e v⟫_ℂ = labelForm F l z u v := by
  simp only [labelBlock,labelForm,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    inner_sum,inner_smul_right,Point.matrix _ he,
    show s.cut.core he.le u = u from Subtype.ext hu,show s.cut.core he.le v = v from Subtype.ext hv]

def Compose.labelWeight (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ) (n : Spatial)
    (j : ℝ) (l : Fin k → Λ) (z : Fin k → ℂ) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ u v x y : D, T (spinBoost n e) u = (x:H) →
    T (spinBoost n e) v = (y:H) →
    labelForm F l z u v = packetWeight j e * labelForm F l z x y

theorem Compose.label_law (h : labelWeight T F n j l z) :
    bandLaw s T n j (labelBlock F l z) := by
  intro e he u v x y hx hy f hf hu hv hx' hy'
  rw [label_band F l z hf hu hv,label_band F l z hf hx' hy']
  exact h e he u v x y hx hy

theorem Compose.label_sum (p : UniformGradient.Probe L) (l : Fin k → Λ) (z : Fin k → ℂ)
    (h : ∀ i, F.parity (l i) = false) (S : Finset (Fin k)) :
    ∃ (W : ℕ → Ops D) (K : ℝ) (d : ℕ),
      (∀ i, cutGrowth s (W i) K d) ∧
      (∀ i, LinePoly F g pos (diamond 0 2) false (W i)) ∧
      ∀ e, 0 < e → Tendsto (fun i => cutAt s e (W i)) atTop
        (𝓝 (∑ i ∈ S, z i • (F.point (l i)).block e)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,0,0,fun _ => ⟨le_rfl,fun e he => ?_⟩,fun _ => .zero _,?_⟩
    · rw [map_zero,norm_zero,zero_mul]
    · intro e he
      simpa only [map_zero,Finset.sum_empty] using
        (tendsto_const_nhds (x:=(0:OpH)) (f:=atTop (α:=ℕ)))
  | @insert a S ha ih =>
    obtain ⟨W,K,d,hw,loc,lim⟩ := ih
    let A := F.point (l a)
    let V := fun i => siteRead g pos A i 0
    have hv := site_whole g pos A 0
    refine ⟨fun i => z a • V i + W i,‖z a‖*A.cost+K,max A.order d,?_,?_,?_⟩
    · intro i
      have hV : cutGrowth s (V i) A.cost A.order := ⟨hv.1,fun e he => (hv.2 e he).2 i⟩
      exact add_growth (enlarge_growth (scale_growth (z a) hV) le_rfl (le_max_left _ _))
        (enlarge_growth (hw i) le_rfl (le_max_right _ _))
    · intro i
      have hV := single_inside g pos F (l a) p (r:=0) ⟨le_rfl,zero_le_one⟩ false i
      simp only [h,sitePosition,Bool.false_eq_true,if_false,zero_div,zero_smul,map_zero] at hV
      exact .add (.scale (z a) hV) (loc i)
    · intro e he
      have b := site_cut_limit g pos A he 0
      rw [Translations.origin] at b
      simp only [Finset.sum_insert ha,map_add,map_smul]
      exact (b.const_smul (z a)).add (lim e he)

include unit mul strong motion in
theorem Compose.labels_local (p : UniformGradient.Probe L)
    (ha : ∀ i, F.parity (l i) = false)
    (wt : labelWeight T F (rayAxis p.spinor) j l z)
    (eq : ∀ e, 0 < e → X e = labelBlock F l z e) :
    ∃ d : ℕ, X ∈ localLimits g pos F T (rayAxis p.spinor) j 2 d := by
  obtain ⟨W,K,d,hW,loc,lim⟩ := label_sum g pos p l z ha Finset.univ
  have hw : wholeBounds s W K d :=
    ⟨(hW 0).1,fun e he => ⟨(lim e he).cauchySeq,fun i => (hW i).2 e he⟩⟩
  have law := band_to_spin g pos T unit mul strong motion (probe_axis p) hw
    (label_law T wt) lim
  exact ⟨d,W,K,hW,loc,spin_to_word T m hw law,
    fun e he => by rw [eq e he];exact lim e he⟩

#print axioms XuGap.Compose.label_band
#print axioms XuGap.Compose.label_law
#print axioms XuGap.Compose.label_sum
#print axioms XuGap.Compose.labels_local
end XuGap
