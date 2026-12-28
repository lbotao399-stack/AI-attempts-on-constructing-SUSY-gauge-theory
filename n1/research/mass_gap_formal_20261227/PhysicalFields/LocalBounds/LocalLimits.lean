import LocalBounds.LinearGrowth

/-!
# A single complex subspace for local limits

Its elements are families of actual compressed operators. Only positive
cuts enter the definition. A fixed degree and support radius are shared,
but the energy constant belongs to each approximating family.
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

def Compose.localLimits (F : PointFamily m Λ) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (n : Spatial) (j R : ℝ) (d : ℕ) : Submodule ℂ (ℝ → OpH) where
  carrier := {X | ∃ (P : ℕ → Ops D) (M : ℝ), (∀ i, cutGrowth s (P i) M d) ∧
    (∀ i, LinePoly F g pos (diamond 0 R) false (P i)) ∧ wordBoost T n j P ∧
    ∀ e : ℝ, 0 < e → Tendsto (fun i => cutAt s e (P i)) atTop (𝓝 (X e))}
  zero_mem' := by
    refine ⟨fun _ => 0,0,?_,fun _ => .zero _,?_,?_⟩
    · intro i
      exact ⟨le_rfl,fun _ _ => by rw [map_zero,norm_zero,zero_mul]⟩
    · intro e he u v x y hu hv
      change Tendsto (fun _ : ℕ => ⟪u,(0:D)⟫_ℂ - packetWeight j e * ⟪x,(0:D)⟫_ℂ) _ _
      simp
    · intro e he
      simpa only [map_zero] using (tendsto_const_nhds (x:=(0:OpH)) (f:=atTop (α:=ℕ)))
  add_mem' := by
    rintro X Y ⟨A,M,hA,pA,wA,a⟩ ⟨B,N,hB,pB,wB,b⟩
    refine ⟨fun i => A i+B i,M+N,fun i => add_growth (hA i) (hB i),
      fun i => .add (pA i) (pB i),add_boost T wA wB,?_⟩
    intro e he
    simp only [map_add,Pi.add_apply]
    exact (a e he).add (b e he)
  smul_mem' := by
    rintro c X ⟨A,M,hA,pA,wA,a⟩
    refine ⟨fun i => c • A i,‖c‖*M,fun i => scale_growth _ (hA i),
      fun i => .scale _ (pA i),scale_boost T wA c,?_⟩
    intro e he
    simp only [map_smul,Pi.smul_apply]
    exact (a e he).const_smul c

variable {X Y : ℝ → H →L[ℂ] H}

theorem Compose.local_limits_mono (h : X ∈ localLimits g pos F T n j R d)
    (hd : d ≤ d') : X ∈ localLimits g pos F T n j R d' := by
  obtain ⟨A,M,hA,pA,wA,a⟩ := h
  exact ⟨A,M,fun i => enlarge_growth (hA i) le_rfl hd,pA,wA,a⟩

theorem Compose.local_limits_eq (h : X ∈ localLimits g pos F T n j R d)
    (eq : ∀ e, 0 < e → X e = Y e) : Y ∈ localLimits g pos F T n j R d := by
  obtain ⟨A,M,hA,pA,wA,a⟩ := h
  exact ⟨A,M,hA,pA,wA,fun e he => by rw [← eq e he];exact a e he⟩

theorem Compose.local_limits_word (h : X ∈ localLimits g pos F T n j R d) :
    ∃ (P : ℕ → Ops D) (M : ℝ), wholeBounds s P M d ∧
      (∀ i, LinePoly F g pos (diamond 0 R) false (P i)) ∧ wordBoost T n j P ∧
      ∀ e, 0 < e → X e = wordValue s P e := by
  obtain ⟨A,M,hA,pA,wA,a⟩ := h
  exact ⟨A,M,⟨(hA 0).1,fun e he => ⟨(a e he).cauchySeq,fun i => (hA i).2 e he⟩⟩,
    pA,wA,fun e he => (a e he).limUnder_eq.symm⟩

theorem Compose.word_local_limits (h : wholeBounds s P M d)
    (loc : ∀ i, LinePoly F g pos (diamond 0 R) false (P i)) (wt : wordBoost T n j P) :
    wordValue s P ∈ localLimits g pos F T n j R d :=
  ⟨P,M,fun i => ⟨h.1,fun e he => (h.2 e he).2 i⟩,loc,wt,
    fun e he => cauchy_lim (h.2 e he).1⟩

#print axioms XuGap.Compose.local_limits_mono
#print axioms XuGap.Compose.local_limits_eq
#print axioms XuGap.Compose.local_limits_word
#print axioms XuGap.Compose.word_local_limits
end XuGap
