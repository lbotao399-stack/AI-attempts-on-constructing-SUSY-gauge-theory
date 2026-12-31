import TargetReconstruction.Rotation.SplitPlace
import TargetReconstruction.Rotation.SplitSchwarz

/-! A single stress tensor and its mixed form with a projected word. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


abbrev Tensor (V : Type) := Ix → Ix → V
abbrev Const := Ix → Ix → Ix → Ix → ℂ
variable {T : Tensor V} {S : Ix → Ix → V → V} {n : Ix → Ix → V → ℂ}
  {Γ : Finset Lift} {k : ℕ} {x : Fin k → Space} {R : ℝ}

def corr (G : Points V) (T : Tensor V) (μ ν : Ix) (t : ℝ) :=
  G 2 ![ray t, 0] ![T μ ν,T μ ν]

def point (v : V) : Dots V := [(v,0)]

lemma point_past (h : 0 < R) (v : V) : Past' (place R (point v)) := by
  simp [Past',place,pushed,point,h]

lemma single (ha : RightAngles o G) (hl : StressLaws o G T S n) (h : 0 < R)
    (μ ν : Ix) {w : Dots V} (hw : Past' (place R w)) {a : Space} (ea : 0 ≤ a 3)
    {p : Space} (e : flip a - ray R = -p) :
    kernel o G (place R (point (T μ ν))) (place R w) a =
      tensorSign μ ν * dots G ((T μ ν,p)::w) ∧ Sep ((T μ ν,p)::w) := by
  obtain ⟨u,v⟩ := place_eq ha (point_past h (T μ ν)) hw ea
  rw [u,← translate ha v p, push_app,e,push_push,neg_add_cancel,push_zero]
  have sep := push_sep v p
  rw [push_app,e,push_push,neg_add_cancel,push_zero] at sep
  have eq : pushed p (mirrored o (point (T μ ν))) = [(o.star (T μ ν),p)] := by
    simp [point,mirrored,pushed]
  rw [eq,List.singleton_append] at sep ⊢
  refine ⟨?_,sep_pos sep (by simp)⟩
  exact (replace [] w p (hl.star μ ν) sep).trans (dotScale G [] w p (T μ ν) (tensorSign μ ν))

lemma sign_norm (μ ν : Ix) : ‖tensorSign μ ν‖ = 1 := by
  unfold tensorSign; split_ifs <;> simp

private lemma two (G : Points V) (v : V) (p : Space) :
    dots G ((v,p)::point v) = G 2 ![p,0] ![v,v] := by
  have e : (v,p)::point v = List.ofFn (fun i : Fin 2 => (![v,v] i, ![p,0] i)) := by
    simp [point,List.ofFn_succ]
  rw [e,dots_fn]

lemma stress_diag (ha : RightAngles o G) (hl : StressLaws o G T S n) (h : 0 < R)
    (μ ν : Ix) (c : ℂ) (hc : Tendsto (fun t => corr G T μ ν t - c) atTop (𝓝 0))
    {t : ℝ} (ht : R ≤ t) :
    let v := place R (point (T μ ν))
    ‖kernel o G v v (ray (t-R)) - mass (kernel o G v v)‖ = ‖corr G T μ ν t - c‖ := by
  let f := kernel o G (place R (point (T μ ν))) (place R (point (T μ ν)))
  have e (s : ℝ) (hs : 0 ≤ s) :
      f (ray s) = tensorSign μ ν * corr G T μ ν (s+R) := by
    have a := (single ha hl h μ ν (point_past h (T μ ν)) (a := ray s)
      (by simpa) (p := ray (s+R)) (by simp only [ray,Cone.flip_smul,Cone.flip_axis]; module)).1
    rw [two] at a
    exact a
  have l : Tendsto (fun t => f (ray t)) atTop (𝓝 (tensorSign μ ν * c)) := by
    have u : Tendsto (corr G T μ ν) atTop (𝓝 c) := by simpa using hc.add_const c
    exact ((u.comp (tendsto_atTop_add_const_right atTop R tendsto_id)).const_mul _).congr'
      ((eventually_ge_atTop 0).mono fun s hs => (e s hs).symm)
  change ‖f _ - mass f‖ = _
  rw [e _ (sub_nonneg.mpr ht),sub_add_cancel,show mass f = _ from l.limUnder_eq,← mul_sub,
    norm_mul,sign_norm,one_mul]

private lemma insert_fn (G : Points V) (p : Space) (v : V) (y : Fin k → Space) (u : Fin k → V) :
    dots G ((v,p) :: List.ofFn (fun j => (u j,y j))) =
    G (k+1) (Fin.cons p y) (Fin.cons v u) := by
  have e := dots_fn G (fun j : Fin (k+1) =>
    ((Fin.cons v u : Fin (k+1) → V) j, (Fin.cons p y : Fin (k+1) → Space) j))
  simpa [List.ofFn_succ] using e

def field (o : Ops V) (G : Points V) (T : Tensor V) (Γ : Finset Lift) (ρ σ : Ix)
    (x : Fin k → Space) (u : Fin k → V) (μ ν : Ix) (p : Space) :=
  projected o Γ ρ σ (fun y v => G (k+1) (Fin.cons p y) (Fin.cons (T μ ν) v)) x u

private lemma tensor (hl : StressLaws o G T S n) (d : Frame) (i j : Ix) :
    IsNull G (o.rot d.g (T (d.π i) (d.π j)) - ((d.s i * d.s j : ℝ) : ℂ) • T i j) := by
  have h := hl.tensor _ _ _ d.right d.turns (d.π i) (d.π j)
  simpa [Frame.mat,ite_mul,mul_ite,-Complex.ofReal_mul] using h

lemma insertion (ha : RightAngles o G) (hl : StressLaws o G T S n) (d : Frame)
    (h : Fits x R) (hx : Generic x) (hg : IsSigns Γ) (u : Fin k → V)
    (ρ σ i j : Ix) {a p : Space} (ea : 0 ≤ a 3) (e : flip a - ray R = -d.f p) :
    field o G T Γ ρ σ x u (d.π i) (d.π j) p =
      ((d.s i * d.s j : ℝ) : ℂ) * tensorSign i j *
      mixed o G (place R (point (T i j))) Γ (orbit o d R x u) (coef ρ σ) a := by
  unfold field projected mixed
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨he,hs⟩ := single ha hl h.1 i j (orbit_past o d h hx hg u q hq) ea e
  let w := (T (d.π i) (d.π j),p) :: signed o q x u
  have sep : Sep (rot o d w) := sep_pos hs (by simp [w,rot])
  have v : dots G w = _ := (rotate ha d w sep).symm
  unfold w at v
  rw [show rot o d ((T (d.π i) (d.π j),p) :: signed o q x u) =
    (o.rot d.g (T (d.π i) (d.π j)),d.f p) :: rot o d (signed o q x u) from rfl] at v
  have t := replace [] (rot o d (signed o q x u)) (d.f p) (tensor hl d i j) sep
  rw [dotScale] at t
  rw [List.nil_append,List.nil_append] at t
  rw [t,signed,insert_fn] at v
  dsimp only
  rw [v,orbit,he]
  have sq : tensorSign i j ^ 2 = 1 := by unfold tensorSign; split_ifs <;> norm_num
  unfold coef signed
  generalize dots G _ = z
  linear_combination -((d.s i * d.s j : ℝ) : ℂ) * ((q.2 ρ * q.2 σ : ℝ) : ℂ) * z * sq

end
end TargetReconstruction.Rotation.Split
