import ChargeLimit.JointLaw.Limit

/-! The joint theorem is inhabited for any prescribed lattice spacings and bare couplings with the prescribed limits. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Haar (Face)
open Matrix
open Plaquette (Mode chiralize canonical)
open Plaquettes (Path critical)
open scoped SchwartzMap
variable {R : ℝ} {N : ℕ+} {c : SU2 → ℝ} {L : Ordered.Regulators}
  {A B : Matrix Face Face ℝ} {p q : Face}
variable {n : ℕ → ℕ+} {a β : ℕ → ℝ}

open Ordered

lemma ordered_zero {r : ℕ} (hr : Finite.IndexWindow (n r) c) (a β : ℕ → ℝ) (s : Bool)
    (i j : Mode) {f : 𝓢(Points 2,ℂ)} (hf : TimeOrdered f) :
    signal n a β c s r i j f = 0 := by
  have he : ∀ m, Plaquette.Chiral (critical a β r • (1:Finite.MatrixZ)) (canonical s m) s := by
    intro m l hl
    have h : canonical s m = l := by
      by_contra hh
      exact hl (by simp [Matrix.smul_apply,hh])
    subst l
    exact ⟨_,_,m.2,rfl⟩
  exact (Contact.ordered (n r) (a r) (β r) (c:=c)
    (critical a β r • (1:Finite.MatrixZ)) ![canonical s i,canonical s j] hf).symm.trans
      (Plaquette.complete_vanishes hr _ _ he i j f)

theorem physical (ha : ∀ r, 0 < a r) (h₀ : Tendsto a atTop (𝓝 0))
    (hb : Tendsto β atTop atTop) :
    ∃ (n : ℕ → ℕ+) (c : SU2 → ℝ) (φ : ℕ → ℕ) (A : Matrix Face Face ℝ),
      (family n a β c).Scaling ∧ Finite.Protected (family n a β c) ∧
      (∀ r, (family n a β c).denominator r ≠ 0) ∧ StrictMono φ ∧ A.PosDef ∧
      Tendsto (blocks n β c ∘ φ) atTop (𝓝 A) ∧
      ∀ s, IsUnit (chiralize s A) ∧ (chiralize s A).det = (A.det : ℂ)^2 ∧
        Tendsto (signal n a β c s ∘ φ) atTop (𝓝 (distribution s A)) ∧
        ∀ i j (f : 𝓢(Points 2,ℂ)), TimeOrdered f → ∀ r, signal n a β c s r i j f = 0 := by
  obtain ⟨c,n,h,hw,_⟩ := Plaquettes.supply ha h₀ hb
  obtain ⟨φ,A,hφ,hp,ht,hs⟩ := simultaneous h
  have he : (family n a β c).Scaling :=
    ⟨h.cutoff,ha,h₀,h.period,hb,fun r => Contact.scalar_grade _⟩
  exact ⟨n,c,φ,A,he,hw,Finite.always_normalized he,hφ,hp,ht,fun s =>
    ⟨(hs s).1,(hs s).2.1,(hs s).2.2,fun i j _ hf r => ordered_zero (hw r) a β s i j hf⟩⟩

end ChargeLimit.JointLaw
