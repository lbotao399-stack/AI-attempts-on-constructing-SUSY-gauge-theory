import MassLift.Matched
import MassLift.Bilinear

/-! Read any proposed witness on A through separated words. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IsLimitA IsLimitP SepP)
open LatticeDag.Xi (rd)
variable {s : Selection P.R} {q e : ℕ → ℕ}
variable {ω ν : LatticeGap.Xi.Word (P.limit s).T.L → ℂ}

/-- The first clause of MassZero at just the selection being used. -/
def Ordinary (X : Auxiliary P) (s : Selection P.R) : Prop :=
  ∀ l : Word, SepA (tests l) →
    Tiny fun i N => corr0 X (s.p i) (s.c N) l - corrA P.R (s.p i) (s.c N) l

structure Tail where
  f : Test
  w : Word
  sep : SepA (f :: tests w)

def output (s : Selection P.R) (ω : LatticeGap.Xi.Word (P.limit s).T.L → ℂ)
    (j : Tail) (V : Label) : ℂ := ω (rd s ((V,j.f) :: j.w))

structure Faithful (s : Selection P.R)
    (ω : LatticeGap.Xi.Word (P.limit s).T.L → ℂ) : Prop where
  separates : ∀ V : Label, (∀ j : Tail, output s ω j V = 0) → (P.limit s).read V = 0
  small : ∀ V : Third, (P.limit s).read V.val = 0 → V = 0

theorem first_tends (a : IsLimitA s q e ω) (j : Tail) (V : Label) :
    Tendsto (fun t : Indices => front P.R (s.p (q t.1)) (s.c (e t.2)) j.f j.w V)
      stages (𝓝 (output s ω j V)) := by
  simp only [front_apply]
  exact staged_limit (a ((V,j.f) :: j.w) j.sep)

/-- Linearity needs no separate assumption on the limit functional. -/
def testLimit (a : IsLimitA s q e ω) (j : Tail) : Label →ₗ[ℂ] ℂ :=
  linearize (output s ω j) fun V W z => by
    letI := stages_inhabited
    apply tendsto_nhds_unique (first_tends a j (z • V + W))
    simp only [map_add, map_smul, smul_eq_mul]
    exact ((first_tends a j V).const_mul z).add (first_tends a j W)

theorem tested_zero (a : IsLimitA s q e ω) (hq : StrictMono q) (he : StrictMono e)
    (o : Ordinary X s) (j : Tail) (V : Label) :
    Tendsto (fun t : Indices => front (atZero X) (s.p (q t.1)) (s.c (e t.2)) j.f j.w V)
      stages (𝓝 (testLimit a j V)) := by
  have hz := tiny_stages.1 ((o ((V,j.f) :: j.w) j.sep).sub hq he)
  have hv := first_tends a j V
  simp only [front_apply] at hv ⊢
  have k := hz.add hv
  simp only [sub_add_cancel, zero_add] at k
  exact k

theorem inserted_zero (a : IsLimitA s q e ω) (hq : StrictMono q) (he : StrictMono e)
    (o : Ordinary X s) {V : Label} (hv : PlusIn0 X s V) (j : Tail) :
    Tendsto (fun t : Indices => insert0 X j.f j.w (s.p (q t.1)) (s.c (e t.2)))
      stages (𝓝 (testLimit a j V)) := by
  have hz := tested_zero a hq he o j V
  have ha : Tiny (fun i N => insert0 X j.f j.w (s.p i) (s.c N) -
      corr0 X (s.p i) (s.c N) ((V,j.f) :: j.w)) :=
    hv j.f j.w j.sep
  have hb : Tendsto (fun t : Indices => corr0 X (s.p (q t.1)) (s.c (e t.2)) ((V,j.f) :: j.w))
      stages (𝓝 (testLimit a j V)) := by
    simp only [front_apply] at hz
    exact hz
  simpa only [sub_add_cancel, zero_add] using (tiny_stages.1 (ha.sub hq he)).add hb

theorem zero_solution (a : IsLimitA s q e ω) (hq : StrictMono q) (he : StrictMono e)
    (o : Ordinary X s) (faith : Faithful s ω) {V : Label} (hv : PlusIn0 X s V) :
    (∀ᶠ t in stages, Function.Bijective (table (atZero X) (s.p ∘ q) (s.c ∘ e) t) ∧
      table (atZero X) (s.p ∘ q) (s.c ∘ e) t
        (chart (running (atZero X) X (s.p ∘ q) (s.c ∘ e) t)) =
          desired X (s.p ∘ q) (s.c ∘ e) t) ∧
    ∃ y : Coords, Tendsto (running (atZero X) X (s.p ∘ q) (s.c ∘ e)) stages (𝓝 y) ∧
      (P.limit s).read (chart y).val = (P.limit s).read V := by
  let A (t : Indices) (j : Tail) := front (atZero X) (s.p (q t.1)) (s.c (e t.2))
    j.f j.w ∘ₗ (Label.dim 6).subtype
  let L (j : Tail) := testLimit a j ∘ₗ (Label.dim 6).subtype
  have sep : ∀ W, (∀ j, L j W = 0) → W = 0 :=
    fun W h => faith.small W (faith.separates _ (fun j => h j))
  obtain ⟨r,y,hy,hj⟩ := recover_solution (atZero X) X (s.p ∘ q) (s.c ∘ e) A L
    (fun j W => tested_zero a hq he o j W.val) sep
    (b := fun t j => insert0 X j.f j.w (s.p (q t.1)) (s.c (e t.2)))
    (u := fun j => testLimit a j V) (inserted_zero a hq he o hv)
    (fun t W hw j => front_kernel _ _ _ W hw j.f j.w)
    (fun t W hw j => by
      have ht := front_goal (atZero X) (s.p (q t.1)) (s.c (e t.2)) W (X := X) hw j.f j.w
      rw [target0] at ht
      exact ht)
  refine ⟨r,y,hy,sub_eq_zero.1 ?_⟩
  rw [← map_sub]
  apply faith.separates
  intro j
  change testLimit a j ((chart y).val - V) = 0
  rw [map_sub]
  exact sub_eq_zero.2 (hj j)

#print axioms MassLift.Ordinary
#print axioms MassLift.Tail
#print axioms MassLift.output
#print axioms MassLift.Faithful
#print axioms MassLift.first_tends
#print axioms MassLift.testLimit
#print axioms MassLift.tested_zero
#print axioms MassLift.inserted_zero
#print axioms MassLift.zero_solution

end MassLift
end
