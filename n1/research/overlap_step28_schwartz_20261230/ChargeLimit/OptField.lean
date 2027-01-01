import ChargeLimit.OptVelocity
import ChargeLimit.ForestColors

/-! Full finite arrays of velocities and the exact constraints inherited by every cluster point. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

abbrev ArrayQ (N : ℕ+) := Lattice N × Fin 4 → Mat

def table (U : ℝ → GaugeField N) (t : ℝ) : ArrayQ N :=
  fun e => secant (fun s => U s e) t

def image (A : Links N) : ArrayQ N :=
  fun e => Tree.gen (fun a => A a e.2 e.1)

def extract (X : ArrayQ N) : Links N :=
  fun a i x => Tree.coordinates (X (x,i)) a

def Velocity (l : Filter ℝ) (U : ℝ → GaugeField N) (A : Links N) :=
  ∀ x i, Flow l (fun t => U t (x,i)) (fun a => A a i x)

theorem whole : Velocity l U A ↔ Tendsto (table U) l (𝓝 (image A)) := by
  rw [tendsto_pi_nhds]
  exact ⟨fun h e => h e.1 e.2,fun h x i => h (x,i)⟩

theorem cluster [l.NeBot] (ha : Approach l) {X : ArrayQ N} (h : Tendsto (table U) l (𝓝 X)) :
    Velocity l U (extract X) ∧ X = image (extract X) := by
  have he : X = image (extract X) := by
    funext e
    have hs : Slope l (fun t => U t e) (X e) := (tendsto_pi_nhds.mp h) e
    exact (hs.recover ha).symm
  exact ⟨whole.mpr (he ▸ h),he⟩

theorem along (h : Tangent U A) (ha : Approach l) : Velocity l U A :=
  fun x i => from_path (h x i) ha

theorem tangent (hc : U 0 = 1) (h : Tendsto (table U) (𝓝[≠] 0) (𝓝 (image A))) :
    Tangent U A :=
  fun x i => starts (congrFun hc (x,i)) (whole.mpr h x i)

theorem Velocity.restrict [l.NeBot] (h : Velocity l u D) (ha : Approach l)
    (hc : ∀ᶠ t in l, fermionLinks (u t) = U t) (k : Tangent U A) : block D = A := by
  funext a i x
  have he := combine (h (fineSite x) i) (h (fineSite x + unitStep i) i) ha
  have eq := unique (replace he (hc.mono fun t ht => congrFun ht (x,i))) (along k ha x i)
  rw [block,Whitney.down_formula]
  exact congrFun eq a

theorem Velocity.fixed [l.NeBot] (h : Velocity l u D)
    (hf : ∀ᶠ t in l, Forest.Fixed (u t)) : Forest.Slice D := by
  intro a x b i hb
  have e := unique (h (Whitney.node x b) i) (still (hf.mono fun _ ht => ht x b i hb))
  exact congrFun e a

theorem Velocity.square (h : Velocity l U A) (ha : Approach l)
    (x : Lattice N) (i j : Fin 4) :
    Flow l (fun t => plaquette (U t) x i j) (fun a => Whitney.curl (A a) i j x) := by
  have he := combine (combine (h x i) (h (x+unitStep i) j) ha)
    (reverse (combine (h x j) (h (x+unitStep j) i) ha)) ha
  apply Eq.mp _ he
  congr 1
  funext a
  simp only [Whitney.delta,Pi.add_apply,Pi.neg_apply]
  ring

end ChargeLimit.Optimum
