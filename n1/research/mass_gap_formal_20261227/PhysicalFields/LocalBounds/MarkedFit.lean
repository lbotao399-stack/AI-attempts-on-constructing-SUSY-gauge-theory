import LocalBounds.FittedSpin
/-! Form the displacement reading from the two common spinor
columns and the lifted second component, without asking for
an additional fitted family for the displacement. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

variable {T S H : I → ℝ → ℂ} {p q : Module.End ℂ V} {J Q : I → I}

def Compose.markedMode (T : I → ℝ → ℂ) : modeTests I ℂ :=
  fun j t => (LinearMap.id : Module.End ℂ ℂ).smulRight (T j t)

theorem Compose.marked_mode (T : I → ℝ → ℂ) (j : I) (t : ℝ) (u : ℂ) :
    markedMode T j t u = u * T j t := rfl

theorem Compose.marked_fit (a : localFit P T) : basisFit P (markedMode T) := by
  obtain ⟨X,sub,fit⟩ := a
  intro i
  exact ⟨_,fixed_image_smul sub _,probe_scale (Module.finBasis ℂ ℂ i) fit⟩

theorem Compose.transfer_fit (a : localFit P T)
    (h : ∀ j x, P.eval j (p x) = P.eval (J j) x) :
    localFit P (fun j t => T (J j) t) := by
  obtain ⟨X,⟨E,fin,sub⟩,fit⟩ := a
  refine ⟨fun t => p (X t),⟨E.map p,inferInstance,fun t => ⟨X t,sub t,rfl⟩⟩,?_⟩
  intro j
  simpa only [h] using fit (J j)

def Compose.displacementRead (T S H : I → ℝ → ℂ) (z : Z) (J Q : I → I)
    (j : I) (t : ℝ) : ℂ := z.1 * T (J j) t + z.2 * S (J j) t + H (Q j) t

theorem Compose.displacement_fit (a : localFit P T) (b : localFit P S) (c : localFit P H)
    (hp : ∀ j x, P.eval j (p x) = P.eval (J j) x)
    (hq : ∀ j x, P.eval j (q x) = P.eval (Q j) x) (z : Z) :
    localFit P (displacementRead T S H z J Q) := by
  obtain ⟨X,f,e⟩ := transfer_fit a hp
  obtain ⟨Y,g,d⟩ := transfer_fit b hp
  obtain ⟨Z,h,k⟩ := transfer_fit c hq
  exact ⟨_,fixed_image_add (fixed_image_add (fixed_image_smul f z.1)
    (fixed_image_smul g z.2)) h,probe_add (probe_add (probe_scale z.1 e) (probe_scale z.2 d)) k⟩

def Compose.markedWord (W : AngularWord P Unit) : AngularWord P ℂ where
  n := W.n
  c := W.c
  field u := u • (reducedWord W).field ()
  test u j := u • W.test () j
  rem u j := by
    have h := weak_multiple (weak_word (reducedWord W) () j) u
    simp only [Pi.smul_apply,map_smul]
    exact h

theorem Compose.marked_value {W : AngularWord P Unit} (e : W.test () = T) :
    (markedWord W).test 1 = T := by
  funext j t
  change (1:ℂ) • W.test () j t = _
  rw [one_smul,e]

#print axioms XuGap.Compose.marked_mode
#print axioms XuGap.Compose.marked_fit
#print axioms XuGap.Compose.transfer_fit
#print axioms XuGap.Compose.displacement_fit
#print axioms XuGap.Compose.marked_value
end XuGap
