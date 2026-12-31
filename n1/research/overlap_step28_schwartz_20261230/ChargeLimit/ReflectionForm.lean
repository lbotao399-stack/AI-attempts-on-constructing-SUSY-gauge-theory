import ChargeLimit.WordPairing
import ChargeLimit.FullRead
import ChargeLimit.TimeReflection
import ChargeLimit.PacketSchwartz
import Mathlib.Analysis.Complex.Order

/-! Euclidean reflection positivity on a specified class of tests.
Every entry is an ordered Schwinger number with the target's time
factors removed. The adjoint recursion is the one for the given
field basis, including its Majorana mixing. -/
noncomputable section
open Paper
open scoped ComplexConjugate ComplexOrder
namespace ChargeLimit.Reflection
open Ordered Physical GNS Tubes

def euclideanWord (D : Data) (u : Word) : ℂ :=
  D.get (fun i => (u.get i).1) (packetTest (fun i => (u.get i).2)) /
    factor (fun i => (u.get i).1)

def osEntry (D : Data) : MatrixEntry
  | [],v => euclideanWord D v
  | (l,f)::u,v => ∑ j, conjugation l j * osEntry D u ((j,reflect f)::v)

structure Past (w : Word) : Prop where
  compact : CompactWord w
  negative : ∀ i, ∀ x ∈ tsupport (w.get i).2, x 3 < 0
  ordered : ∀ i j, i < j → ∀ x ∈ tsupport (w.get i).2, ∀ y ∈ tsupport (w.get j).2, y 3 < x 3

def form {ι : Type} (s : Finset ι) (u : ι → Word) (a : ι → ℂ) (K : MatrixEntry) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * K (u i) (u j)

def PositiveOn (S : Word → Prop) (K : MatrixEntry) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (u : ι → Word) (a : ι → ℂ), (∀ i ∈ s, S (u i)) → 0 ≤ form s u a K

def ReflectionPositive (D : Data) : Prop := PositiveOn Past (osEntry D)

theorem PositiveOn.gns {K : MatrixEntry} (h : PositiveOn (fun _ => True) K) : Positive K := by
  constructor
  · intro u v
    have e (z : ℂ) := (Complex.nonneg_iff.mp
      (h Finset.univ ![u,v] ![1,z] (by simp))).2
    have e₁ := e 1
    have e₂ := e (-1)
    have e₃ := e Complex.I
    have e₄ := e (-Complex.I)
    simp [form,Fin.sum_univ_two] at e₁ e₂ e₃ e₄
    apply Complex.ext <;> simp <;> linarith
  intro u
  exact (Complex.nonneg_iff.mp (h u.support id u (by simp))).1

end ChargeLimit.Reflection
