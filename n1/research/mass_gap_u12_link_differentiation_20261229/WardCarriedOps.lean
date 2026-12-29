import XuGap.WardCarried
import XuGap.WardTestJets

/-!
# Closure under products and a link-dependent Dirac multiplier
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] {R : LinkRotation n}
    {x y dx dy : Config n → Bra (Slot n)} {g : Config n → Test (Slot n)}

theorem Carried.plus (hx : Carried R x dx) (hy : Carried R y dy) :
    Carried R (fun U => x U + y U) (fun U => dx U + dy U) := by
  intro U h
  exact ⟨.add (hx U h).1 (hy U h).1,(hx U h).2.add (hy U h).2⟩

theorem Carried.minus (hx : Carried R x dx) (hy : Carried R y dy) :
    Carried R (fun U => x U - y U) (fun U => dx U - dy U) := by
  intro U h
  exact ⟨.sub (hx U h).1 (hy U h).1,(hx U h).2.sub (hy U h).2⟩

theorem Carried.scale (hx : Carried R x dx) {c : Config n → ℂ}
    (hc : ∀ U, WilsonOpen U → Along R.flow c U) :
    Carried R (fun U => c U • x U)
      (fun U => c U • dx U + velocity R.flow c U • x U) := by
  intro U h
  refine ⟨.smul (hc U h) (hx U h).1,?_⟩
  have t := (hx U h).2.smul (hc U h).at_zero
  simpa only [R.flow.zero] using t

omit [NeZero n] in
theorem Span.local_mul {U : Config n} (hx : Span (localDomain n R.flow U) x)
    (hy : Span (localDomain n R.flow U) y) :
    Span (localDomain n R.flow U) (fun V => x V * y V) := by
  induction hx with
  | unit =>
    change Span (localDomain n R.flow U) (fun V => 1 * y V)
    simpa only [one_mul] using hy
  | zero => simp only [zero_mul]; exact .zero
  | @prepend f a hf _ ih =>
    change Span (localDomain n R.flow U) (fun V => (gen (f V) * a V) * y V)
    simp only [mul_assoc]
    exact Span.prepend (D := localDomain n R.flow U) (u := f) hf ih
  | add _ _ ih jh => simp only [add_mul]; exact .add ih jh
  | sub _ _ ih jh => simp only [sub_mul]; exact .sub ih jh
  | smul hc _ ih => simp only [Algebra.smul_mul_assoc]; exact .smul hc ih

theorem Carried.multiply (hx : Carried R x dx) (hy : Carried R y dy) :
    Carried R (fun U => x U * y U) (fun U => x U * dy U + dx U * y U) := by
  intro U h
  refine ⟨(hx U h).1.local_mul (hy U h).1,?_⟩
  simpa only [R.flow.zero] using (hx U h).2.product (hy U h).2

theorem Carried.prepend (hx : Carried R x dx) (hg : TestPath R g) :
    Carried R (fun U => gen (g U) * x U)
      (fun U => gen (g U) * dx U + gen (rowDot R g U) * x U) := by
  intro U h
  refine ⟨Span.prepend (D := localDomain n R.flow U) (u := g) (hg U h) (hx U h).1,?_⟩
  have he := (hx U h).2.act
    (A := fun t => (physicalFrame n).C (g (R.flow.move t U)))
    (dA := (physicalFrame n).C (rowDot R g U))
    (fun a => (hg.moving U h).map (front_test a))
  simpa only [R.flow.zero] using he

theorem Carried.erase (hx : Carried R x dx) (hg : TestPath R g) :
    Carried R (fun U => (physicalFrame n).A (g U) (x U))
      (fun U => (physicalFrame n).A (g U) (dx U) +
        (physicalFrame n).A (rowDot R g U) (x U)) := by
  intro U h
  refine ⟨Span.erase (D := localDomain n R.flow U) (v := g) (hg U h) (hx U h).1,?_⟩
  have he := (hx U h).2.act
    (A := fun t => (physicalFrame n).A (g (R.flow.move t U)))
    (dA := (physicalFrame n).A (rowDot R g U))
    (fun a => (hg.moving U h).map (erase_test a))
  simpa only [R.flow.zero] using he

theorem Carried.dirac_path (hx : Carried R x dx) (hg : TestPath R g) :
    ∃ dy, Carried R (fun U => dirac U (g U) (x U)) dy :=
  ⟨_,(hx.prepend hg.dirac).plus (hx.erase (hg.sub hg.dirac))⟩

#print axioms XuGap.Measured.Carried.plus
#print axioms XuGap.Measured.Carried.minus
#print axioms XuGap.Measured.Carried.scale
#print axioms XuGap.Measured.Span.local_mul
#print axioms XuGap.Measured.Carried.multiply
#print axioms XuGap.Measured.Carried.prepend
#print axioms XuGap.Measured.Carried.erase
#print axioms XuGap.Measured.Carried.dirac_path

end XuGap.Measured
