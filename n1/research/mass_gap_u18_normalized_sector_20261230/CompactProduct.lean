import PhysicalSector.CompactData

/-! Restrict the test index before taking the angular limits. Keep
the original short-distance table, its finite part, the scalar,
the identity, and the exact preimage of their collision difference. -/
noncomputable section
open GoT GoT.Ward XuGap
namespace PhysicalSector

variable {T : Theory} {M : Model T} (h : SYM T) {p : Bool} {s l v : Lab T}
  {B : SpinKinematics M.Z.action} {R : PointLorentz M.C B} {P : PointParity R}
  {W : PointRotation (M.F.rightHook.q (spinUnit 1))}
  {I : Type} {P₀ : Separated I (Lab T)} {Φ : AngularWord P₀ Unit} {L : FinitePart}

theorem compact_grade (r : M.C.HasParity p v) : (compact_chart M h).HasParity p v := by
  refine ⟨fun f => r.1 f.1, fun f c => ?_⟩
  rw [compact_read M h p f c]
  exact r.2 f c

theorem compact_source (r : ScalarSource M.C s l) : ScalarSource (compact_chart M h) s l :=
  ⟨compact_grade h r.scalar, compact_grade h r.identity, fun f => r.smears f.1,
    fun f => r.constant f.1, r.unit, r.invariant⟩

def compact_special (h : SYM T) (Y : SpecialTensor R) : SpecialTensor (compact_lorentz h R) :=
  ⟨Y.table, Y.anchor, fun v => compact_grade h (Y.even v), Y.rotate⟩

def compact_product (h : SYM T) (X : ChiralProduct P W s l Φ L) :
    ChiralProduct (compact_parity h P) W s l Φ L where
  src := compact_source h X.src
  scalar := X.scalar
  unit := X.unit
  mean := ⟨X.mean.coeff, X.mean.scalar, X.mean.parity, X.mean.rotate, X.mean.cartan⟩
  Y := X.Y
  relation := X.relation
  nonzero := X.nonzero

theorem compact_radial {Y : SpecialTensor R} (r : ShortRadial Y s) :
    ShortRadial (compact_special h Y) s := r

theorem compact_gradient {x : Spatial} (r : ShortGradient M.C x s) :
    ShortGradient (compact_chart M h) x s := r

#print axioms PhysicalSector.compact_grade
#print axioms PhysicalSector.compact_source
#print axioms PhysicalSector.compact_special
#print axioms PhysicalSector.compact_product
#print axioms PhysicalSector.compact_radial
#print axioms PhysicalSector.compact_gradient
end PhysicalSector
