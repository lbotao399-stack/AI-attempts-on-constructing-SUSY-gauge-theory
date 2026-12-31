import SectorGap.Separating
import SectorGap.BoundedForm
import SectorGap.Punctured

/-!
# The fourth centered identity gives scalar commutators on the smooth domain

Antisymmetrize the last two slots. Test the resulting commutator
against its own adjoint to get zero vacuum variance. Compact locality
then promotes the vacuum equation to a domain identity.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open GoT LatticeGap

namespace SectorGap.Local

variable {T : Theory}

structure Slot (T : Theory) where
  V : T.L
  f : Test
  dim : V ∈ T.dim 6
  compact : HasCompactSupport f

def Slot.act (a : Slot T) := centred T a.V a.f

def Slot.dag (h : SYM T) (a : Slot T) : Slot T :=
  ⟨T.star a.V,cj a.f,h.star_dim _ _ a.dim,
    a.compact.comp_left (g := (conj : ℂ → ℂ)) (by simp)⟩

theorem Slot.adj (h : SYM T) (a : Slot T) : IsAdj a.act (a.dag h).act := by
  have one : IsAdj (T := T) 1 1 := fun _ _ => rfl
  have m : mean T (T.field (T.star a.V) (cj a.f)) = conj (mean T (T.field a.V a.f)) := by
    unfold mean
    rw [adj_field h a.V a.f,inner_conj_symm]
  unfold act dag centred
  dsimp only
  rw [m]
  exact (adj_field h _ _).sub (one.smul _)

theorem four (ga : GaussFour T) (a b c d : Slot T) :
    mean T (a.act * b.act * c.act * d.act) =
    mean T (a.act * b.act) * mean T (c.act * d.act) +
      mean T (a.act * c.act) * mean T (b.act * d.act) +
      mean T (a.act * d.act) * mean T (b.act * c.act) := by
  let q : Fin 4 → Slot T := ![a,b,c,d]
  exact ga (fun j => (q j).V) (fun j => (q j).dim) (fun j => (q j).f) (fun j => (q j).compact)

theorem mean_sub (A B : Module.End ℂ T.U.smooth) :
    mean T (A - B) = mean T A - mean T B := by
  simp [mean]

def bracket (a b : Slot T) := a.act * b.act - b.act * a.act

theorem raw (a b : Slot T) :
    bracket a b = T.field a.V a.f * T.field b.V b.f - T.field b.V b.f * T.field a.V a.f := by
  simp only [bracket,Slot.act,centred,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,smul_sub,smul_smul]
  rw [mul_comm (mean T (T.field b.V b.f)) (mean T (T.field a.V a.f))]
  abel

theorem factor (ga : GaussFour T) (a b c d : Slot T) :
    mean T (a.act * b.act * bracket c d) = mean T (a.act * b.act) * mean T (bracket c d) := by
  rw [bracket,mul_sub,mean_sub,mean_sub,mul_assoc (a.act * b.act) c.act d.act |>.symm,
    mul_assoc (a.act * b.act) d.act c.act |>.symm,four ga,four ga]
  ring

theorem zero_variance (h : SYM T) (ga : GaussFour T) (a b : Slot T) :
    (bracket a b - mean T (bracket a b) • (1 : Module.End ℂ T.U.smooth)) T.Ω = 0 := by
  let C := bracket a b
  let D := bracket (b.dag h) (a.dag h)
  let u := C T.Ω - mean T C • T.Ω
  have adj : IsAdj C D := ((a.adj h).mul (b.adj h)).sub ((b.adj h).mul (a.adj h))
  have product : mean T (D * C) = mean T D * mean T C := by
    unfold D C
    rw [show bracket (b.dag h) (a.dag h) =
        (b.dag h).act * (a.dag h).act - (a.dag h).act * (b.dag h).act from rfl,
      sub_mul,mean_sub,mean_sub,factor ga,factor ga,sub_mul]
  have first : ⟪(T.Ω : T.H),(u : T.H)⟫_ℂ = 0 := by
    rw [show u = _ - _ from rfl,Submodule.coe_sub,inner_sub_right,Submodule.coe_smul,
      inner_smul_right,inner_self_eq_norm_sq_to_K,h.vacuum_norm]
    simp [mean]
  have second : ⟪(C T.Ω : T.H),(u : T.H)⟫_ℂ = 0 := by
    rw [← adj.symm]
    change ⟪(T.Ω : T.H),(D (C T.Ω - mean T C • T.Ω) : T.H)⟫_ℂ = 0
    rw [map_sub,map_smul,Submodule.coe_sub,inner_sub_right,Submodule.coe_smul,inner_smul_right]
    change mean T (D*C) - mean T C * mean T D = 0
    rw [product,mul_comm,sub_self]
  have norm : ⟪(u : T.H),(u : T.H)⟫_ℂ = 0 := by
    change ⟪((C T.Ω - mean T C • T.Ω : T.U.smooth) : T.H),(u : T.H)⟫_ℂ = 0
    rw [Submodule.coe_sub,inner_sub_left,Submodule.coe_smul,inner_smul_left]
    change ⟪(C T.Ω : T.H),(u : T.H)⟫_ℂ -
      star (mean T C) * ⟪(T.Ω : T.H),(u : T.H)⟫_ℂ = 0
    rw [first,second,mul_zero,sub_zero]
  exact Subtype.ext (inner_self_eq_zero.mp norm)

theorem compact_scalar (h : SYM T) (ga : GaussFour T) (a b : Slot T) (ea : T.par a.V = a.V)
    (eb : T.par b.V = b.V) : Scalar (T.field a.V a.f * T.field b.V b.f -
      T.field b.V b.f * T.field a.V a.f) := by
  have one : IsAdj (T := T) 1 1 := fun _ _ => rfl
  have x := adj_field h a.V a.f
  have y := adj_field h b.V b.f
  have z := zero_variance h ga a b
  rw [raw] at z
  apply sub_eq_zero.mp
  exact separating h (((x.mul y).sub (y.mul x)).sub (one.smul _))
    (remote_comm (remote_field h _ ea _ a.compact) (remote_field h _ eb _ b.compact) _) z

theorem scalar_pair (h : SYM T) (ga : GaussFour T) (V W : T.L)
    (v : V ∈ T.dim 6) (w : W ∈ T.dim 6) (ev : T.par V = V) (ew : T.par W = W)
    (f g : Test) : Scalar (T.field V f * T.field W g - T.field W g * T.field V f) := by
  apply scalar_extend h V (adj_field h W g) _ f
  intro k hk
  rw [← neg_sub]
  apply Scalar.neg
  exact scalar_extend h W (adj_field h V k)
    (fun l hl => compact_scalar h ga ⟨W,l,w,hl⟩ ⟨V,k,v,hk⟩ ew ev) g

theorem ccr (h : SYM T) (ga : GaussFour T) (V : T.L) (v : V ∈ T.dim 6) (e : T.par V = V) :
    Frequency.CCR T V := by
  have even : T.par (T.star V) = T.star V := by
    have d : T.star (T.par V) = T.par (T.star V) := star_rot_lor h (-1) (-1) conj_neg_one V
    rw [e] at d
    exact d.symm
  intro f
  exact ⟨_,scalar_pair h ga V (T.star V) v (h.star_dim _ _ v) e even f (cj f)⟩

end SectorGap.Local

#print axioms SectorGap.Local.zero_variance
#print axioms SectorGap.Local.ccr
