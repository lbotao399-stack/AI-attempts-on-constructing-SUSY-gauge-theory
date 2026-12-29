# Exact ordinary classical Noether identity fixing the ζ tree sign

Same native Clifford frame / canonical V=Araw/2 and g²=4/β
from Common BF Physical §§2–3, Charges (3),(4), and exact
ordinary charge calibration companion. This supplies the
ordinary first-vertex **classical Ward** rather than invoking
it as an unproved sign convention. It is not an actual
normalized lattice limit or a nonperturbative Ward proof.

Let V^a be canonical even gauge field, X^a native raw odd
spinor, F(V)_{mu
u}=∂_μV_ν−∂_νV_μ+g[V_μ,V_ν],
∇=∂+g[V,·], γ(F)=1/2 Σ F_μν γ_μγ_ν.
Use Euclidean positive-exponent fermion conventions exactly
as Words. Ordinary leading exponent is
   I(V,X)=−1/4∫F_{mu
u}^a F_{mu
u}^a
           +1/4∫ X^{aT} C γ_μ ∇_μ X^a .
Gauge coefficient follows original price 1−Tr U/2,
Tr t_a t_b=−δ_ab/2, β=4/g², summing unoriented planes;
fermion 1/4 follows original 1/2 X^T C D X with free
D≈slash∂/2 in raw X units. The nonlinear connection uses
gV, not g Araw. No scalar field normalization fitted.

For one undotted component α define odd classical q0
(including its explicitly covariant F nonlinear part) by
   q0 V_μ^a = −2(γ_μ X^a)_α,
   q0 X^a  = 4 γ(F(V)^a) C^-1 e_α .
These are the Charges free c2=-4 on Araw and c1=+2
on X using Fraw=2F(V), extended by classical covariance.
Since γ(F)C^-1 symmetric, row/column forms agree.
Opposite-chirality X components have q0X=0. Let q_f act
pointwise by multiplying the two variations by a
commuting compact smooth f. Use odd graded Leibniz.

The gauge exponent variation is
   −∫ F_μν D_μ(f q0 V_ν)
    = ∫ f(D_μF_μν) q0 V_ν
    = −2∫ f e_α^T (D_μ F_μν)γ_ν X .
No derivative f discarded; this is exact integration by
parts with f in the whole variation.

Because Cγ_μ is symmetric, q0 X has even components and
q is odd, the two fermion variations on X combine to
   +1/2∫ f(q0 X)^T Cγ_μ D_μ X
   = 2∫ f e_α^T γ(F)γ_μ D_μ X
after integrating the second term −X^T Cγ_μ D_μ(fq0X).
The additional gauge variation of ∇ contributes
   −g/4∫ f ε_{abc} X^{aT} Cγ_μ (q0 V_μ)^b X^c .
After substituting q0 V this is proportional to the
spin-symmetric coefficient Σ_μ(Cγ_μ)_{(ij}(γ_μ)_{α k)}
against color ε. Color sign and Grassmann exchange sign
cancel under permutations of the three positions. Exact
Clifford Fierz checks (all 256 spin triples with α)
prove this coefficient zero. No omitted cubic spin term.

Integration by parts of the surviving fermion term yields
   −2∫ f e_α^T γ(D_μF)γ_μ X
   −2∫ (∂_μ f)e_α^T γ(F)γ_μ X .
The Clifford triple product decomposes into antisymmetric
triple plus single gamma deltas. Covariant Bianchi kills
the antisymmetric triple; exact remainder
   γ(D_μF)γ_μ = −(D_μF_μν)γ_ν .
Thus the first integral cancels the gauge exponent.
The second is EXACTLY
    q_f I = − S_{μα}(∂_μ f),    S_μ=γ(Fraw)γ_μ X .
This is the native raw supercurrent of Charges with
correct sign. Localized q_f vector field has zero
formal superdivergence: V variation depends only on X,
X variation only on V; at this perturbative order
no Jacobian term. On gauge-invariant sources the ordinary
tree change-of-variables Ward therefore gives
    <S_μ(∂_μf) O> = <q_f O>
with original sign. A gauge slice or BRST description
must preserve the invariant tree identity: gradients
drop in the full invariant variation, as established
by exact pure-gauge endpoint covariance companion.
Ghost/pure gauge first terms cannot alter the selected
pure-spin connected receiver. This is a classical/tree
identity, not a claim of a well-defined continuum
interacting integral or all-loop Jacobian.

For separated J,Z_v,X† profiles with f one near Z and
zero near X†, q_f X†=0. q0 Z_v from explicit covariant
connection =−2 g Xχ in canonical χ frame because
q0 V along p_v =+2χ_v (previous gamma row relation).
Multiplying by s_J and converting BF Qstar gives the
ordinary target ζhat/g=+1 from companion note. There is
no arbitrary fitting of a spin vertex coefficient.
The integrated first tree (one spin-gauge vertex and
one explicit covariant-derivative term) reproduces
this identity. Original ordinary separated UV/IR
one-vertex estimates and gauge row/path restoration
needed to pass a cutoff/local derivative to this
continuum Ward have their own scope.

Exact checker check_twist_comparison_Zv_ordinary_classical_Noether_dec29.py
SHA ad3613391ed285b8ac3c93c50f1de5c17c24130d98f610d147326f6b46e337a3,
output SHA 1d70a87ba1216e6bbc5ae767b11e827b75e887f1abbbeebe2bee993f2ab031db,
EXIT0. Checks Cγ symmetry, γ(F)C^-1 symmetry, 256
three-spin fully symmetric Fierz identities and the
Bianchi-reduced Clifford polynomial. The check is
not an interacting integration, finite cutoff Ward
remainder, relative physical ζ, ξ or score.
