# Exact source of the flat A0/Atr stationarity and dual cancellation

Scope: original November primary pp54–59,68–73, Eqs8.9–8.23,
8.33–8.36 and actual terminal remote Lemma10.8. This source uses
the actual covariance of the original block filter, not a freely
fitted Gaussian. Exact primary PDF sha256:
1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24.
Still conditional on the actual original uniform symbol envelope
(8.5)–(8.14), the exterior lift metric (8.30)/(8.32), and the
complete selected curved row generation. No U13 grade.

## 1. One actual primitive response, including longitudinal part

Start at real p≠0 in the actual input/output alias roster. Set
c=L^(-4), G_l the actual input diagonal transverse covariance
(8.9)/(8.10), G0=κ^-1 I+c Σ_l f_l G_l f_l†, q_l and q0 the
actual fine/coarse gradient symbols. The original cochain relation
f_l q_l=b_l q0 follows from (8.2)/(8.3) including literal b.
For each fiber define ρ=q†G^-1 q and
K=G^-1−G^-1 qρ^-1 q†G^-1. The primary has scalar ρ for one
color component and identical color copies; the finite strict
lemma handles a rectangular q and inverse ρ without commuting
matrix factors. In particular Kq=q†K=0,
GK=I−qρ^-1q†G^-1 and KG=I−G^-1qρ^-1q†.
By the entry calculation (8.12), with H_ij=(G_i G_j ρ)^-1 and
d1 a_ij=q_i a_j−q_j a_i, this precise K is d1†H d1.
No inverse at the singular p=0 is used.

The actual scalar G_*=(Σ_i G_i)/4 is positive here, principal
b0 nonzero. Put E_l=conj(b_l)G_{*,l}/Σ_j|b_j|²G_{*,j}; then
Σ_l b_l E_l=1 exactly. For Λ=ρ0^-1 q0†G0^-1 define the actual
A0,l=c G_l f_l† K0+E_l q_l Λ.
The first strict identity derives Σ_l f_l A0,l=I−κ^-1 K0.
The second uses q_l†f_l†K0=conj(b_l)q0†K0=0, hence
K_l A0,l=c f_l†K0. This is exactly (8.16): physical counting
adjoint Q1* carries c in its alias direction (the reciprocal
L⁴ in the reverse adjoint). No extra choice of gauge field.

## 2. Actual removal of apparent poles and original dual response

Use primary (8.14) bounds for nonprincipal l, and (8.17)
G0,i=a_i^{step}/s0+R_i, Ghat0,i=s0 G0,i.
Let Sh=Σ_{l≠0} b_l b_l* G_{*,l},
v=b0 b0* Ghat_{*,0}+(s0/L²)Sh. The literal scalar normalization
denominator after multiplication by s0/L² is v. On the enlarged
real cube the first piece is bounded below and second nonnegative.
A Cauchy derivative estimate on smaller complex cube yields
nonzero v with fixed width, same for each Ghat0,i and h0=ρ0/s0².
The same actual covariance supplies all three. No pointwise
division by s0 at its complex zeros.

Insert the actual K0 formula in A0. For each coordinate the only
possible external pole is (E_l−C_l,i)/s0 with
C_l,i=c b_l* G_l,i e_i,l e_i,l*/G0,i.
For l=0 directly
C0,i=b0^-1(1−s0 R_i/Ghat0,i),
E0=b0^-1(1−s0 Sh/(L²v)).
Their difference quotient is the regular
b0^-1(R_i/Ghat0,i−Sh/(L²v)).
For l≠0 the quotient equals
b_l* [G_{*,l}/(L²v)−c G_l,i e_i,l e_i,l*/Ghat0,i].
This is precisely (8.18), hence the pole is removed on the
ENTIRE complex zero set, not only real p=0. The diagonal term
similarly uses 1/G0,i=s0/Ghat0,i. With primary filter/covariance
bounds the principal alias is O(L^-1), equals L^-1 I at p=0;
nonprincipal O(L^-1 ω_J(l)/(1+|l|)). All nonprincipal entries
retain b_l* factor, hence vanish to order J in each nonzero-index
coordinate. Fine forward/backward differences of order v≤J−2
gain ((1+|l|)/L)^v. Residue phase is bounded on fixed complex
width since displacement inside a cell is O(L), k_l Im=Im(p)/L.
Alias sum converges by product ω_J(l) and each exponent ≥2.
Periodic reciprocal overlaps permute the same roster, by analytic
identity the regular full residue kernel is periodic. Shift
contour by fixed imaginary distance to obtain actual exponential
Fourier row moments; counts reverse columns via L⁴ residues.
Thus stationarity holds at harmonic p by analytic continuation,
not evaluation of the meromorphic summands individually.

For curvature form d0=d'1 and actual G0,H0 define
Π=H0 d0 G0 d0†. Because K0=d0†H0d0 and d0 q0=0,
d0†(I−Π)=0 and (I−Π)H0d0=0; hence Π²=Π.
The actual dual alias (8.20) is
T_l=c [H_l d_l G_l f_l† d0† + Y_l f2_l†(I−Π)],
Y_l=c b_l b_l* ρ0/ρ_l. There are TWO c factors in the
complement term; the Lean definition will use literal inner Y_l
with the outer c retained. It is important not to discard the
complement term. The adjoint cochain f2_l d_l=d0 f_l implies
d_l†f2_l†=f_l†d0†. Then d_l†T_l=c f_l†d0†, using
q_l†f_l†d0†=0. Also T_l H0 d0=H_l d_l A0,l, by d_l q_l=0.
Exactly (8.21) with same A0 and actual H/H0.

Primary (8.22) cancels the apparent principal pole of T.
Here write H_f for principal fine evaluation H_0, H_c for
coarse H', s_c for coarse s', and Ghat_c for coarse Ghat'.
Then exact visual primary PDF p58 gives
c Y_0 [f2,0† H_c f2,0]_ij = [H_f]_ij
 × a_i^{step} a_j^{step}/(Ghat_c,i Ghat_c,j).
Indeed Y_0=b0 b0* h'/h_f and two line factors of f2,0 plus
c Y0 give c (b0 b0*)² e_i e_i* e_j e_j* after h cancels.
Define H_delta=(H_f−c Y0 f2,0† H_c f2,0)/s_c. It is analytic:
entry [H_f]_ij (R_i Ghat_c,j+a_i^{step}R_j)/
(Ghat_c,i Ghat_c,j), because Ghat_c=a^{step}+s_c R.
The explicit regular expression is
T0=c Y0 f2,0†+
 (H_delta f2,0^-1 d0 Ghat_c−H_f f2,0^-1 d0 R0)d0†.
This follows from d_f,0=f2,0^-1 d0 f1,0 in primary ordering
and c f1,0 G_f,0 f1,0†=G_c−R0.
This expression is O(L^-2), harmonic value
L^-2 I. Nonprincipal terms are regular and O(L^-2 ω_J(l)/(1+|l|))
with the same high-order zeros. These are direct formula checks
under the primary (8.5)–(8.14) and metric bounds, not a new
fitted T. The same contour kernel calculation gives T* d1=d0 Q1,
T H0d0=H d1 A0 on whole torus, with physical alias adjoint.
For Ψ=H^-1 T H0, its aliased difference quotient retains zeros:
principal q_l,i/q0,i=e_i,l^-1=O(L^-1), nonprincipal denominator
has only p_i=0 on the thickened cube (<2π) and b_l* vanishes
to order J there. Cauchy analytic division coordinatewise on
smaller cube gives |α|≤J−2 weighted row bound
C_J L^-2−|α| for Ψ_α and identity ∇_f^α Ψ=Ψ_α∇_c^α.
No inference about nonflat curvature kernel from scalar row bound.

## 3. Tree correction and actual remote cancellation

Original (8.35) Qr=Q1+d'_0ψ, and actual fixed-root gauge derivative
Qr d0=d'_0 r (r restricts site potentials to coarse roots).
For same admitted selected actual tree, define φ_x=−ψ_y(A0 c)
minus signed tree path sum of A0 c from Ly to x. This path sum
makes (A0c+d0φ) zero on every tree edge: difference of the
rooted path sums along that edge is its oriented A0 link value.
At root rφ=−ψ A0. Thus Atr=A0+d0φ obeys
Qr Atr=Q1 A0, d1 Atr=d1 A0, K Atr=Q1* K0=Qr* K0
because d'_0†K0=0. This is (8.36) for every actual tree, not
just axial averaging with a preferred tree. Physical counting
scalar cancels in the correction on both adjoints. Tree length
≤4L and A0 row C_J/L, ψ row C_J L, yield Atr weighted row
C_J at fixed output rate; derivative after d0 fixed shifts.
Same actual cover row periodization preserves identities.

Actual doubled metric J†J=Htilde, J'†J'=Htilde'. Primary
(8.30)/(8.32) and Htilde d1=H d1 imply
M_f=J Htilde^-1 T J'†,
M_n=κ^-1/2 d0†J'†, hence M_n†=κ^-1/2 J'd0,
M_f† J d1=J' T† d1.
Therefore M†(J d1,−√κ Q1)^T=
J'(T† d1−d0 Q1)=0 and √κ M_n†=J'd0, exactly (8.34).
Visual PDF p69 confirms both square roots; text extraction omitted
one radical. The mixed row uses −√κ Q1.
M J'd0=(J d1 A0,κ^-1/2 K0)^T and N J'd0=0 rely on
J'†J'=Htilde', Htilde'd0=H0d0, T H0d0=H d1 A0,
Htilde^-1 Hd1=d1, d2d0=0 and projection complement.
The exact doubled Gram M†M+N†N=I needs primary positive exterior
factorization (8.30)/(8.32); not proved merely by the cancellations.

This supplies the actual literal Eq8.16/8.21/8.34/8.36 algebra and
its source-level analytic extension. The previously frozen remote
mean residual formula uses these at the actual copied coarse
log input B_ext, with physical a_lin=Atr−Tcp B_ext and exact
actual Qr Atr=B_ext−κ^-1 K0 B_ext. It still requires actual
Lemma10.8 local coefficient differences and true source envelope,
along with the selected windows/gap and original generated
curved guard/seed/whole signed joined array at every stage.
No inference of actual marked/vacuum relative normalization or
existence of complete integrated history. No grade.
