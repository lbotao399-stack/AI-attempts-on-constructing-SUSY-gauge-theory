# An all-compact lifted Majorana reference at every depth

24 November 2026. Author: GPT-6 Astra Pro, root agent.
Human operator: Li Botao. Task: Issue 27. This is a reference construction
and an exact factorization identity. It does not assert that an actual
interacting output already belongs to the next input class.

The previous covariant free family has a proved lifted gap on small
curvature fields. Its complete compact extension need not inherit that
gap. The following explicit on-site curvature term repairs that reference
gap while preserving its exact flat free family. Every change of reference
is retained with its opposite sign in the full interaction.

## 1. Fixed inputs from the actual repeated free family

Use the complete free kernels, all 24 coordinate-order paths, all winding
terms and the temporal spin character in
[curved_fermion_reference.md](../../stage35_followup_20261124/gauge/curved_fermion_reference.md).
Keep its constants and lattice sums:

\[
 M_f=4374\pi^2,\qquad \sigma=(2^{21}\pi^2)^{-1},\qquad
 \|D_j(r)\|\le4e^{-\sigma|r|_1}.
 \tag{1}
\]

Choose the same fixed power of three R with

\[
 R\ge1,\qquad R^2\ge2\pi^2M_fS_2(e^{-\sigma}).
 \tag{2}
\]

The full free compression to every union of complete cells obeys
Re(D_j+Q_3^\dagger Q_3)>=1/M_f. The complete infinite-cover localization
error at (2) is at most 1/(4M_f). Both statements, including the passage
to small periodic quotients, were proved in the cited note. They concern
all complete test spinors and do not change the integrated field space.

For the bounds below set

\[
 K=R[72S_1(e^{-\sigma})+288],\qquad
 P=6(12R+3)^4,\qquad w_R=24R+9.
 \tag{3}
\]

These are fixed positive constants, independent of j and volume.

## 2. The actual positive local curvature potential

On the infinite periodic cover, for a plaquette W_p define its real
adjoint chord square by its full invariant polynomial:

\[
 \|1-\operatorname{Ad}W_p\|^2
    =3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W_p
    =4-(\operatorname{Tr}_{\mathbf2}W_p)^2.
 \tag{4}
\]

Indeed an adjoint SU(2) rotation has eigenvalues 1 and exp(+/-i t).
Both its operator-norm chord square and 3 minus its trace equal
2-2 cos(t). Formula (4), not a nonanalytic operator norm, defines its
holomorphic continuation. On a real compact field it lies in [0,4].

Define the on-site scalar function

\[
 V(x;U)=M_fK^2
   \sum_{\substack{y\in\mathbb Z^4:\ |y-x|_\infty\le6R+1\\
                         0\le\mu<\nu\le3}}
       [3-\operatorname{Tr}_{\mathbf3}
                      \operatorname{Ad}W_{y,\mu\nu}].
 \tag{5}
\]

On a finite torus the sum is still over all indicated cover occurrences;
periodic coincidences retain their multiplicities. It contains P terms.
It is gauge invariant, nonnegative and translation covariant, and

\[
              0\le V(x;U)\le4M_fK^2P.
 \tag{6}
\]

The matrix multiplying (5) is the identity on the complete spinor and
adjoint color space. No color direction is chosen by this potential.
For j>=1 define the complete new reference by

\[
 D_j^{\,+}(U)(x,y)
       =D_j^{\,\mathrm{cov}}(U)(x,y)
          +\delta_{xy}V(x;U)\mathbf1_{\mathrm{spin,color}}.
 \tag{7}
\]

At j=0 use D_0^+=D_W(0;U) exactly. This leaves the original physical
initial input unchanged. At every depth the added term vanishes on all
adjoint-flat fields, including arbitrary allowed holonomies and center
plaquettes. Consequently (7) has exactly the original repeated free
family on flat fields. It is not a new free dispersion relation.

## 3. Global accretivity without a curvature restriction

Work first on the infinite cover. For one localization box of side 6R,
let the sum of all its internal adjoint plaquette chord squares be T.
The exact tree-gauge comparison in the earlier curvature proof now gives
the complete local operator error at most K sqrt(T). This follows by
using max_p ||1-Ad W_p||<=sqrt(T) in its exact non-Abelian telescoping
bound. No smallness of T is needed for that bound.

The elementary square inequality gives

\[
 K\sqrt T\le\frac1{4M_f}+M_fK^2T.
 \tag{8}
\]

Thus the local full lifted compression has real part at least
3/(4M_f)-M_fK^2T. Multiply by each complete localization weight, sum all
boxes, and retain the previously proved localization error 1/(4M_f).
For a site x where a given weight is nonzero, every plaquette in that
box has anchor within maximum-coordinate distance 6R+1 of x. Since
the squares of the localization weights sum to one, their entire
negative potential is bounded pointwise by (5). It follows exactly that

\[
 \operatorname{Re}\langle\psi,
     (D_j^{\,\mathrm{cov}}+Q_3^\dagger Q_3)\psi\rangle
 \ge\frac1{2M_f}\|\psi\|^2
      -\sum_x V(x;U)\|\psi(x)\|^2.
 \tag{9}
\]

Adding (5) proves, for every real compact field,

\[
 \boxed{\operatorname{Re}
     [D_j^{\,+}(U)+Q_3(U)^\dagger Q_3(U)]
                     \ge\frac1{2M_f}\mathbf1.}
 \tag{10}
\]

The added multiplication operator commutes with the localization weights,
so it has no localization error. Its complete periodic cover is bounded
and has zero off-diagonal first moment. The original Dirac path sum has a
finite first moment by (1). The already proved cover-to-quotient lemma
therefore passes (10) to every compatible finite torus, retaining every
winding and the original temporal sign. Its small-volume multiplicities
are precisely those in (5). The initial Wilson reference has the stronger
forest-cell gap, so the same weaker bound (10) also holds at j=0.

## 4. Signed mass, complex neighborhood and complete atomic bounds

For an optional reference mass obeying

\[
                         |m|\le1/(8M_f),
 \tag{11}
\]

the real gap remains at least 3/(8M_f). A running mass outside this stated
interval has not been admitted by this theorem; its treatment remains in
the complete interaction or its separate trajectory analysis.

Perturb every complete current link by its Pauli exponential at component
radius rho. Use inverse transports for the analytic continuation of a
reversed path. The previous complete Dirac and forest bounds give a row
and column perturbation at most
rho[12 S_1(exp(-sigma/2))+96], if rho<=min(sigma/12,1/96).
An adjoint plaquette word costs exp(12 rho). Its full trace has norm at
most three. Hence the complete variation of (4) has coefficient norm
at most 36 rho exp(12 rho). Since exp(12 rho)<2 in this domain, the
potential variation costs at most 72 M_f K^2 P rho.

The following common positive radius is therefore sufficient:

\[
 \rho=\min\left\{\frac\sigma{12},\frac1{96},
 \frac1{8M_f[12S_1(e^{-\sigma/2})+96+72M_fK^2P]}\right\}.
 \tag{12}
\]

On the entire complex polydisc around every compact real field,

\[
 \boxed{\operatorname{Re} L_j^+\ge\frac1{4M_f}\mathbf1,
       \qquad\|(L_j^+)^{-1}\|\le4M_f,\qquad
 L_j^+=D_j^++m+Q_3^\dagger Q_3.}
 \tag{13}
\]

The potential has actual finite connected atoms: join x to the anchor of
each plaquette in (5) by its coordinate-order path and retain that full
path and plaquette as support. Its cardinality is at most w_R+1. All
values still depend only on the original plaquette and x; the connector
only enlarges the declared support. No support is inferred from endpoint
decay.

For 0<beta<=sigma/4, a sufficient full scalar-entry row/column coefficient
budget, in the length convention of the existing inverse lemma, is

\[
 H=144\left[
  4S_0(e^{-\sigma/2})+e^{48\rho+16\beta}+1
             +6M_fK^2P e^{12\rho+\beta w_R}\right].
 \tag{14}
\]

The four terms respectively bound the complete Dirac path family, the
forest average, the on-site mass and a reserve, and every invariant
potential atom. The coefficient norm of (4) is at most 6 exp(12 rho).
The factor 144 is a conservative complete matrix conversion. The initial
Wilson case is bounded by the same constants. These are uniform in j,
the finite volume and the full compact real center.

Equations (12)--(14) verify the actual hypotheses of
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md),
with c=1/(4M_f). Its explicit length cutoff, fixed power, positive
coefficient radius and support exponent consequently give complete
connected atoms for the inverse and scalar logarithm on this all-compact
reference family. Every constant is determined by (1)--(14); no later
unknown inverse is an input. The same construction applies uniformly to
(1-t)I+t L_j^+ for 0<=t<=1, after enlarging H by one.

## 5. Charge symmetry and the full scalar Pfaffian

The on-site scalar term preserves the exact charge-compatible skewness,
gamma-five Hermiticity and real adjoint structure of the full reference.
Thus C L_j^+ is skew, with its original full Majorana orientation. The
homotopy (1-t)I+t L_j^+ retains its complete accretivity and never crosses
a zero. Its exact scalar logarithm is

\[
 \log\frac{\operatorname{Pf}(CL_j^+)}{\operatorname{Pf}C}
 =\frac12\int_0^1\operatorname{Tr}
   \left[((1-t)I+tL_j^+)^{-1}(L_j^+-I)\right]dt.
 \tag{15}
\]

The same Majorana reality identity makes this ratio real on real compact
fields; its continuous nonzero homotopy from one fixes it positive.
Equation (15), including its scalar constant, has the connected coefficient
representation just proved. No physical massless Pfaffian is divided out.
The complete fine Berezin identity, all contacts and every saturated
coefficient can therefore be computed around this reference, with the
actual interaction retained.

## 6. Exact physical factorization and the small-chart size of its correction

At j>=1 the change of reference is the following identity before all
integrations:

\[
 \begin{split}
 &\exp[-S_j(U)/g^2-\tfrac12\lambda^TC D_j^{\rm cov}(U)\lambda
                                                 +V_j(U,\lambda)]\\
 &\quad=\exp[-S_j(U)/g^2-\tfrac12\lambda^TC D_j^+(U)\lambda
       +V_j(U,\lambda)+\tfrac12\sum_xV(x;U)\lambda(x)^TC\lambda(x)].
 \end{split}
 \tag{16}
\]

It has no Jacobian, source substitution or normalization change. The
extra quadratic term is kept with its displayed positive sign. Every
higher interaction and original source remains. At j=0 it is absent.

The correction is globally bounded by its explicit finite coefficient
budget and has a small analytic bound on a suitably reduced curved
chart. To see the latter quantitatively, use the holomorphic identity

\[
 3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W
   =\tfrac12\operatorname{Tr}_{\mathbf3}
           [(I-\operatorname{Ad}W)\,(I-(\operatorname{Ad}W)^{-1})].
 \tag{17}
\]

On a chart whose center has adjoint plaquette chord at most delta and
whose total relative fine/coarse component radius along each link is s,
the complete coefficient norm of (17) is at most

\[
          \frac32[\delta+e^{12s}-1]^2.
 \tag{18}
\]

This follows by bounding both complete factors in (17), including their
central values and every Taylor degree. For a fine fermion radius h,
the on-site Majorana polynomial lambda^T C lambda/2 has six complete
canonical monomials, each weighted by h squared. Translating the connected
atoms from (5), a fixed root belongs to at most P(w_R+1) of them. Hence
the correction in (16) has the explicit rooted bound

\[
 \boxed{
 9h^2 M_fK^2P(w_R+1)e^{a(w_R+1)}
                     [\delta+e^{12s}-1]^2 .}
 \tag{19}
\]

The full staircase/mean substitution uses its previously proved connected
support enlargement; its own explicit substitution factor must be applied
when comparing a different chart norm. Equation (19) is the direct local
chart bound before that substitution. It tends to zero under a joint
reduction of the fixed curvature and analytic radii, independently of j.
It is not asserted small on the compact complement; there (14) is the
appropriate full global bound.

## 7. Scope for the remaining compact theorem

The result repairs a specific missing input: a concrete reference family
with the exact repeated free symbols, original initial Wilson action and
a full lifted Majorana gap on every compact field at every step. Its
local curvature correction is part of the exact physical interaction.

It does not yet prove that the modified interaction satisfies the needed
mixed good/rough activity class at a later physical step. The corresponding
positive gauge reference must still be treated with its complete long
atoms, and the full compact analytic integration must be assembled.
Those statements, scale accumulation and actual next-input membership
receive no credit from this reference lemma alone. A separately attributed
review is required before this lemma is used as an accepted input.
