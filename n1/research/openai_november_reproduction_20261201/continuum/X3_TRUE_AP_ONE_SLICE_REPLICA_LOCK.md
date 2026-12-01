# A genuine polynomial AP replica-lock bound for one marked spatial slice

This supplies part of the conditional half-amplitude target in
x3_temporal_fast_pivots_and_replica_half_norm.md at the **actual near-pole
mass**. Lock a fixed finite set S of s spatial gauge links on one
interior slice per reflected half. At that slice insert a literal
one-slice linear coherent Majorana row (or any fixed-degree genuine
coherent contact pin with the corresponding bounded relative fiber
derivatives). This includes fixed-width magnetic clover marks supported
on that slice. It does not make the electric two-slice mark into a
multiplication, or include the multislab native high-travel box.
Gauge conditioning is strictly away from the cuts. The unmarked
propagation on both sides of the marked slot is at least \(\epsilon N\)
for a fixed \(\epsilon>0\) on the fixed-period configurations considered.
Use the original AP time closure, signed Wilson–Majorana mass cap
\([-1/2592,0]\), and \(\beta=4\log N/K\) for fixed \(K>0\), \(3\mid N\), \(N\ge36\).
No positivity of the fieldwise oriented Pfaffian is used.

The two collaborator inputs are the Direct Ward lane's
finite_mass_link_cut_gate.md and physical_local_casimir_moments.md.
The former's comparison is a pointwise exact full Fock density
comparison **before** applying the physical projector, so it is
available on the unconstrained kinetic Hilbert space. The latter
estimates normalized moments on the actual neutral AP trace.

## 1. The precise actual one-slice lock

Use the kinetic-centered transfer \(X=K^{1/2} A K^{1/2}\), \(A=vF_m\).
Let \(\mathcal P\) be the original compact Gauss projector,
\(X_{\rm p}\) the physical transfer, and \(Z=\mathrm{Tr}_{\rm p}X^N\).
The associated empty-link-cut comparison \(Y\) has
\[
     aY\preceq X\preceq bY,\qquad
 a=e^{-8\beta s}D^{-s},\quad b=D^s,\quad
 D=8^{12}e^{6/\alpha},\quad \alpha=2591/2592.
 \tag{1}
\]
The auxiliary Y removes only selected spatial-link dependence from
A and retains K. Thus Y commutes with each based Haar generator on
S as well as its Casimir; it preserves the full original neutral
projector. No replacement of the physical denominator is made.

At the stated slice \(g=U_S\in SU(2)^s\) is fixed. For an open
canonical row i (before its covariant contraction), let
\(\Phi_i(g)\) be its native open half-kernel conditioned at g,
divided by \(\sqrt Z\), with \(\mathcal P\) at the outer cuts.
Its Fourier coefficient against a normalized Peter–Weyl function
\(e_\ell(g)=\prod_{e\in S}\sqrt{\ell_e+1}\,D^{\ell_e}_{a_eb_e}(g_e)\)
is **exactly**
\[
 \widehat\Phi_i(\ell)=Z^{-1/2}
   X_{\rm p}^r\,\mathcal P K^{1/2}
     (\overline{e_\ell}\,A_i)K^{1/2}
       \mathcal P\,X_{\rm p}^q,\qquad r+q+1=N/2.              \tag{2}
\]
Here \(A_i=vF_m[e_i]\) is the actual coherent insertion
\(c_iF_m\) or \(F_m c_i^\dagger\) times v, with its original
placement and phases. The formula uses integration at the actual
slot; nothing is projected to a singlet between an open row and its
gauge coefficient. Square roots on an unmarked far half-link, if
needed, are those of the same positive transfer and only change
the value of r or q by a half step. The complete reflected
kernel is the Hilbert–Schmidt adjoint. Formula (2) is for fixed
cutoff: smooth compact kernels give HS-valued smooth dependence
on the locked link variables. For a spatial mark with bounded
gauge-dependent coefficients supported on S the row decomposition
is then used *after* the Gram bound.

Write \(C_e\) for the one-link Casimir and
\(c_\ell=\ell(\ell+2)/4\). We aim to bound the **actual** diagonal
\(\sum_i\int \|\Phi_i(g)\|_{\rm HS}^{2}dg\), i.e. use \(\rho=1\)
in the earlier replica-lock formula. The most economical Fourier
sum here uses two powers of \(1+C_e\) per link. Their invariant
Haar integration by parts in the cut kernel of (2) yields
\[
 \prod_{e\in S}(1+c_{\ell_e})^2\,\widehat\Phi_i(\ell)
\]
as a fixed finite sum of terms
\[
 \frac{X_{\rm p}^r\mathcal P\,D_L K^{1/2}
      (\overline{e_\ell}\,\partial^d A_i)
       K^{1/2} D_R\,\mathcal P X_{\rm p}^q}{\sqrt Z}.          \tag{3}
\]
Each derivative word uses at most four based generators per
active link split between the two K kernels and the slice
density. Differentiation of the internal group argument of the
central kinetic convolution is a derivative at its outer
argument with the appropriate sign and order, by simultaneous
left invariance; it commutes with the central K. Use left
generators consistently for this Haar Fourier step (the full
source placement is the prescribed \(A_i\)). No signs are
dropped except in bounding the absolute norm of (3).

## 2. Uniform local fiber derivatives, all occupations retained

For every fixed word d in these active links,
\[
 \|A^{-1/2}(\partial^d A_i)A^{-1/2}\|
 \le C_{s,d}(1+\beta)^{|d|}.                                \tag{4}
\]
Reason: at a base configuration \(g_0\), vary only its s
links in bounded local Lie coordinates. The hopping change of
b and of the pure annihilator quadratic coefficient has row
and column support in the finite union of their endpoints,
independent of the full lattice dimension. In the original
canonical factorization \(F_m=e^{R}M_b e^{R^\dagger}\),
\(M_b=\det b\,\Gamma(b^{-1})\), the normalized relative
occupation factor is exactly \(\det(\Sigma)\Gamma(\Sigma^{-1})\)
with \(\Sigma=b_0^{-1/2} b\,b_0^{-1/2}\). Its nontrivial
part acts in a fixed at most \(12s\)-dimensional one-particle
subspace after the fixed \(b_0^{-1/2}\) congruence. The entries
and all fixed derivatives of this finite block are uniformly
bounded at \(g_0\) by the uniform b inverse bound. Equivalently
extend the nearby Lie coordinates to a fixed-size complex
polydisk (size depending on s), where \(\|\Sigma-I\|\le1/2\).
All Fock exterior occupation factors outside this subspace
are identities, so their derivatives introduce no volume
loss. The pure pair shears commute with their pure
derivatives. After the fixed occupation congruence, their
differences and derivatives have bounded rank and trace norm;
the CAR quadratic bound controls all fixed derivatives of the
relative exponential on the full Fock space. The adjoint shear
uses the conjugated coefficients in the real chart and the
same fixed derivative bound. These two arguments give (4)
for F. The exact literal linear pin \(c_i F\) or \(F c_i^\dagger\)
has the same estimates by its independent normalized CAR
bound in the canonical fiber. A truly complete local
coincident contact pin must first be combined in its coherent
map; it is not a product of relative dressed pins.
The spatial Wilson factor contributes at most a constant
times \((1+\beta)^{|d|}\), since the varied action includes
only finitely many plaquettes per varied link. This proves (4)
uniformly in all other background links without assuming a
fixed-field Wilson Dirac gap. A bare odd charge is allowed
between the open coefficients in (3); physical Gauss
projection is retained at both ends.

By the polar of \(A^{1/2}K^{1/2}\),
\[
 K^{1/2}(\overline{e_\ell}\,\partial^d A_i)K^{1/2}
         =X^{1/2} V X^{1/2},\qquad
 \|V\|\le C_{s,d}(1+\beta)^{|d|}\|e_\ell\|_\infty .
\]
All these statements are on the full gauge/Fock Hilbert space
before contraction with the neutral boundary states.

## 3. A true physical derivative trace estimate and the locked bound

For a based derivative word D with \(d_e\) generators at link e,
define \(W_D=\prod_e(1+C_e)^{d_e/2}\). Since Y commutes with each
generator, \(D YD^\dagger\preceq W_D Y W_D\) on the common
spectral form core, from the one-link norm bound in each
representation. By (1),
\[
       D X D^\dagger \preceq (b/a) W_D X W_D .
\]
Thus for \(p_L=N/(r+1/2)\), compare squares by form min–max
after projecting physical outer legs:
\[
 \|X_{\rm p}^r\mathcal P D X^{1/2}\|_{p_L}
 \le (b/a)^{1/2}
       \|X_{\rm p}^r W_D X_{\rm p}^{1/2}\|_{p_L}
 \le (b/a)^{1/2}Z^{(r+1/2)/N}
       [\omega(W_D^{N/r})]^{r/N}.                           \tag{5}
\]
The second step is Schatten Hölder followed by ALT on
\(X_{\rm p}^r W_D\) with exponent \(N/(2r)\ge1\).
The same bound on the right follows by adjoint and q.
The unbounded derivative statement can be obtained by closed
Schatten extension of the bounded form estimates on the
spectral cores; all needed Casimir traces are finite by the
physical moment theorem. Crucially the W commute with
\(\mathcal P\), whereas the individual D words need not.
Thus no dimension-only comparison of a separately charged
thermal partition enters (5). With \(p_R=N/(q+1/2)\),
\(1/p_L+1/p_R=1/2\); all factors of actual Z cancel against
the \(\sqrt{Z}\) in (3).

Let \(k_0=\lceil 2/\epsilon\rceil+1\), and take
\(M=\omega(\prod_{e\in S}(1+C_e)^{k_0})\), bounded polynomially
by the Direct Ward physical Casimir moment (same m, same Z).
For every (3), \(M\ge1\) and the fractional powers in (5)
are bounded by \(M^{(r+q)/N}\le M^{1/2}\). Therefore
\[
 \|\widehat\Phi_i(\ell)\|_{\rm HS}
 \le C_s(1+\beta)^{4s}(b/a)M^{1/2}
       \prod_{e\in S}\frac{\sqrt{\ell_e+1}}{(1+c_{\ell_e})^2}.
                                                               \tag{6}
\]
The dimension factor squared has multiplicity
\((\ell_e+1)^2\); the resulting one-link sum
\(\sum_{\ell\ge0}(\ell+1)^3/(1+c_\ell)^4\) converges.
Operator-valued Parseval now pays the actual fixed-slice lock:
\[
 \sum_i\int\|\Phi_i(g)\|_{\rm HS}^2dg
 \le C_s d_{\rm src}\,(1+\beta)^{8s}(b/a)^2 M.                 \tag{7}
\]
Here \(d_{\rm src}\) is the finite number of native one-slice
rows, or a known polynomial row count to which the same
uniform estimates apply. This is \(N^{O_{K,\epsilon,s}(1)}\)
in the original signed normalized model, including near-pole
negative mass, without a Euclidean Dirac inverse bound.
Equation (7) also bounds the op-TV of the corresponding
two-box conditional cofactor by the actual AP Gram factorization.
The derivative, compact tilt and Parseval statements refer
to a true AP norm, not a bare or pure reference pressure.

## 4. Exact gap to the desired growing-box high-travel norm

All selected link coordinates in (2) occur on the one
native slice between two macroscopic empty collars. In the
soft high-travel packet the probe uses many adjacent slices,
including temporal links and backtracking gauge words.
Treating that probe as several copies of (7) would put
\(\epsilon=O(1/N)\) on its internal gaps and increase both the
active links and the needed Casimir orders; the resulting
bound does not pay \(N^{-Q}\). Even on a single large
simultaneous slice, the explicit \(e^{16\beta s}\) from the
cut comparison in (7) blows up when s grows polylogarithmically.
Thus the pointwise lock has been proved for true bounded
local one-slice marks, not for all of the native high-travel
path. It shows an exact way to pay the same-mass conditional
cofactor norm when the boundary probe can be reduced to
**fixed structural complexity per supported physical slot**.
To get a nonzero massless odd norm, one still needs either
a low-Schur mixed lower bound on such local probes or an
improved control/compression of the growing path so as to
retain this type of normalized lock. Nothing here infers
a nonzero overlap or score improvement.
