# An actual heavy Wilson--Majorana gauge-marginal diagonal reflection counterexample

Issue #300 D06 / PR #303 input 0cd2d3ce88e3c113ecedaaa5f14d15549c02434d; human Renko6626; native ChatGPT Astra fresh_scope_audit, independent proof_audit, parent exact replay and analytic tail. No Codex. This is an actual normalized gauge-only negative reflected Gram, not a fixed-background fermion contraction or an auxiliary Gaussian counterexample. Its regime is **finite cutoff, beta=0, sufficiently large positive bare mass**, not the running strict-subpole negative mass, Ward-tuned continuum or D06 no-go.

## Geometry and the actual original law

Use the Wilson conventions and oriented Pfaffian of thermal_obstruction.md: even isotropic N>=6, original spatial P / temporal AP, V=N^4, one adjoint Majorana, D=d I-H, d=m+4, H=sum_mu(P_mu^- T_mu+P_mu^+ T_mu^dagger), P_mu^±=(I±gamma_mu)/2. Each paired shift is unitary on its two orthogonal spin blocks, so ||H||<=4. Put t=d^-1. At beta=0 the unnormalized gauge law relative to original product fundamental Haar is, up to its fixed onsite factor,
```
w(t,U)=Pf(C(I-tH))/Pf(C)
      =exp[-(1/2) sum_{n>=1} t^n Tr H^n/n],  |t|<1/4.      (1)
Z(t)=int w(t,U) dHaar(U).
```
The equality follows from the Pf-square identity and the analytic log determinant, oriented at w(0,U)=1. For real 0<t<1/4 the gapped gamma-five-Hermitian Wilson matrix keeps the positive onsite Majorana quotient (as in thermal_obstruction.md), so Z(t)>0. This is the full original integrated law, with neither a lift nor quenching. The AP signs are kept in H even though the leading paths below are purely spatial.

Let theta interchange spatial axes 1,2, with diagonal time depth k=x1-x2 mod N. The half link algebra is the one used in diagonal_boundary_kernel.md: strict-plus depths 1,...,N/2-1, links with a strict plus endpoint not reading any strict minus endpoint; shared links B have both endpoints on a cut. Root at 0 on the pointwise fixed cut. Let P be the oriented plaquette walk
```
+e1, -e2, -e1, +e2
```
(root, depths 1,2,1, root), and Q=theta P the walk +e2,-e1,-e2,+e1. The two plaquettes share exactly the root vertex and **no link**. Each plus edge has a strict plus endpoint; no B link enters. N>=6 ensures neither plaquette reaches the second cut and avoids identification of edges/other vertices. Set F(U)=chi_Ad(U_P)=tr Ad(U_P) real, and theta F=chi_Ad(U_Q). These are genuine bounded gauge-invariant half observables, |F|<=3, with the common root touching the diagonal plane. The centered test F-E_t F belongs to the same half algebra.

## Leading Haar coefficient, with all eight marked links retained

For an ordered product of hopping words in the expansion of (1), any term in int F theta F with a missing one of the eight distinct plaquette edges integrates to zero: the character contains one adjoint matrix (or transpose) of that independent Haar link, whose matrix mean vanishes. Thus at least eight hopping steps are necessary. Likewise int F w has no degree <4. At the minimal degrees every marked undirected edge appears exactly once and no unmarked edge is available. Spin projectors are unchanged by gauge integration; path color products retain their actual orientations.

For a single plaquette, for either orientation the unnormalized Clifford trace of the ordered (I±gamma_mu) factors is -8, giving -8/2^4=-1/2. The four cyclic start positions cancel the length4 factor in (1). Both orientations contribute; since the adjoint character is real, the term in log w is +t^4 F/2, and the Haar squared character mean is one. Thus
```
N_P(t)=int F w=t^4/2+O_N(t^6),  N_Q(t)=t^4/2+O_N(t^6).   (2)
```
All odd degrees vanish: even N makes the lattice bipartite, so every closed hopping path has even length, AP sign or not.

At total degree8, any product of closed walks restricted to the eight marked edges is either exactly a pair of length4 cycles, or one connected Euler tour of the figure-eight graph. In fact every vertex other than the root has degree two, forcing traversal of a full plaquette before returning to the root; no extra walk or repeated edge is possible. In log w the connected tours are the four orientation pairs P^{±},Q^{±} concatenated in that order, with eight distinct cyclic start positions per pair (the two root departures are distinct). These cancel the 1/8 in (1). Different ordering Q then P is one of the cyclic shifts, not an extra factor.

For the four orientation pairs, in the order (P,P^{-1}) by (Q,Q^{-1}), direct expansion of eight unnormalized Clifford factors gives
```
[ 64  -32 ]
[-32   64 ].
```
The summed sign can also be verified directly: for anticommuting involutions A,B, the plaquette word (I+A)(I+B)(I-A)(I-B)=-2I-2A+2B+2AB and its reverse with A,B interchanged sum to -4I. Each single trace is -8 and the two orientation sums for P and Q multiply to 16I, of trace 64. All signs can be simultaneously inverted to match the forward projector convention without changing traces, because only even Clifford monomials have scalar trace. The total projector trace is 64/2^8=1/4. These values are checked by the accompanying exact Clifford code and Lean reduction, not inferred from a spinor continuum model.

Under independent link Haar, the holonomies A=U_P, B=U_Q are independent Haar SU(2), even with a common root (they have disjoint integration links). For the irreducible real adjoint representation R(A), Schur orthogonality gives int chi_Ad(A) R(A)^±1 = I_3/3: the integral is scalar by conjugation, and its trace is the character-square integral 1. Consequently for each orientation pair
```
int chi(A)chi(B) tr[R(A)^±1 R(B)^±1] dA dB = tr[(I_3/3)^2]=1/3.
```
The connected log coefficient from (1) is therefore -1/2 * (1/4) * (1/3) = -1/24. This is an actual finite gauge integral.

The disconnected contribution at degree8 is +1/4, from the product of the length4 log terms; the two possible orderings cancel the 1/2! in the exponential. Accordingly
```
N_PQ(t)=int (theta F) F w = (5/24)t^8+O_N(t^10).
Z(t)=1+O_N(t^2).
```
All omitted terms respect bipartite parity. The normalized centered reflected Gram has numerator Z(t)N_PQ(t)-N_P(t)N_Q(t), with denominator Z(t)^2. By (2) the disconnected coefficient cancels, leaving
```
<E_t[(theta F-E_t F)(F-E_t F)]>
  = -t^8/24+O_N(t^10).                                   (3)
```
Here E_tF=E_t theta F by exact spatial reflection symmetry; equivalently use the separate two means. Reflection symmetry of the original Pf quotient also follows by geometric spin conjugation of H (and the continuous onsite orientation), with the temporal AP seam unchanged. Formula (3) is negative for all sufficiently small positive t.

## Explicit finite error certificate (conservative)

Let t0=1/8 and M0=2^(6V). Uniformly on the complex circle |t|=t0, the Pf-square identity and ||H||<=4 give |w(t,U)|<= (1+4t0)^(6V)<=M0. Therefore the analytic numerator L(t)=Z(t)N_PQ(t)-N_P(t)N_Q(t) is bounded by M=18 M0² on that circle. Cauchy's coefficient bound, the exact leading result and even parity give for 0<t<=t0/2
```
|L(t)+t^8/24| <= 2 M (t/t0)^10.
```
In particular choose 0<t<=min(t0/2, sqrt(t0^10/(96 M))). Then the error is at most t^8/48 and L(t)<=-t^8/48. Since 0<Z(t)<=M0,
```
E_t[(theta F-E_t F)(F-E_t F)] <= -t^8/(48 M0²) < 0.        (4)
```
This bound is extremely conservative and is not cutoff-uniform. For every fixed admitted t with strict negativity, continuity in beta (finite compact integral and positive heavy-mass denominator) also gives an interval of small nonnegative beta with negativity. No beta running or negative-mass conclusion is inferred.

## What this excludes

The *gauge-only marginal itself* need not satisfy exact diagonal site reflection positivity, even when its original Majorana weight is strictly positive. The witness is a gauge-invariant plaquette character in the genuine half algebra, not a gauge-variant diagnostic or an unintegrated fixed-field fermionic polynomial. It does not involve the second twisted torus cut. This rules out simply invoking diagonal pure-Wilson reflection positivity for the integrated sea at arbitrary regulator parameters.

This is a finite heavy-mass, beta=0 (or its small fixed-beta neighborhood) counterexample only. It does not establish negative Gram for strictly buffered physical qpoly smears, for the strict-subpole running regime, or for actual tuned continuum SYM. It says nothing against axial RP. The conditional borderline angular theorem still requires actual diagonal line measures and UV bound; asymptotic positivity of the physical scalar family remains a separate possible route. No new G-series global obstruction or milestone score.
