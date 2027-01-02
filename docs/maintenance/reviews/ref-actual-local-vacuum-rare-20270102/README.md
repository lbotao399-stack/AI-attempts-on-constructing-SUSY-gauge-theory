# Actual fixed smooth intake: volume-uniform local vacuum flag and bounded scalar marker estimate

Reference #1639 target head 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608.
The physical law here is precisely the new fixed positive-type smooth c
chosen before the common physical sequence, with support below the fixed
Roof guard; not the old sharp intake. Use the physical massless gluino
and all-AP seam. This is a probability/multiplicative scalar mark
estimate, not a spinor source estimate, a per-step rare exponent, or a
T05/T13 completion.

## 1. The exact probability and extensive pressure inequality

Let N denote the fermion lattice side and the raw gauge lattice side be
2N. There are P=6(2N)^4=96N^4 positive unoriented-plane representatives.
For p one such face set s_p=||U_p-1||²=2-Re Tr U_p. Set c_1=c(1)>0.
For the fixed convolution of a nonnegative inversion-even real seed,
Haar Cauchy--Schwarz gives 0<=c<=c_1. The literal physical weight divided
by its flat maximum is

    w_rel(U)= exp(-beta/2 sum_p s_p) product_p c(U_p)/c_1.

Use beta=beta_bare>=0, not the shifted coupling zeta=beta+2kappa.
The pointwise physical oriented Pfaffian density P_f is the ratio of
standard Pf(C D) to standard Pf(C), equivalently the Berezin integral
divided by massIntegral N. On w_rel!=0, Regular(fermionLinks U)
follows from Paper.step03. Its second conjunct explicitly gives the
nonnegative *pointwise* Pfaffian ratio at m=0 (not only integrated
positivity). Paper.Partition.gluino_berezin gives the equality to the
actual Berezin density. The charge matrix is unitary (signed
permutation); the separated spectral sign and gammaFive have norm one,
hence ||D||<=1 by the overlap definition. The standard Pfaffian
determinant identity and |Pf(C)|=1 imply 0<=P_f<=1, including zero modes.
Outside w_rel support set the product density to zero; no assertion
about a sign on irregular fields is needed.

Define Z_rel=int w_rel P_f dHaar, and mu with this normalized density.
The earlier actual doubled-target radial lower proof
(ref-pfaffian-heat-jan02, §2, especially its final integral lower bound)
gives, for this fixed smooth c,

    Z_rel >= exp(-C_c N^4) (1+beta)^(-96N^4).                  (1)

Indeed that proof has B=4(2N)^4=64N^4 raw links, a real radial cube
coordinate dimension 3B, halfwidth g0/sqrt(1+beta), a uniform complex
Wilson resolvent estimate, real oriented Pfaffian ray average
exp(-C N^4), and on the cube c>=c1/2. The latter holds for any one
fixed positive continuous c, hence in particular our now fixed
convolution (constant g0 may depend on c but not beta or N). Its factor
exp(beta P)(c1/2)^P divided by the flat maximum exp(beta P)c1^P is
2^-P, absorbed into C_c. The fixed massIntegral has modulus one. This
does not use the branch limsup lower, a uniform interacting mass gap,
or positive pointwise density bounded away from zero.

Since w_rel P_f exp(beta sum s_p /4)<=1 pointwise, probability Haar
gives

    E_mu exp(beta sum s_p /4) <= 1/Z_rel.
    E_mu sum_p s_p <= 4 N^4(C_c+96 log(1+beta))/beta           (2)

for beta>0 by Jensen. These inequalities involve only the vacuum
probability. No division by P_f was used.

## 2. Exact even raw translation symmetry with the fixed AP seam

Literal Paper.Functional.fineSite is 2x+1 (odd in all four coordinates),
not 2x. Its pair of raw links goes from 2x+1 to 2x+3.
For arbitrary y on the N torus define the shifted raw field by
U'(r,i)=U(r+2y,i), so its two-link fermion field is the translate
V'(x,i)=V(x+y,i). Haar and the positive raw face Wilson/c product are
translation invariant.

The native Paper.Step02.hopping has sign e_i(x)=-1 exactly on the
outgoing link x_i=cut_i and +1 otherwise, with cut_i=floor(N/2). The
site permutation T_y acts by (T_y f)(x)=f(x+y). Therefore the translated
old hopping has e_i(x+y) rather than e_i(x). For each i define the
one-dimensional signs d_i(0)=1 and recursively

    d_i(a+1)=d_i(a) e_i(a)/e_i(a+y_i).

The product of the ratios over the N-circle is +1 (including N=1),
so this gives a periodic d_i. Set d(x)=prod_i d_i(x_i) and D_d the
diagonal real sign acting on all spin/color slots at x. Then
d(x)d(x+unitStep i)e_i(x+y)=e_i(x). It follows entrywise that

    hopping(cut,V',i) = S hopping(cut,V,i) S^{-1},
    S=D_d T_y.

The same holds after adjoint, and S commutes with onSpin(gammaFive)
and all constant onSpin operators. Wilson, hermitianWilson, sign
functional calculus and overlap therefore transform by this exact
conjugation. S is real orthogonal. C=onSpin(chargeConj) commutes with
it. Thus C D transforms by real congruence S(CD)S^T. Its Pfaffian
factor det S is +1: each sign d(x) is repeated on 12 slots, and each
site permutation is replicated on the same 12 slots (det-site^12).
This proves exact vacuum weight invariance including singular fields
without any inverse of the overlap. It is not an assertion about raw
odd translations, which need not preserve the two-link sampling grid.

For each plane i<j and fixed raw parity in {0,1}^4, all N^4 face
positions form one orbit of these even translations. Using
nonnegativity of all summands in (2), each individual face satisfies

    E_mu s_p <= 4(C_c+96 log(1+beta))/beta.
    mu(||U_p-1|| > t) <= 4(C_c+96 log(1+beta))/(beta t²).     (3)

The same bound for >= uses the identical Markov proof.

## 3. Actual local guard and scalar-only marked consequence

For any literal deterministic finite list H of raw positive faces,
including every negative query translated to its actual positive
predecessor/plane representative, let Bad_H be the union of the
individual threshold failures. Count *distinct physical face
identities* in the union, not numbered occurrences. Equation (3) gives
the bound min(1, |H| 4(C_c+96 log(1+beta))/(beta t²)), with no product
of probabilities or independence. The actual native startup
Location.Boot threshold is Timing.temp(log y)=Q/sqrt(y) with
Q=Timing.M(log y)=exp((log log y)²). On the already matched actual
bare band beta comparable y (the fixed finite kappa shift does not
change this), the bound is O(|H| log(y)/Q²), uniformly in N.
For every fixed polynomial-log cardinality bound |H|<=C (log y)^j,
this tends to zero faster than every fixed inverse power of log y.
This is **not** exp(-c Q²), nor any power of y^-1. The assertion for a
particular actual guard must verify its complete H meets that bound;
a dynamically selected owner is not a deterministic H unless all
potential true reads lie in the specified fixed local hull.

There is one direct normalized marked extension which does not
require a fermion minor bound. A genuinely multiplicative scalar
mark h(U) times the exterior unit, such as the bounded indicator of
one fixed local set of cutoff/key/flag queries, gives exactly

    |expectation(beta,c,h 1_Bad_H * 1)| <= ||h||∞ mu(Bad_H).

This follows using the original unit Berezin density, so the same
massIntegral, same Z_rel and no independent fit; the constant
orientation cancels. It remains valid for bounded products of scalar
queries and complex h. For example the actual smooth intake roof
flag itself is impossible on support by the earlier fixed-c result;
the finer moving startup threshold may fail, and (3) prices each
fixed local indicator of that event. This is a scalar marker and
does not estimate coefficients obtained by dividing by c at its
zeros, or an arbitrary separated K owner term whose absolute value
is not bounded relative to the original scalar density.

## 4. Remaining decisive normalized marked issue

For a genuine local gluino word F, the complementary Pfaffian can be
nonzero when the vacuum Pfaffian is zero. Even on invertible fields
the relevant contractions contain D^{-1}; no uniform small singular
value lower is available. One cannot multiply (3) by the absolute
coefficient bound of a Berezin word to get its *normalized* marked
rare estimate. A direct absolute integral would reintroduce the
extensive factor 1/Z_rel. Likewise the fixed-period compensated
lower via Branch.limsup is not a local density estimate and cannot be
used as though its constant were volume uniform. The true missing
input is a rooted comparison/local minor or all-state source bound
on the same solved physical history, with proper renormalized field
derivatives and changed masks. The exact all-state beam propagation
in the smooth mark evolution packet is a finite identity, not this
uniform bound.

Diagnostic verify.py checks the exact AP seam rectifier (all small
sizes, seam shifts, and actual link positions including wraps) and
the literal odd-site two-link shift. This is a finite index/sign
test, not a numerical verification of the full gauge measure or a
Lean proof.
