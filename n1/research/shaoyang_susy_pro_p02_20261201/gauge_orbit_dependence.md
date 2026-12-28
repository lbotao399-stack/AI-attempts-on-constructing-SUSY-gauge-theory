# Exact orbit dependence in the actual positive-mass current

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro,
`/root/endpoint_route`, P02 supplier contribution. This is an analytic
statement about the original finite Wilson–Majorana law and an exact
algebra replay. It is not an endpoint-sign certificate.

## Domain and immutable inputs

Use the original periodic SU(2) links, temporally antiperiodic adjoint
Majorana field, `3|N`, `N>=36`, `t=N/3`, `beta=4 log N`, and
`0<m<=1/2592`. In this positive-mass domain, use the original oriented
positive vacuum polynomial `pi_m(U)=Pf(C D_W(m;U))/Pf(C)`, and

`d mu_m(U)=Z_m^(-1) exp[-beta sum_p(1-tr U_p/2)] pi_m(U) dH(U)`.

The positive-mass restriction is essential to the probability-language
conclusions below. The algebraic equivariance identities themselves do
not require a positive signed source. No absolute Pfaffian is substituted.

Read sources:

1. PR #247, `6cdea086509eac8902e4d9802f6fa7638901c949`,
   `n1/research/shaoyang_b08_endpoints_20261201/inputs/original_condition.md`,
   Sections 1–2: original full sources and readouts.
2. PR #223, `c9db87beb60f435f279905616445aeb4fd897132`,
   `n1/research/cliff40_20261126/15/b08_ordered_current_20261129/physical/inputs/current_and_ward.md`,
   equations (2), (4): original Wilson matrix and four-leaf clover.
3. At the same #223 pin,
   `n1/research/cliff40_20261126/15/b08_joint_haar_block_20261129/conditional/joint_conditional_haar_identity.md`,
   equations (6)–(7), (13)–(14): bare charged centering and the fact that
   the contracted payload remains; original full-current normalization.
4. At the same #223 pin,
   `n1/research/cliff40_20261126/15/b08_canonical_current_20261130/complete_electric_column_and_cut_rate.md`:
   actual complete current `c2(t)>0`, both source orders and thermal arcs.

The new content beyond #221/#223's warning is an exact orbit covariance,
an original-lattice almost-everywhere rank theorem, and the sharp
conditional correlation constant **one**, with an actual-current witness
that the covariance cannot be discarded. No clover-power counterexample
is repeated.

## 1. The complete source coefficient and complete cofactor payload

Fix a sink site x on slice t. Write the four-by-four source coefficient
for each color, without projecting either spinor,

`M^a_{alpha sigma}(U)=sum_{mu<nu}(gamma_mu gamma_nu)_{alpha sigma} F^a_{mu nu}(x;U)`.

Let `O_beta=chi_beta(0)` be exactly the original probe. Define

`V^a_{sigma beta}(U)=pi_m(U)^(-1) int d_C lambda exp[-S_f(U)] lambda_sigma^a(x) O_beta`.

This is the complete Gaussian cofactor divided by its own original
positive vacuum, not an absolute cofactor or a truncated pairing.
There are no background kernel strata at m>0; equivalently the full
cofactor formula is retained before division. The full conditional
current matrix at x is exactly

`C^x_{alpha beta}(U)=sum_(a,sigma) M^a_{alpha sigma}(U) V^a_{sigma beta}(U)`.

Its complete spatial sum, integrated against `mu_m` and subjected to
the original readout, is `c2(t)` (with any original translational factor
retained). If the source theorem uses the half-average of conjugate
placements, apply this identity to both placements before averaging.
The proof below is unchanged for each placement. All hopping terms,
source orders, temporal winding and the antiperiodic seam remain inside
`D_W` and its complete cofactor.

## 2. Exact actual-law orbit projection

Apply an arbitrary local gauge transformation h at x to all incident
links. It fixes the distant probe support because t>=12. Write
`R(h)=Ad(h)`, the real orthogonal three-by-three adjoint matrix. Gauge
covariance, including that of the complete Grassmann integral, gives

`M(U^h)=R(h) M(U)`, `V(U^h)=R(h) V(U)`.

Both the full Wilson weight and `pi_m` are invariant. Hence the
conditional measure on each one-site gauge orbit is normalized SU(2)
Haar, or equivalently the averaging map

`Pi_x f(U)=int_SU(2) dh f(U^h)`

is an actual-measure conditional expectation onto the orbit-invariant
sigma-algebra. This follows directly from invariance and the compact
Haar averaging identity; it is not a replacement measure for the
exterior fields. Those fields remain integrated against their original
induced marginal.

The complete adjoint Haar identities are

`int dh R_ac(h)=0`,

`int dh R_ac(h) R_bd(h)=delta_ab delta_cd/3`.

Consequently, for every original spinor index,

`Pi_x M^a_{alpha sigma}=Pi_x V^b_{rho beta}=0`,

`Cov_orbit(M^a_{alpha sigma},V^b_{rho beta}) = (delta_ab/3) sum_c M^c_{alpha sigma} V^c_{rho beta}`.  (1)

Here the displayed covariance is the physical bilinear covariance; no
complex conjugation has been inserted into the original Majorana
contraction. The corresponding sesquilinear Hilbert identity follows
by conjugating the first factor.

Equivalently, on each complete color tensor A, orbit averaging is
`T(A)=tr(A) I_3/3`. It is an orthogonal rank-one projector on the
nine-dimensional color tensor space: it has eigenvalue one on the
singlet and zero on the eight traceless directions. The original
physical contraction is `tr(A)`, so its full contribution is in the
retained eigenvalue-one sector. The two independent original histories
in P keep their own independent orbit variables; within each history
the coefficient and its payload must share that orbit variable. All
fully contracted original readouts, and hence their two-history
numerator, are fixed by this averaging.

Putting rho=sigma, summing the full color and spinor contraction, then
performing the original readout and the remaining exterior integral,
recovers exactly `c2(t)>0`. Thus the contracted covariance in (1) is
nonzero on a set of positive original physical measure. It is not a
small error produced by conditioning. Replacing the shared orbit h by
two independent rotations would set its two charged means to zero and
would incorrectly erase this nonzero physical current.

## 3. Full clover rank is three almost everywhere

Flatten the two complete spinor labels in M, making a 3-by-16 complex
matrix. Clifford orthogonality gives the exact identity

`M M^dagger = 4 sum_(mu<nu) F_(mu nu) F_(mu nu)^T`.  (2)

Every electric and magnetic plane remains. In particular M has row rank
three wherever the three spatial color vectors
`F_12(x), F_13(x), F_23(x)` are independent.

Their determinant is a polynomial in the unit-quaternion coordinates
of finitely many original compact links. It is not identically zero.
One explicit original periodic configuration at any N>=36 sets every
link to the identity except

- link `(x+e1,2)` with quaternion `(3/5,4/5,0,0)`;
- link `(x+e1,3)` with quaternion `(3/5,0,4/5,0)`;
- link `(x+e2,3)` with quaternion `(3/5,0,0,4/5)`.

Use `U=q0 I+i sum_a q_a sigma_a`, and the original generators
`T_a=-i sigma_a/2`. Computing **all four** clover leaves gives

`F_12=(-2/5,0,0)`, `F_13=(0,-2/5,0)`, `F_23=(0,0,-2/5)`,

so their determinant is exactly `-8/125`.
This configuration witnesses only nonidentity of a polynomial. It is
not offered as a physical endpoint or as a typical configuration.
The zero set of a nonzero real-analytic function on the connected
finite product of SU(2)'s has Haar measure zero. The positive-mass
physical density is strictly positive and continuous. Therefore M has
row rank three on `mu_m`-almost every gauge orbit.

## 4. Sharp conditional correlation is one

At an orbit with `rank M=3`, keep all columns of the complete payload V
and define, solely for an operator-norm diagnostic,

`W=M^dagger (M M^dagger)^(-1) V`.

Both M and V transform by the same left R, so W is constant along the
orbit. Algebra gives `M W=V` and hence `R(h) M W=R(h) V` for every h.
If V is nonzero, these are the same nonzero, centered matrix-valued
function on the orbit. Its full Frobenius variance is `||V||_F^2>0`.
Use the complex Hilbert spaces of centered scalar functions spanned by
**all** entries of M and V, with the usual conjugate-first inner product;
equivalently one may use all real and imaginary components. The
supremum normalized **Hermitian** covariance between these two spaces
is exactly one; this is distinct from the physical bilinear covariance
in (1). More explicitly, choose a nonzero column v of the actual V
and any color row a. The scalar functions `(R(h) M W)_a` for that
column and `(R(h) v)_a` are identical, centered, nonzero functions.
Their Hermitian variance is `||v||^2/3`. Cauchy–Schwarz supplies the
upper bound one and these functions attain it. No claim that the
unconjugated covariance of a complex function with itself attains
that norm is used.

This is a statement about the norm of the conditional dependence
operator; it does not replace the original source by `M W`, select a
spinor channel, or assert that an arbitrary test payload is physical.
The actual physical V is used in this identity. The coefficients W
are allowed to depend on orbit-invariant exterior information because
this is a conditional norm at a fixed orbit.

The nonzero-current conclusion after (1) guarantees a sink site x for
which V is not identically zero. For that site V is real analytic on
the whole positive-mass compact-link domain (the original matrix is
invertible); the common zero set of all its entries has Haar measure
zero. Thus, for at least one source site, the conditional correlation
constant is one on almost every physical orbit. In particular no
uniform bound by a constant strictly below one can be obtained merely
from this gauge-orbit centering.

The equivalent Dirichlet statement uses the original normalized
one-site generators. Every component of M and V is in the adjoint
representation, so the orbit Laplacian satisfies

`Delta_x M=-2M`, `Delta_x V=-2V`.

Haar integration by parts yields exactly

`Cov_orbit(f,g)=(1/2) int dh sum_j conjugate(X_j f) X_j g`

for the corresponding centered adjoint components. The constant 1/2
is sharp in this sector and contains no small mass or weak-coupling
factor. This does not rule out cancellations between gauge-invariant
shape variables after orbit reduction; those are the remaining
physical variables on which a signed endpoint estimate must act.

## 5. Scientific boundary and exact CPU replay

This theorem rules out a strict contraction or cancellation obtained
by separating a charged source coefficient from its cofactor payload
under the same gauge orbit. It does not disprove either desired
integrated endpoint sign, and it does not evaluate P, the transverse
projection z of #247, or its same-mass determinant margin. It is
compatible with further cancellation in the full gauge-invariant
exterior integral. The source-specific signed quantity remains to be
estimated there.

Packet replay command:

`python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_orbit_covariance.py`

The supplier replay passed on the authorized RDC Mac from the private
scratch copy; the final integration validation record binds the actual
packet-path replay and source bytes. It uses standard-library rational and Gaussian-rational
arithmetic only. One joined finite algebra group verifies 9 adjoint
first moments, 81 adjoint second moments, the original periodic N=36
three-clover rank witness with all four leaves, the original pinned Clifford basis and all 16 complete spinor
outputs, all 9 Gram entries and the exact correlation-one witness. The
verifier uses a synthetic complete tensor V solely for this finite
algebra identity; it does not evaluate a physical cofactor. The actual
physical V and the existence of a nonzero site x for each fixed N,m are
handled analytically by the preceding covariance/current argument. The
independent-orbit negative control is zero while the shared-orbit full
pairing is nonzero. This finite replay verifies the displayed algebra
and the explicit rank witness, not a full interacting gauge integral
or an asymptotic endpoint theorem. No GPU and no repository mutation
were used by this supplier.
