# Exact full neutral susceptibility comparison for the centered block

Same fixed smooth physical raw link law, actual centered B and exact
p_step scalar as ref-actual-centered-neutral-transfer-20270102.
This comparison retains ALL coincident canonical pair contacts
and singular index-zero contributions. It is a finite one-step
result, not a bounded iteration of an arbitrary non-Gaussian
retained measure.

For any fixed-background GW matrix D with the actual C and realForm,
use the same t regularizer and centered covariance S_t. Denote
P_+(t)=D_+(t)=sum_j a_j=Tr A/2,
P_-(t)=sum_k b_k=Tr Bdiag/2, and
Xsum(t)=sum_jk |X_jk|²=||X||_HS²/2.
Use d nu for the actual gauge scalar (fine raw w_rel or coarse
w_rel p_step). The full neutral undivided susceptibility is

 T_D(t)=sum_jk R_jk(t)
       =p_t[P_+(t) P_-(t)+||X||_HS²/2].                  (1)

Every term has a nonnegative polynomial limit t->0 by the prior
pair analysis. The physical centered B+ sum times B- sum is
four times T_D(0), including all same-site neutral contacts.
There are no independent gauge draws or scalar products of
expectations.

## 1. Exact compression is nonexpansive in neutral susceptibility

Let Q be any coisometric rectangular quaternion-linear
chirality-preserving map. Its + and - blocks Q_+,Q_- are
coisometries, so Q_+^*Q_+<=I and Q_-^*Q_-<=I. The transformed
centered source Q sigma has covariance Q S_t Q^* C_out and
positive diagonal compressions. In the full outgoing
susceptibility formula, its diagonal traces are

 Tr(Q_+ A Q_+^*)/2 <= Tr A/2,
 Tr(Q_- Bdiag Q_-^*)/2 <= Tr Bdiag/2.

The cross Hilbert-Schmidt norm
||Q_+ X Q_-^*||_HS <= ||X||_HS.
Hence the transformed susceptibility is at most T_D(t),
pointwise. For an overall source map aQ this degree-four
coefficient costs |a|^4 (take real a for quaternion compatibility).
This inequality survives t->0 polynomial continuity, including
nonzero terms where p(D)=0.

Apply to the exact actual B of Paper.Transport, not a corner
phase-signed averaging map: B B^*=I and real form/chirality
intertwine. The exact centered Schur identity already proved
B sigma_f = sqrt(2) sigma_c in all word evaluations with
factor p_step, with negative noise convention retained and
no raw inverse. Thus

 4 p_step T_{D_c}(0) <= T_{D_f}(0).                      (2)

After integrating raw Haar with the SAME nonnegative scalar
w_rel and dividing by the exact shared vacuum Z>0,

 4 E_c[T_{D_c}] <= E_f[T_{D_f}].

Here E_D[T_D] means integrated coefficient divided by the
corresponding vacuum, NOT expectation of an externally
normalized coefficient. This inequality is in the compression
direction. It alone does NOT bound fine susceptibility from
above by coarse susceptibility.

## 2. Reconstruction in Hilbert-Schmidt rather than row sum norms

Let M = sqrt(2)L_e, its actual chirality blocks M_+,M_-.
For high skew antichiral K_new write H=(K_new C_f^-1)_{+,-}.
The complete physical same-background reconstruction from the
previous packet replaces the coarse t regularizer covariance
by M S_t M^* plus K_new C_f^-1; at t=0 it is the exact original
fine physical coefficient after multiplying by p_step.

The transformed full density is

 p_t[(Tr M_+ A M_+^*/2)(Tr M_- Bdiag M_-^*/2)
         +||M_+ X M_-^*+H||_HS²/2].

Positive semidefiniteness of A,Bdiag gives trace bounds with
||M_+||² and ||M_-||². The cross Hilbert-Schmidt ideal bound
and Minkowski in the two displayed nonnegative components yield

 sqrt(T_reconstructed(t))
 <= ||M_+|| ||M_-|| sqrt(T_{D_c}(t))
       + sqrt(p_t/2) ||H||_HS.                             (3)

At t->0 no discarded same-chirality diagonal term. Multiply
by sqrt(p_step), integrate by L2 Minkowski under raw Haar
w_rel/Z. On the actual small fixed-c support the previously
proved uniform rooted local operator estimates yield
||M_+||||M_-|| <= A0 and ||H||_HS <= B0 sqrt(V_f) with
constants independent of raw volume (one local square row
sum per fine spin/color slot). Then

 sqrt(E_f[T_{D_f}])
 <= A0 sqrt(E_c[T_{D_c}])+ B0 sqrt(V_f/2).                 (4)

This separates the *extensive* high contraction budget from
the coarse genuine neutral susceptibility. No exponential
volume or arbitrary higher mark degree. It is not a claim
of asymptotic physical wave normalization A0: dividing the
squared bound by V_f would gain the actual ratio V_c/V_f=3^-4
on the first term if the controlled next law were known,
but A0 from the crude accretivity estimate is not a sharp
wave bound. In particular this does not justify uniform
iteration, nor repeated replacement of a gauge-integrated
non-Gaussian law by another single D_c.

## 3. Relation to finite native donors and unresolved source

The native source target_mass_coefficients_20270101 proves
a global centered two-slot square identity and reduces the
response to a positive mass susceptibility on the actual
original physical support. The present formulas exhibit
a smaller designated neutral-pair portion that is positive
even at the undivided singular index-zero locus. The exact
native target_local_pair_mass_20270101 raw-pair positivity
and hard_panel comparison retain the original contact and
volume costs; they do not bound the cutoff-dependent local
positive sum. Neither supplies a uniform upper bound for
the retained normalized susceptibility in (4).
The original overlap terminal relative-energy deformation
overlap_terminal_relative_energy_dec24.md explicitly leaves
the low quartet and physical positive-probability true
terminal gap unproved; its DD^* trial cannot remove zero
modes. Original A/P relative plaquette energy #2651 is a
gauge scalar derivative, not the positive neutral insertion
coefficient in (1). Step17/18 are downstream continuum
statements, not a finite-cutoff marked supplier.

No mass gap assumed. No native strict receipt or score.
