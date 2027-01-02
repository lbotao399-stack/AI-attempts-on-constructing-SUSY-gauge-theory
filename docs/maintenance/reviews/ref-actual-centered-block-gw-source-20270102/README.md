# Exact Ginsparg--Wilson offspring and physical sigma source transport for the literal centered Gaussian block

Continuation of the actual Paper.Step06 centered fluctuation
packet (26f7b2e8a73091598933782b255c92a2ff56f634).
At fixed admissible raw gauge field, the literal centered
B=blockGluino is real, BB*=I, commutes with spin operations,
and A=D+B*B has a uniform accretive gap. There is an exact
normalized effective GW kernel and all-word transport of
the actual physical sigma (including its original contact
noise), with no physical D inverse. This is one fixed-gauge
Gaussian step, not the gauge-integrated repeated native
hard-two/soft stationary history.

## 1. Exact GW relation of the effective kernel at all ranks

Let P=B*B, G=A^-1, H=B G B*, E=I_c-H,
L=G B*. The previous undivided Schur step has coarse skew
kernel C_c E, and the positive fine determinant factor
Pf(C_f A)/Pf(C_f). Define the rescaled coarse kernel

    D_c = 2 E.

This 2 is fixed by the chosen auxiliary Gaussian +C_c and
the coisometry BB*=I, not an adjustable fitted gauge coupling.
At the original physical Regular field use D+D*=2D*D
(Paper.GluinoGap.overlap_real) and the actual spin
gammaFive hermiticity D*=Gamma_f D Gamma_f. Since
P=P*=P² and commutes with Gamma_f,

    A+A*=2D*D+2P,
    A*=Gamma_f A Gamma_f.

The inverse G exists from the proved fluctuation gap, not
from invertibility of physical D. The identity
G+G*=G*(A+A*)G and D G B*=B* (I_c-H) give

    H+H*
       =2 (D G B*)*(D G B*) + 2 (B G B*)*(B G B*)
       =2 (I_c-H*) (I_c-H) + 2 H*H.

Expanding yields 3(H+H*)=2I_c+4H*H, or exactly

    E+E*=4 E*E,
    D_c+D_c*=2 D_c*D_c.                                    (1)

Also H*=Gamma_c H Gamma_c because B intertwines the
spin grading. Thus D_c*=Gamma_c D_c Gamma_c, and applying
Gamma_c to (1) gives D_c D_c*=D_c*D_c. Multiplying the
identity by Gamma_c, the exact conventional GW relation is

    Gamma_c D_c+D_c Gamma_c=2 D_c Gamma_c D_c.

Equivalently 2D_c-I is unitary. This is valid even when D or
D_c has zero modes; none of the algebra took their inverse.
The realForm and skew-C transpose identities also pass by
the same spin-intertwining Schur algebra. The exponential
locality and actual gauge dependence of D_c follow from
the proved local G and the complete finite B paths.
It is a GW kernel on the retained cell degrees of freedom,
NOT asserted to be the overlap of the particular
blockGauge(U), nor the native effective projected Hamiltonian.

## 2. Exact zero-mode/chirality transport without a rank hypothesis

If D x=0 then A x=B*B x, so x=L Bx and
E Bx=Bx-B L Bx=0. The map x -> Bx is injective on
ker D, since Bx=0 would give A x=0. Conversely if E y=0,
x=L y has Bx=y and D x=A x-B*Bx=B*y-B*y=0.
Thus

    B: ker D <-> ker D_c :L

are inverse linear bijections with the actual fixed
projector B, even at arbitrarily large degeneracy.
The fine kernel of a normal GW D is invariant under
Gamma_f. Since B intertwines grading, its restriction
to the kernel intertwines the restrictions of Gamma_f
and Gamma_c. The kernel bijection consequently preserves
the separate chiral zero-mode dimensions. One can also
see the coarse invariance directly from its GW relation.

For a finite normal GW operator the index Tr Gamma(1-D)
equals the difference of chiral zero-mode multiplicities:
Gamma sends each nonreal spectral eigenspace to its
distinct conjugate eigenspace, giving zero contribution
to that trace on it; real eigenvalues on the GW circle
are only 0,1, and the latter is killed by (1-D).
Hence the actual D_c index equals the original D index.
On the original selected divisible periods this preserves
the pointwise multiple-of-four property at this Gaussian
kernel stage (it does not independently prove a separate
new gauge-field index theorem for blockGauge).

## 3. Exact normalization and the ORIGINAL physical sigma

Let d_c=12 N^4 be the coarse number of complex Grassmann
components. From the previous exact Gaussian insertion the
positive factor is p_A=Pf(C_f A)/Pf(C_f), and the coarse
auxiliary chi has skew kernel C_c E. Change variables
chi=sqrt(2) lambda_c. The Grassmann measure multiplier is
2^(-d_c/2), the action becomes C_c D_c, and the exterior
source is substituted at sqrt(2) lambda_c. This is the
standard Berezin substitution identity and remains valid
for singular E. Define the exact scalar factor

    p_step=p_A * 2^(-d_c/2) >0.

The physical sigma_f=lambda_f+xi_f has independent
normalized xi_f covariance -C_f, as in the original
Paper.Bilinear.pair_average. Notation W_K means the finite
Gaussian averaging operator on an ordered exterior source,
effecting every signed partial pairing with covariance K.
The literal centered physical B sigma_f has noise -C_c
around B lambda_f because B C_f B^T=C_c. The auxiliary
chi used in the Schur step has noise +C_c around B lambda_f.
As already proved, W_(-2 C_c) corrects the latter to the
former. Substitution chi=sqrt(2) lambda_c converts this
W_(-2 C_c) into W_(-C_c) on sqrt(2) lambda_c, since
each contracted pair of scaled letters carries a factor 2.
Define sigma_c=lambda_c+xi_c with the exact standard
physical negative noise covariance -C_c.
For every ordered coarse polynomial O, BEFORE gauge
integration, the fully undivided normalized-in-orientation
functional equality is

  B_D^sigma(O(B sigma_f))/Pf(C_f)
       = p_step * B_Dc^sigma(O(sqrt(2) sigma_c))/Pf(C_c).     (2)

Here B_D^sigma is raw lambda top integration with normalized
independent sigma noise, not division by its physical
vacuum. This also includes O=1, so the same positive scalar
factor appears in the physical vacuum. Equation (2) is the
exact block value for the literal centered block sigma and
its normalized GW coarse kernel. Its sqrt(2) coefficient
is not the physical final anomalous dimension of the
target field: the actual 1/9 cell factor, subsequent
gauge integration/interactions, renormalization Z and
scale units still belong to that calculation.

## 4. Full fine physical sigma source, not just B sigma

For a general ordered physical fine sigma polynomial F,
the previous triangular Gaussian Schur change is
lambda_f=lambda'+L chi, with normalized high covariance
A^-1 C_f on lambda'. Including the actual independent xi_f
gives high covariance A^-1 C_f-C_f. After chi rescaling,
to express the low source in terms of the standard
sigma_c rather than lambda_c add its normalized negative
noise through sqrt(2) L. This introduces covariance
-2 L C_c L^T on the fine source letters. Compensate it
EXACTLY by adding the opposite to the high covariance.
Thus let

    K_high = A^-1 C_f-C_f+2 L C_c L^T.

It is antisymmetric, since C-transpose gives
(A^-1 C_f)^T=-A^-1 C_f, and every other term is explicitly
antisymmetric. Finite Wick averaging is just the
exponential of the constant even contraction operator and
W_K W_J=W_(K+J); no inverse or nondegeneracy of these
covariance matrices is necessary. The exact all-word formula is

  B_D^sigma(F(sigma_f))/Pf(C_f)
      = p_step *
        B_Dc^sigma(W_K_high F(eta+sqrt(2) L sigma_c))/Pf(C_c), (3)

where W_K_high averages only the formal fine high letters
eta, leaving the coarse ordered source polynomial.
Indeed combining the coarse negative noise with the
displayed compensating high covariance reproduces exactly
the original A^-1 C_f-C_f noise after triangular Schur.
This uses only Gaussian polynomial identities and the
actual common C matrices; (3) therefore retains all
coincident contact contractions and remains valid even
at fields where both vacuum Pfaffians can vanish.
For distinct microscopic positions, the literal
physical latticeField sigma dictionary converts the
appropriate ordered sources to the original -6 contacts;
for coincident products the previously identified cross
contacts are preserved, not silently deleted.

K_high is uniformly exponentially local on the actual
fine metric, since A^-1 is local, C_f onsite, and L has
exponential decay in distance from the true centered
cell. For the last term, summing the product of
exponentials over coarse centers preserves some positive
rate: use distance(x,c)+distance(y,c)>=distance(x,y)
and keep half the rate to sum uniformly over the
centers. There are fixed spin/color slots and the
periodic site shell bound. No volume factor appears
in this kernel estimate. Thus a fixed separated high
pair carries a genuine exponential physical distance
bound before gauge integration. The normalized integrated
bound still needs the actual remaining coarse marked
source, positive scalar/normalizer and retained
renormalization coefficients; this does not bound every
full fine marked error by the high decay alone.

## 5. Scope and actual finite diagnostic

The kernel identities are exact mathematical source results.
The coarse effective kernel depends on the original fine
gauge U. Step06 integrates and pushes gauge fields; its
resulting effective state is typically non-Gaussian, so
(1)--(3) are not a license to iterate this free Schur
formula after that integration. The later native
stationary operator, occupied support and fitted
couplings must still be used for the actual full history.
No reflection positivity or construction grade follows
from this single-step centered GW transport.

verify.py tests literal realForm/C/gradation GW kernels
with rational Cayley data and singular chiral blocks,
exact kernel rank/chirality preservation, covariance/
contact scaling at invertible examples, and the
undivided determinant factor including singular
examples. Abstract finite models obey the same spin
symmetries; they are diagnostics, not assertions of
an arbitrary model being a physical gauge configuration.
