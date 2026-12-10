# R112 lead: negative-slab parity removes transverse momentum concentration in the original shear hard-reference channels

D06 Issue #300 / PR #303, original Wilson–Majorana, source input R111 HEAD 1cebf97f3930150e69e292617e18ea11b633ff0a. Root native candidate, pending independent analytic/source review. This is an improvement of R111's **actual** UV interpolation debris, not a complete physical stress estimate or D06 result.

## 1. A finite-circle inequality requiring only two compatible facts

Let H(u,p) be a real connected Fourier self-reading of a fixed microscopic insertion, with ordinary native clock axis j, Fourier conventions as R111. At fixed p assume:

- H(u,p)+M >= 0 at every native frequency u, where M >= 0 is independent of u,p (it may be polynomial in beta).
- The inverse clock coefficients c_t(p) are real, and c_t(p) <= 0 for d <= t <= N-d, where d >= 1 is the fixed guarded slab width and N > 2d. No hypothesis on the remaining 2d-1 clock coefficients.

Put F(u,p)=H(u,p)+M. Its inverse coefficients f_t differ from c_t only at t=0, so still f_t <= 0 on the separated interval. The discrete Fourier conventions give |f_t| <= f_0 = N^-1 sum_u F(u,p), because F is nonnegative. At frequency zero, 0 <= F(0,p) = sum_t f_t. Consequently

    sum_(d<=t<=N-d) |f_t| = -sum_(d<=t<=N-d) f_t
       <= sum_(short t) f_t <= (2d-1) f_0.

The short absolute sum is <= (2d-1) f_0 too. Thus for every native u,

    0 <= F(u,p) <= 2(2d-1) [N^-1 sum_v F(v,p)].                     (1)

No spectral differentiability, suppression of even channels, energy gap or assumption on the zero mode is used. In particular the finite-temperature static weight, if present, satisfies the same signed bound. This differs from a generic positive measure Fourier argument: the negative separated coefficients are essential. If the insertion has this negative separated sign along two axes, apply (1) at fixed values of all remaining coordinates along each axis in succession, obtaining uniform domination by the two-axis average with the squared constant. Average (1) over a coordinate subset of fraction f; the contribution in that axis is <= 2(2d-1) f times the unrestricted average. The estimate is stable under averaging over a common sea-mass probability of the per-mass centered covariances if the envelope M holds per mass.

## 2. Actual same-source application: S_{ij}, no inserted projection

Use pinned R111 spectral_stress_candidate.md (9860c490d9bef8ee1f227e0c0df65e2b463c5a9b), native_stress_candidate111.md (4bdf72ddcc85b10cab6873270fa63bec573754a5), and stress_contact_thermal_candidate.md (a24c2d5642d9be4d0cf15662929cd505b505bdb7). Work at a selected common strict-subpole real mass, all four AP axes, and the exact unmodified common-cell symmetric operator S; ordinary physical transfer, not an RP assertion for compressed Gibbs. R111 proves exact reflection parity eta_mu eta_nu simultaneously for all four axes. In particular each off-diagonal S_{ij} has parity - precisely on axes i and j. For separated slabs along either such axis, R111's positive thermal weights (both arcs, centered, static and null eigenvalues retained) show c_t(p) <= 0 for the real sine/cosine combined profile self-reading. The full Fourier self-reading is real with this profile, including the true spatial-average symbol convention; reflection invariance makes the autocorrelation even in that clock, jointly inversion-symmetrized in remaining momenta. Do not apply the sign to a mixed-component mark with unspecified parity.

For the actual original connected full stress Fourier covariance matrix R(k) of the ten real symmetric components, R111's compressed-law source Hessian comparison gives

    R(k) = R_mu(k) + Lhat(k) + sp,

where R_mu is the real symmetrized positive-semidefinite covariance matrix of the actual bounded source marks under mu_r. Each direct trace and specified finite seagull/contact coefficient has pointwise lattice-space envelope poly(beta) exp(-c dist/beta) or finite support. Its unnormalized lattice Fourier transform has sup <= poly(beta) (sum over the four coordinates). Rare signed/compressed comparison errors are super-polynomial per pair even after the Fourier-volume loss. Choose common M_beta >= 0 polynomial in beta larger than the matrix op norm of these additive errors; finite matrix size makes entrywise envelopes enough. Then P(k)=R(k)+M_beta I is positive semidefinite. Let F_ij=P_ij,ij. It is nonnegative at every k; M_beta is a constant Fourier shift and thus only changes the complete contact t=0 along every clock. By (1) each off-diagonal F_ij is dominated at every k_i,k_j by C_d times its average over both those axes, with C_d uniform (fixed support). The full four-dimensional average of each F_ij is <= poly(beta) by the fixed-site normalized R111 moment bound and the shift. All arguments are per common strict-subpole mass, no positive Pfaffian replacement, no projection debt. Diagonal components are even along all axes and do not satisfy (1) from these facts.

## 3. Actual improved hard-reference costs: partial physical-volume payment

With the R111 notation choose time axis i, x=z(u_*), y=z(2u_*), k=sin u_* asymp W ->0, fixed hard reference u_l with z_l in a separated compact subset of (0,4). Soft transverse grid K_W={|p|<=C W}; take W>=c/N so any one-coordinate soft interval fraction is O(W) (indeed O(W+1/N)). Normalized lattice transverse measure is V_s^-1 sum_p. The hard Lagrange interpolation weight differences are O(W^2). Denominators k^2,k^4 are used only once in the same R111 normalization.

Write Y=sum_{j != i} k_j S_{ji}, Z=Z_diag+Z_off with Z_diag=sum_{j != i} k_j^2 S_{jj}, Z_off=sum_{j != b; j,b != i} k_j k_b S_{jb}. Off-diagonal entries count ordered pairs, equivalent to coefficients 2 k_j k_b in the ten-component roster. Thus on K_W the coefficient norms of Y/k, Z_diag/k^2, Z_off/k^2 are bounded uniformly. For a fixed hard u_l, since F_ij is odd in i,j, (1) bounds the fixed u_l plane and yields
    V_s^-1 sum_(p in K_W) F_ji(u_l,p) <= C W * V^-1 sum_(all k) F_ji(k)
                                         <= W poly(beta).        (2)
The analogous statement for F_jb, j,b both transverse, first gives W^2 after integrating the two odd transverse axes. To control the remaining fixed hard i reading, use R111's original positive slab representation on axis i (even parity here), now directly on F. The constant shift M_beta changes only t=0, leaving all the separated transfer weights untouched. Each inverse coefficient satisfies |f_t| <= avg_{u_i} F_ij by positivity on the native clock grid. Both finite geometric sums at the fixed hard u_l are uniformly bounded, and the total positive spectral weight is bounded by |f_d|. Thus
    F_ij(u_l,p) <= sum_(short t) |f_t(p)| + C_c |f_d(p)|
                <= C_(c,d) avg_{u_i} F_ij(u_i,p).
Applying (1) in j,b and averaging soft p proves

    V_s^-1 sum_(p in K_W) F_jb(u_l,p) <= W^2 poly(beta)             (3)

for off-diagonal j,b both transverse. For any diagonal component the same hard-axis estimate without a transverse negative axis yields only poly(beta). No improvement for A diagonal is claimed.

Since P is PSD, |v^T P w| <= (v^T P v)^1/2 (w^T P w)^1/2 and v^T P v <= ||v||^2 sum over diagonals of its supported roster. The bounded normalized coefficient norms therefore give, after applying (2)-(3) and transverse Cauchy–Schwarz,
    V_s^-1 sum_{K_W} |R_{Y,Y}(u_l,p)|/k^2 <= W poly(beta),
    V_s^-1 sum_{K_W} |R_{Z_off,Z_off}(u_l,p)|/k^4 <= W^2 poly(beta),
    V_s^-1 sum_{K_W} |R_{Z_diag,Z_off}(u_l,p)|/k^4 <= W poly(beta).
For the last two use the same fixed u_l and the decomposition of P; R=P-M_beta I, so the diagonal block differences cost M_beta times bounded coefficient norms over K_W (O(W^3 poly(beta))), and the mixed distinct-support block is unchanged.

Multiply each by the O(W^2) hard interpolation weight difference. The original R111 normalized F debris in the B (singly transverse shear) channel and the parts of G from C are separated as

    lattice L^1(K_W): |F| <= W^3 poly(beta)                         (4)
    lattice L^1(K_W): |G_off,off| <= W^4 poly(beta)
                     |G_diag,off| <= W^3 poly(beta)
                     |G_diag,diag| <= W^2 poly(beta).
    lattice L^1(K_W): |E| <= W^2 poly(beta)  [unchanged diagonal].

Here inequalities for L^1 mean V_s^-1 sum, constants independent of N and same fixed stencil. For bounded transverse physical profiles of support width W, transforming to unit physical transverse measure can cost W^-3. Thus (4) removes one of three powers from the original shear debit and two from the pure off-off DC component, in contrast with R111's unconditional O(W^2 poly(beta)) for every channel. It does NOT meet the donor's W^4 subpower stress budget, and the even diagonal and complete low Ward DB/DC debts remain. We do not remove the shear contribution from the signed lock or replace the full C with its odd subblock. Full true neutral q/D covariance and tuned D10 remain unpaid. This is one actual finite-cutoff stronger hard-reference estimate, not a claim that the whole physical gap is smaller by these powers.

## 4. Scope and checks

Finite formal arithmetic for (1) and its subset/two-axis aggregation; exact finite DFT regression at separated signs with shifted H, including constant/static modes and an even-positive Fourier concentration example. Neither checks the analytical transfer construction; that is R111's independently reviewed original source supplier. No new G or route claim. 
