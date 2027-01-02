# Positive neutral-pair transfer on the actual centered block

This closes the all-rank one-step reduction of the **neutral bilinear
pair** in the exact centered physical-source identity of
ref-actual-centered-chiral-source-20270102 (37aa3b90). It does not
assert a uniform bound on the same-law coarse response, or identify
this fixed-background Schur step with a full fitted multiscale
gauge-integrated history.

## Conventions and positive regularization

Use the original unpermuted spin pairs, each with
C_j=s_j J, R_j=J, J=[[0,1],[-1,0]], s_j=+1 above and -1 below.
The signed centered pair is s_j sigma_(j,1) sigma_(j,2),
one half of the physical color-j bilinear with its original contact.
All ordered products here have the two letters of the positive pair
before the two letters of the negative pair. Pair blocks are even,
so swapping whole pairs has no exterior sign.

Write D for the actual coarse D_c, p(D)=Pf(CD)/Pf(C), and put
D_t=t I+(1-t)D for 0<t<=1. This is a proof regularizer ONLY, not
an independently fitted mass. It preserves the C transpose,
quaternion real form and gamma hermiticity. The GW relation implies
D is normal, with Re lambda=|lambda|^2 in its spectrum and
|lambda|<=1. Hence D_t is strictly accretive, p_t>0, and
S_t=D_t^-1-I has

 Re ((t+(1-t)lambda)^-1-1)
 = t(1-t)(1-|lambda|^2)/(t^2+(1-t^2)|lambda|^2) >=0.       (1)

S_t^*=Gamma S_t Gamma and S_t^T C=C S_t. Its diagonal chirality
blocks A,B are Hermitian positive semidefinite. Each coordinate
quaternion-pair diagonal block is a_j I or b_k I, with a_j,b_k>=0.
An opposite block X_jk is quaternionic, with reverse -X_jk^*.
Denote the operator norm of a quaternion block U by |U|;
it equals sqrt(det U) >=0, and its product is multiplicative.

Negative auxiliary sigma noise has covariance -C. Thus the
centered sigma covariance at t is S_t C, including the negative
noise at each marked pair. For opposite canonical pairs j,k the
oriented *undivided* four-letter coefficient is exactly

 R_jk(t)=p_t (a_j b_k + |X_jk|^2) >=0.                     (2)

Indeed the Pfaffian of the four slots has diagonal product
-s_j^2 a_j b_k and subtracts det(X_jk C_k); multiplication by
s_j s_k=-1 gives (2). In the limit t->0 this is the original
physical centered pair, no inverse of D needed. On index-divisible
by-four support the unmodified pair coefficients equal p(D) by the
actual charge identity, so R_jk(0)=p_jk(D)-p(D), including Pf zeros.
Every coefficient is a polynomial (finite raw Berezin integral
and finite negative noise Wick operator), hence continuous even
when the physical vacuum vanishes.

## Actual low rows with no new auxiliary ratio

Let U,V be quaternion-linear row blocks from the two marked
fine pairs to the positive and negative coarse pair rosters,
respectively, namely the actual two-row blocks of sqrt(2)L_e.
No orthonormality assumption is made. Chirality and real form
intertwining give C_f conjugate(L_e)=L_e C_c, whence
C_c L_e^T=L_e^* C_f. Thus the low physical covariance is
the corresponding compression of S_t, followed by C_f;
the centered negative noise has its actual transformed contact.
Write a_U I=U A U^*, b_V I=V B V^*, X_UV=U X V^*.
The same literal four-slot coefficient is

 R_UV(t)=p_t(a_U b_V+|X_UV|^2).

From positivity of A and B, the Cauchy-Schwarz inequality of
their positive square roots implies

 sqrt(a_U)<=sum_j |U_j| sqrt(a_j),
 sqrt(b_V)<=sum_k |V_k| sqrt(b_k).

The ordinary quaternion matrix triangle inequality gives
|X_UV|<=sum_jk |U_j||V_k||X_jk|. Combining the two components
by Euclidean Minkowski yields

 sqrt(R_UV(t)) <= sum_jk |U_j||V_k| sqrt(R_jk(t)).        (3)

This is valid even for linearly dependent/zero rows, repeated
coarse supports, or arbitrary finite separated fine sites.
All R's are polynomials in the original D_t entries and
conjugates and actual fixed row entries. Since the quantities
are nonnegative, (3) survives t->0 by continuity. In particular
it does NOT drop the diagonal-chirality zero-mode contribution
p_t a_U b_V; at an index-zero accidental pair of oppositely
chiral zero-mode pairs that contribution can be nonzero.
Replacing S_t by a purely antichiral inverse at t>0 would be
incorrect.

## Complete one-step high and low pair

The exact all-rank previous identity uses skew antichiral K_new.
Its C_f^-1 multiple obeys the same real form and C-transpose
as the physical covariance (each summand has the actual
intertwiners); hence its positive-to-negative quaternion block
H_xy has reverse -H_xy^*. The diagonal chirality blocks
vanish. Apply the actual high Wick operator at those two
fine marked pairs and the low replacement. The resulting
undivided coefficient at t is

 R_full(t)=p_t(a_U b_V+|X_UV+H_xy|^2).
 
This packages all high cross pairings, including the two-high
scalar contraction and the signed mixed cross contractions;
no same-chirality high self term exists. By the triangle
inequality in the Euclidean two-component norm,

 sqrt(R_full(t)) <= sum_jk |U_j||V_k| sqrt(R_jk(t))
                    + sqrt(p_t) |H_xy|.                  (4)

The polynomial t->0 extension is valid on **all ranks**. At
t=0, by the previous exact physical reconstruction identity,
p_step R_full(0) is the literal fine neutral centered pair
coefficient. It is nonnegative, not merely bounded in modulus.
The auxiliary positive p_step includes the exact original
Schur Pfaffian and root rescaling; nothing is divided by
p(D) at its zeros.

Let dnu=w_rel p_step d(raw Haar) on the SAME held physical
gauge law, Z=int p(D) dnu the exact fine vacuum. The uniform
local path boundary estimates on the actual centered block
supply deterministic weighted envelopes |U_j|<=u_j,
|V_k|<=v_k with summable rows, and |H_xy|<=C exp(-a d(x,y))
on the actual fixed cutoff support (including AP actual paths,
not a Fourier approximation). For Z>0, the L2 triangle
inequality, applied to (4) with dnu/Z, proves

 sqrt(int R_full(0) dnu/Z)
 <= sum_jk u_j v_k sqrt(int R_jk(0) dnu/Z)
      + C exp(-a d(x,y)).                                 (5)

No global-volume or independent probability factor enters.
The physical B_+(x)B_-(y) sums nine such terms over the actual
three colors at each site, each multiplied by four. The
canonical R_jk sum is exactly the coarse corresponding plain
physical centered B_+(z_j)B_-(z_k)/4 (where sites may agree,
but positive/negative slots remain distinct). All contributions
are nonnegative by (2). Therefore a uniform same-law coarse
opposite-bilinear bound, including same-site neutral contacts,
suffices for (5) by the rooted coefficient sum. A weighted
bound in coarse separation would also propagate through the
actual exponential row kernels.

For any scalar gauge event E one can repeat (5) with its
indicator in dnu; the high scalar term then contains
sqrt(int 1_E p(D) dnu/Z), not a fictitious second rare law.
The crucial low coarse pair response on E is still not
controlled by the vacuum probability alone. The proof
avoids an arbitrary higher-degree local mass ratio for this
particular pair but does not claim the remaining coarse
response is uniformly bounded along the real deep history.

## Scope and genuine gate

Paper/main.tex Steps 14-18 place uniform marked bounds at
Step 14 BEFORE the cutoff limit, Step 15's chessboard/pressure
argument AFTER it, and Step 17 rotation Ward/Step 18 RP for
the limits. None of these statements alone supplies the
finite-cutoff pointwise local neutral-pair bound on the SAME
Schur-pushed law. In particular the fixed-period compensated
vacuum lower cannot be substituted for a uniform local ratio.
The genuine needed source is a finite-scale marked relative
norm/pressure bound at the actual retained normalized history,
with physically normalized bilinear matrices and equal-site
contact control. No physical mass gap assumed.
This is a mathematical source packet, not a strict Lean
receipt or a claimed T05/T13/T17/T18 score.
