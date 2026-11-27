# C15: integrate the true residual d of the four-center cycle

Same original finite N6→2 first AP m=0 bare law, fixed native output
and two actual left-angle marks as c15_w5_three_s3_exterior_sign.md
90673d8967185e6138a855355a73b0ba3ad1b326d845abe28e9e32be64781539.
Original Block.lean/History.lean pinned there. Let a=0, b=a+e0,
c=a+e1, d=a+e0+e1. Both marks are on outgoing edges a→c,b→d,
with V=T=iσ1; other original V=I. All complete tag and fine
weights remain, no terminal Haar marginal. The native scale in
this note's small-z check is a declared finite diagnostic, not
a Calendar admission and not the earlier z=log2 result.

**Identify the residual variable and the missing term.**
For each residual fine history/tag and real gauge quaternion k
at d, denote the exact normalized three-center raw weight by
F3(k), its two log-scores by s(k),t(k), its mixed log-contact by
ell(k), and common remaining product by G(k). In the present
angles G has no angle derivative. The exact four-center contact is
  E_{d}[ell(k)] + Cov_{d}(s(k),t(k)),
with d-density proportional to G(k)F3(k) against Haar.
This is the precise law of total covariance (or differentiate
log∫G F3); neither three-center sign controls alone nor
unweighted averaging of them gives this value. The native labels
b↔d and c↔d are touched by d, and four more true external labels
touch d too. Since a↔d and b↔c are NOT edges, choose d as the
next elimination and still integrate b,c first conditional on
the TWO separator variables a,d, not independent root fields.
As τ is on b→d, its derivative is now an internal coupling
derivative as well as λ; neither remains an external field.

**Exact cycle transfer.** Write h,k for the two retained
quaternions at a,d. Each leaf b,c connects to each separator.
For general residual U,t, put
  W_b=P_b+M_ab^T h+M_db^T k,
  W_c=P_c+M_ac^T h+M_dc^T k.
Orient the real 4×4 matrices using each original positive
label. The exact raw weight is
   F4 = ∫ exp(P_a·h+P_d·k) Z(||W_b||)Z(||W_c||) dh dk,
where Z is the S³ scalar Bessel factor. The four raw integrands
are the product Z_b Z_c and its two separate leaf derivatives
and their product (same h,k, common exponential). Invariant
χχ multiplies all raw jets before the residual integral.

On the genuine flat control, all four external fields are 4z e0.
With J left multiplication by T:
   W_b/z=4e0+2h+(I+J)k, W_c/z=4e0+(I−J)h+2k,
   ∂τ W_b=−z k, ∂λ W_c=−z h.
The relative signs of J come from outgoing marked forward
labels at different leaves (inverse-rebased); their distinct
reverse positive labels each contribute an actual I. Define
x=h0,y=h1,u=k0,v=k1,q=h·k,j=h·Jk. Then
   ||W_b/z||²=22+16x+8(u−v)+4(q+j),
   ||W_c/z||²=22+8(x+y)+16u+4(q+j);
the scaled derivative raw multipliers are respectively
 −z(Z_b'/||W_b||)(4u+1+2q) and
 −z(Z_c'/||W_c||)(4x+1+2q).
The two separator quaternions cannot be replaced with independent
planar moments: q and j retain their correlated transverse
relative angle. A literal reduced cost is two independent
uniform disks from planar S³ components plus ONE relative
transverse uniform angle (the common azimuth integrates out).
Represent e.g. q=xu+yv+sqrt[(1−x²−y²)(1−u²−v²)] cosφ,
and j=−xv+yu plus the signed sine with the SAME φ.
Polynomial expansions of q,j can be integrated exactly after
the relative angle, then by disk factorial moments. Tree used
one two-coordinate disk; the loop has two disks and one common
angle. With polynomial degree m, one disk has O(m²) monomials;
the residual five-coordinate polynomial has at most O(m^5)
before parity/angle integration (not a measured runtime).
This gives a finite deterministic algorithm, but no large-z
cycle quadrature or actual subsequent all-center result.

**Exact low-noise circulation certificate on the same geometry.**
Let L=h_a·h_c and R=h_b·h_d be the scaled bare angle scores
(up to minus twice, which cancels). Under the original four
Haar-site density exp(z E) the physical mixed log-contact is
z² Cov(L,R). At z=0 the connected numerator
 D² Cov(L,R)= (E LR w)(E w)−(E L w)(E R w)
has no constant or linear term. Use antipodal parity separately
at each of the four sites. At quadratic order, only two
disjoint edge insertions can balance all four odd sites of LR.
The pairing via ac and bd is disconnected and cancels with
the product of the two raw first moments. Pairing ad and bc
does not exist on the native graph. The remaining actual
cycle closure uses the two true shared ab and cd terms
each with coefficient 2. Independent S³ second moments
E[h_i h_j]=δ_ij/4 give
   4 E[(h_a·h_c)(h_b·h_d)(h_a·h_b)(h_c·h_d)]
    = 4/4³ = 1/16.
An explicit exact verifier also counts the real labeled
cycle edges and contracts these four spin indices. Linear
external fields cannot balance four odd sites with just
two insertions. If the two unmarked parallel ab or cd
labels are dropped, this leading value changes.

On the actual geometry |E|≤24. Each of the two terms in
D²Cov can be written with two independent Haar copies,
whose total interaction is at most 48 and whose observable
is bounded by 1. The common Taylor remainder after order
two is therefore bounded by 2(48z)^3 e^(48z)/6 in absolute
value, with no stochastic assumption. For 0<z≤10^-7 this
is strictly below z²/128; consequently the physical full
four-center contact is strictly positive there. This is an
exact small-noise proof and the first loop coefficient, not
a sign at z=log2, nor proof of the actual ambient χχ response.
No samples/GPU/Git/Calendar.

