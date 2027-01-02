# Complete fixed-C finite heat from the exact all-rank source theorem

Source-level mathematical deduction using the actual reviewed cutoff
supplement #3125 (head a28f627c485af51c3b42fdce1bd37ce26f5ed5a2).
This is an alternative direct proof of the existing finite heat raw
dictionary, avoiding any pointwise determinant inverse and equal-rank
assumption. The complete pressure and real additive mass are retained.
No fresh strict Lean replay or full fitted Step05 claim.

## 1. Native spectral pair decomposition, with the exact filled orientation

Fix one actual admitted field, and let H be the native one-particle
Wilson Hermitian matrix (Phase.BaseState.wiel), J the fixed real
unitary skew pairing (spotC of constant cue), and Q=tickA the upper
reference projector. The actual occupied antiunitarity of #3125
Cutoff.Oriented.occupied_frame and occupied_intertwine is exactly
H J=J bar H, also Q J=J Q^T. This is a statement about the finite
regulator, not the interacting physical mass gap. In finite dimensions
the antiunitary A=J conjugation has A²=-1; every real eigenspace of
H is A-invariant. Choose one unit vector u and its orthogonal
antiunitary partner per pair; the orthogonal complement in the same
eigenspace remains A-invariant, so induction supplies orthogonal
rank-two projectors P_i, each J-compatible, sum_i P_i=1 and
H=sum_i lambda_i P_i. Degenerate eigenspaces pose no ambiguity
in the ensuing final matrix formula.

Choose the pair basis orientation so the transformed skew form has
blocks [[0,1],[-1,0]]. Such a sign choice is always available
by replacing the second vector by its negative if necessary.
Native Fock.Pairs.pairWave=exp(coupl J)|0>, with coupl J
one-half the fully ordered pair sum. In this pair basis its expansion
is the sum of all products of complete occupied pairs, coefficient
one, with each pair creation operator even and square zero.
Fock.Compressed.filled(P,J)=lineOp(P) pairWave(J) is precisely the
projection onto the occupied exterior line, not a chosen arbitrary
normalized phase. Consequently, for P_S=sum_{i in S}P_i,
pairWave(J)=sum_S filled(P_S,J) exactly. No determinant of a basis
extension enters: Fock.Pairs.coupl_cov transports the paired
expansion by the full unitary, and line projections transport
with it. The reference filled(Q,J)=mateK by the fixed native
reference phase. Every filled P_S has norm1 by Cutoff.Pairing.paired_sea,
even if rank differs from Q. 

Native Fock.Glacier.grow(H,T)=exp(T H). Its quant action on the
degree 2|S| occupied line multiplies it by the exact eigenvalue
w_S=prod_{i in S} exp(2 T lambda_i) (both partner slots). Therefore
    heat(T)=quant(grow(H,T)) pairWave(J)
           =sum_S w_S filled(P_S,J).
This is the full unsubtracted finite heat ket of Reflect.Pad and
Phase.BaseState.produced, not the relative ket sheet with energ removed.

## 2. Exact multi-affine Gaussian replacement, all raw ordered words

Use the actual Cutoff.Transition.all_sources, with J, Q, P_S,
and native raw source after the exact Charge.orderedAction phase.
It holds for every Grassmann element x, without matching ranks or
determinant inverse. Write
    K=J^dagger(1-2Q),
    D_S=Q P_S+(1-Q)(1-P_S).
These are the unrotated native source matrices; physical literal
matrices are obtained by the same invertible source congruence
W=-i singleBridge, with W^T K W=C_target as in the cold review.
The elementary identity
    K D_S=J^dagger[(1-Q)-P_S]
follows by Q²=Q and (1-2Q)^2=I. The constant and each variation
K_i=-J^dagger P_i are individually skew. For the latter,
P_i J=J P_i^T and J^dagger=-J imply
(J P_i)^T=-P_i^T J=-J P_i.
Its rank is exactly two. Thus its associated exterior
quadratic omega_i has omega_i²=0, also after the same source
congruence. To see this directly, rank-two skew form has a
factorization u v^T-v u^T (choose one nonzero entry and use
vanishing of every four-row Pfaffian); its exterior quadratic
is one decomposable pair, whose square vanishes identically.
No projection is applied to the test x.

Writing the literal Gaussian for subset S as
    G_S=exp(omega_0) prod_i(1+1_{i in S} omega_i),
where the omega_i include the *same* Gaussian sign and one-half
convention as gaussianOn, gives an exact exterior identity.
All quadratics are even and commute, so for z_i=exp(2T lambda_i),
    sum_S w_S G_S
      = exp(omega_0) prod_i[(1+z_i)+z_i omega_i]
      = A_T exp(omega_0+sum_i p_i omega_i),
    A_T=prod_i(1+z_i),
    p_i=z_i/(1+z_i).
Hence the weighted sum of the original Gaussian integrands is
exactly A_T times the Gaussian at
    P_T=sum_i p_i P_i=(I+tanh(T H))/2,
    D_T=QP_T+(1-Q)(1-P_T)
        =(I+(2Q-1)tanh(T H))/2.
Every x can multiply this identity before Berezin integration.
The only inversion above is 1+z_i>0, not a physical overlap,
Pfaffian or Wilson sign denominator. This argument works even
if H has zero eigenvalues (p_i=1/2); the original actual regulator
domain supplies the needed native kernel correspondence, not a
physical spectral gap. Both full pressure and insertion
normalizations are independent of which degenerate eigenbasis
was chosen.

By finite linearity of the Fock read and actual all_sources,
    <filled(Q,J),orderedAction(x) heat(T)>
     = A_T * berezin(gaussian(C_target D_T^literal) x)/massIntegral.
Here D_T^literal is the same source inverse similarity as the
individual D_S, and the same fixed Berezin orientation is used.
This is exactly the earlier finite heat raw dictionary, including
the full scalar; no denominator is divided pointwise. For T>=0
the identity pressure separates as
    A_T=exp(T tr(H P_+))*prod_i(1+exp(-2T |lambda_i|)).
This is the actual BaseState.energ exponent, since H P_+
has two slots per positive pair. If H has trace zero, also
A_T=prod_i 2 cosh(T lambda_i); without trace zero the extra
exp(T tr H/2) remains. The complete cosh scalar is still
gauge dependent and cannot be discarded.

## 3. Same real additive mass, arbitrary ordered marked receiver

For the actual real raw mass insert
    exp(-m lambda^T C_target lambda/2 + 6 m N^4)
in x, preserving the same ordered observable factors. Since x
above is arbitrary, its Gaussian becomes exactly
exp(6mN^4) gaussian(C_target(D_T^literal-m I)).
By the exact same source phase crosswalk R^T C_target R=J Gamma,
the operator on the native heat ket is
exp(-m L^T J Gamma L/2+6mN^4), the actual input of the local
mass-log Riccati ODE. In particular the full neutral dg Gamma
piece is retained and no independent charge2 template is
substituted. The real onsite reflection factorization and
finite heat positivity transfer are the earlier fixed-C RP
proof, not asserted by all_sources alone.

This proves the algebraic finite heat all-word extension of
the actual exact zero-temperature source receiver, not a
new zero-temperature limit. The native finite heat geometry,
same hard2 physical cutoff, same partition and physical
selected even RG trajectory remain to bind. In particular
the full scalar A_T is not constant, the interacting real
mass shooting remains necessary, and no Step05 target or
score follows solely from this finite algebra.
