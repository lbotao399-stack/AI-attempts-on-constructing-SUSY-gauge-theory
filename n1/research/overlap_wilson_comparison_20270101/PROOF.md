# Wilson comparison on two finite spaces

Throughout, the sign is the series in [IndexTransport](../overlap_index_transport_20270101/IndexTransport/Sign.lean), with the normalization $H^2/256$ inside the residual. All norms of matrices are Euclidean operator norms.

## 1. Interpolation with a common error bound

On one nonempty slot type, suppose $A,B$ are Hermitian and

$$
 A^2=1+P+E,\qquad B^2=1+Q+F,
 \qquad P,Q\ge0,\quad \|P\|,\|Q\|\le48,\quad
 \|E\|,\|F\|\le5/8.
$$

Write $[X,Y]_t=(1-t)X+tY$. The exact identity

$$
 [A,B]_t^2=1+[P,Q]_t+[E,F]_t-t(1-t)(A-B)^2
$$

keeps $AB$ and $BA$ in their original order. On $0\le t\le1$ the positive part retains its bound. If $\|A-B\|\le1/2$, the last term costs at most $1/16$, so the error is at most $11/16$. This is within the $3/4$ allowance of U01's `slack_norm_from_gram`. The square norm is at most $1+48+3/4<256$. Thus the entire segment has the two bounds required by [the continuous trace theorem](../overlap_index_transport_20270101/IndexTransport/Transport.lean). Its endpoints have the same sign index.

For a Wilson frame, `H_square_error` gives error at most $30/48=5/8$ if all six forward commutators have norm at most $1/48$. Only the endpoints need Wilson form. See [Square](WilsonCompare/Square.lean), [Reserve](WilsonCompare/Reserve.lean) and [Wilson](WilsonCompare/Wilson.lean).

## 2. Changing coordinates

For $M^*M=1$ and $MM^*=1$, conjugation $A\mapsto MAM^*$ preserves the square decomposition, including positivity, and

$$
 \|B-MAM^*\|\le \|BM-MA\|.
$$

An exact intertwiner $KA=BK$ between any two matrices covered by the original series intertwines each power of the residual. The geometric bound gives absolute convergence. Pass to the sum using the continuous additive maps of right and left multiplication. This yields $\operatorname{sign}(B)K=K\operatorname{sign}(A)$, without any assumption on the rank of $K$. Apply this to $K=M$ and $B=MAM^*$, then use cyclicity of the rectangular trace before the comparison in §1. See [Intertwine](WilsonCompare/Intertwine.lean) and [Carrier](WilsonCompare/Carrier.lean).

## 3. Both orientations at the cost of one

In one direction write $T$ for the forward shift and $P=(1+\gamma)/2$, $Q=1-P$. The U01 relations give orthogonal self-adjoint projections commuting with $T$ and $T^*$. The increment is

$$
 I(T)=1-QT-PT^*.
$$

Write $V,W$ for the two frames, $E=T_V M-M T_W$ and assume $\gamma_V M=M\gamma_W$. Then $E$ intertwines the projections. Also $T_V^*E T_W^*=M T_W^*-T_V^*M$. Expand to obtain

$$
 I(T_V)M-M I(T_W)
  =(P_V T_V^*-Q_V)\ E\ (P_W T_W^*+Q_W).
$$

The two factors on the outside are unitary. This proves exact equality of the two error norms even when $M$ has a kernel. Once $M$ also intertwines chirality, the constant terms of the two Wilson Hamiltonians cancel. Sum the four estimates and apply §2 when $M$ is unitary. See [Factor](WilsonCompare/Factor.lean), [Increment](WilsonCompare/Increment.lean) and [Comparison](WilsonCompare/Comparison.lean).

## 4. The actual radius

Let $u\in SU(2)$, $s=\operatorname{tr}u$ real, $A=\operatorname{Ad}(u)$ in the three original colour coordinates and $D=(A-1)^*(A-1)$. The identities $u+u^*=s1$ and $u^2=su-1$ applied on both sides of a traceless matrix give

$$
 A^2+(A^*)^2+2s^2 1=s^2(A+A^*)+2.
$$

The formal proof takes the three colour coefficients of the corresponding conjugation identity. Since $D=2-(A+A^*)$, this gives $D^2=(4-s^2)D$. If $D\ne0$, take norms using self-adjointness and cancel $\|D\|$. When $A=1$, the colour trace formula $\operatorname{tr} A=s^2-1$ gives $4-s^2=0$ directly. With $d=\|1-u\|$, U01 gives $d^2=2-s$, hence

$$
 \|A-1\|^2=4-s^2=4d^2-d^4,\qquad
 \|\operatorname{Ad}(u)-\operatorname{Ad}(v)\|\le 2\|u-v\|.
$$

For the second inequality use $u^{-1}v$ and unitary left multiplication in both representations. See [Colours](WilsonCompare/Colours.lean), [ChordPolynomial](WilsonCompare/ChordPolynomial.lean) and [Distance](WilsonCompare/Distance.lean).

The two ordered products of forward transports around a square end at the same site. The ratio of their colour products is the adjoint plaquette. The two seam signs agree on both paths. The block norm bound therefore gives commutator norm at most $2d$ for a uniform fundamental bound $d$. On the original support, $d=1/120$ suffices by `actual_plaquette_admitted`. [Admitted](WilsonCompare/Admitted.lean) adapts the block argument in `ActualU1AdmittedPolarityU01.shift_commutator_admitted` and uses the exact seam invariance of #2805. Finally `on_support` of that packet identifies the starting integer. The proof of [divided](WilsonCompare/Physical.lean) just transports its value. No claim of divisibility is needed in this proof.
