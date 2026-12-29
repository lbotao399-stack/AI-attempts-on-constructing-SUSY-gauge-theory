# Charged occupied rows and a fixed-exterior pressure comparison

**Scope.** This is a finite-dimensional theorem about the original occupied-plane comparison at one fixed coarse mesh. It controls a change of the physical test plane as well as a change of the occupied plane. It applies to an exactly matched pair whenever the quantitative inputs below hold. It does not establish that such pairs have positive vacuum probability. It makes no change to U05 or any score.

The main results in namespace `XuGap.Sprint04` are `matched_from_rank`, `paired_comparison`, `corrected_trace`, `quadratic_pressure` and `corrected_pressure`. The last theorem is in [Sprint04CorrectedPressure.lean](../XuGap/Sprint04CorrectedPressure.lean). The Lean proof includes the matrix estimates, Jacobi differentiation, finite signed Wick differentiation, no-zero argument and log comparison. The physical identification of the inputs is explained separately below.

## 1. Source and dimensions

All public references refer to commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. [SOURCES.tsv](SOURCES.tsv) records exact paths, line numbers and both Git and content hashes.

* **Words** lines 23–75 and 184–195, with the Dec 28 erratum, use the complete complex site Hilbert space and antilinear first argument. The correct annihilation statement is $X_i\Omega_+=0$. **Probe** lines 94–129 fix two spin partners for every site, chirality and adjoint color. At side $n$, there are $12n^4$ complex slots and $6n^4$ plus slots. The Hilbert space of all occupation coefficients has dimension $2^{12n^4}$. A fixed rank $r$ uses wedge degree $r$, of dimension $\binom{12n^4}{r}$. The last two counts are ordinary exterior algebra. Lean counts the one-particle slots and ranks.
* **Bands** lines 11–85 and 137–169, **Stationary** lines 64–98 and **Sparse** lines 83–101 give the reference band $H=P_M$ and displaced plane $(1+C_s)\operatorname{ran}H$ with $C_s=(1-H)G_s H$. Below, $W,V$ denote the orthogonal projectors on the neutral and charged displaced planes. $C,D$ denote transition operators, distinct from the stationary displacement $C_s$. Use identical spin character and the same physical coordinates at both endpoints.
* The chosen orientation has occupied rank $6n^4+8$, hence **signed** plus-minus word surplus $-8$ in Words (5). The neutral test is $P=P_+$. Pick exactly four distinct minus site-color lines among observed roots. Retain both partners of each line and let $E_0$ be the resulting coordinate projection. The charged test is $G=P+E_0$. Thus $PG=GP=P$. The `partners` construction proves membership with both spin indices, including when different colors are selected at the same root. The caller must register the allowed sparse roots and keep Probe's order, signs, complete color sums and conditional histories.
* This test wedge fills all unobserved plus slots and leaves unobserved minus slots empty. It lies in the sparse surplus-eight subspace of **Margin** lines 14–62. It is one component of the physical comparison. The adaptive bra $O\oplus P_R(W\cap O^\perp)$ of **Sparse** lines 103–136 is a different construction and need not contain $P$. Its uniform inverse does not automatically give an inverse for these four lines. Margin (4) gives absolute surplus on its own finite-volume event. Choosing the positive rank orientation, matching the exterior and retaining detection are separate here. The negative rank orientation would require the complementary particle-hole comparison.

## 2. From a relative floor to a charged column

For orthogonal projections $W,F$, write $C=(F|_{\operatorname{ran}W})^{-1}F$ when the restriction is bijective. A subspace in a restriction or a wedge subscript denotes the range of the corresponding projector. The four relations used in Lean are
$$
WC=C,\qquad CW=W,\qquad FC=F,\qquad CF=C.
$$
The analogous relations hold for $(V,G,D)$. In the neutral case $F=P$. A transition has the same trace as either endpoint projection by cyclicity. Their ranks agree since the projections are idempotent. For the charged case assume $V$ is an orthogonal projection of rank $6n^4+8$ and
$$
 Vz=z,\quad Pz=0\quad\Longrightarrow\quad \|z\|\le B\|Gz\|.
$$
On these vectors $Gz=E_0z$. If $Gz=0$, nesting gives $Pz=0$, hence $z=0$. The restriction of $G$ to the occupied plane is injective between spaces of equal dimension. [Sprint04CapInverse.lean](../XuGap/Sprint04CapInverse.lean) constructs its inverse and proves uniqueness of $D$. No extra charged inverse is an input.

Let $b_i$ be the site basis. Assume $\|Cb_i\|\le c$ for all slots and
$$
 \|WPu\|\le t\|VPu\|\qquad (u\text{ arbitrary}).
$$
This is the relative compression floor with $t=\gamma^{-1/2}$. Orthogonally project $Db_i$ onto $\operatorname{ran}(VP)$, obtaining $y=VPu$ and residual $z=Db_i-y$. Then $Vz=z$, and $z\perp\operatorname{ran}(VP)$ gives $Pz=0$. Matching the plus read gives
$$
 \|y\|^2=|\langle Db_i,VPu\rangle|=|\langle Cb_i,WPu\rangle|
 \le ct\|y\|.
$$
Consequently $\|z\|\le B\|G(b_i-y)\|\le B(1+ct)$, and every charged column has norm at most $a=ct+B(1+ct)$. This argument never applies a second-order inverse to a general point source.

For a neutral signed translation invariant map, each row has the same norm as one row at each site. There are $n^4$ such rows, while the total squared row norm equals the total squared column norm, at most $12n^4c^2$. Hence $\|C^* b_i\|\le b_0=\sqrt{12}\,c$. [Sprint04RelativeFloor.lean](../XuGap/Sprint04RelativeFloor.lean) only requires this equal-norm orbit property. Seam signs do not affect row norms.

**Checking the neutral input on a flat graph.** On the actual temporal antiperiodic mesh the identity-flat graph gives $C(p)=\left(\begin{smallmatrix}1&0\\X_M(p)&0\end{smallmatrix}\right)$. By Bands lines 64–85, $\|X_M(p)\|\le C_*/|p|$. Parseval bounds each squared column by the mesh average of $1+C_*^2/|p|^2$. The minimum centered radius is at least $\pi/n$. A shell $r\le |p|<2r$ contains at most $(1+2nr/\pi)^4$ points by coordinate spacing. Its singular contribution to the average is at most a constant times $r^2$. Summing over doubling radii up to the fixed cube diameter is uniform. The four-AP case obeys the same count with its own phases. This argument is on paper and requires the actual flat graph or a separate comparison to it. No zero Fourier sample is inserted.

## 3. Reverse the comparison before estimating rows

Use the finite trace norm through its dual test against **every** complex linear operator. The Lean predicate `TraceBound A r` proves both $\|A\|\le r$ and $|\operatorname{Tr}(AT)|\le r\|T\|$ for every $T$. In finite dimension the latter is equivalent to $\|A\|_1\le r$. Indeed in a singular value decomposition $A=U\Sigma V^*$, the contraction $VU^*$ realizes the sum of singular values. Lean directly proves the dual inequality and uses it without an SVD.

A defect $X$ costs $d$ if $X=UMU$ with $U$ selfadjoint and diagonal in the site basis and $\|U\|_{HS}^2\|M\|\le d$. For a fixed patch this follows from a double weight bound by taking $U(x)=e^{-\alpha\operatorname{dist}(x,\mathcal E)}$ and $M=U^{-1}XU^{-1}$. The squared mass of this weight is bounded by $12|\mathcal E|\sum_{k\ge0}(2k+1)^4e^{-2\alpha k}$ for the lattice maximum distance. The estimate depends on the fixed patch. For a coordinate mask of any eight slots, take $U=M=E_0$, giving cost 8 even if their positions vary.

If $A$ has columns bounded by $l$ and $B'$ has rows bounded by $r$, then $\|AU\|_{HS}\le l\|U\|_{HS}$ and $\|UB'\|_{HS}\le r\|U\|_{HS}$. Hilbert–Schmidt Cauchy–Schwarz gives $\|AXB'\|_1\le ldr$. These estimates are proved in [Sprint04TraceIdeal.lean](../XuGap/Sprint04TraceIdeal.lean) and [Sprint04OccupiedRows.lean](../XuGap/Sprint04OccupiedRows.lean).

Nesting immediately gives $D-C=(1-C)(V-W)D$, which places the desired charged rows on the right. Instead expand in the opposite direction,
$$
 D-C=(1-D)(V-W)C + D(G-P)(1-C).
$$
The first term is $DC-C$ and the second is $D-DC$. **The second term must be retained in this direction even for nested tests.** The formula works with unequal ranks. With volume-independent cost $d$ for $V-W$, it gives
$$
 \|D-C\|_1\le r_0=(1+a)d b_0+8a(1+b_0),\qquad
 \sup_i\|D^*b_i\|\le b_0+r_0,\qquad
 \|UD\|_{HS}\le(b_0+r_0)\|U\|_{HS}.
$$
The last bound holds for every selfadjoint diagonal weight. As a scale check, $\operatorname{Tr}(D-C)=8$. A bound vanishing merely because the cap is nested would contradict this trace. No uniform global norm of $C$ or $D$ is needed. The more general `charged_trace` also allows non-nested test changes when their actual defect has its own cost.

## 4. Quadratic determinant and dressed rows

Work at zero bare mass on a wholly good pair with the same exterior. By Components 65–72 and Trajectory 246–259, the regular log has charge zero modulo four. Two creators or two removals would have charge $2$ or $-2$. The quadratic therefore consists of particle–hole terms. At each endpoint use its own reference projection $H$ and the projected one-body matrix $K=(1-H)KH$ (respectively $L$). This projection is relative to the reference band, even when the occupied plane has already been displaced. In the ordering of Integrand 63–96 the quadratic evaluates to $d\Gamma(K)$. The projected excitations have zero mutual anticommutators, so the even quadratic commutes with the higher evaluated terms. Since $K^2=0$, its exponential on the wedge is $\bigwedge(1+K)$. This endpoint argument identifies the matrices used below. The finite determinant theorem takes them as inputs. If $F|_W$ is invertible, multilinearity gives the ratio to the same bare coefficient,
$$
 \frac{\det(F(1+K)|_W)}{\det(F|_W)}
 =\det_W(1+CK|_W)=\det(1+CK).
$$
The last equality uses the identity on the quotient by the occupied space. This exterior identification is on paper. The Lean estimates start at the full ambient determinants. They never interpolate charge sectors or choose a new sparse normalization.

Assume $L-K$ has cost $m$ and $\max(\|CK\|,\|DL\|)\le q<1$. Then
$$
 DL-CK=D(L-K)+(D-C)K,\qquad
 \|DL-CK\|_1\le am+r_0\|K\|.
$$
On the straight segment between the two evaluated quadratics, $1+M(x)$ has inverse norm at most $(1-q)^{-1}$. In [Sprint04Jacobi.lean](../XuGap/Sprint04Jacobi.lean) the derivative of the determinant at the identity is obtained from the coefficient of the determinant polynomial. Factoring at each invertible point then gives Jacobi's formula. [Sprint04QuadraticPressure.lean](../XuGap/Sprint04QuadraticPressure.lean) proves both nonvanishing and
$$
 \left|\log|\det(1+DL)|-\log|\det(1+CK)|\right| \le Q,\qquad
 Q=\frac{am+r_0\|K\|}{1-q}.
$$
This estimate includes the entire quadratic determinant. It requires no higher interacting response bound.

Put $R=(1+CK)^{-1}$, $S=(1+DL)^{-1}$, $J=RC$, $C'=(1+K)J$, $D'=(1+L)SD$. These are the dressed transitions. Indeed $WJ=J$, $PC'=P$, and $C'P=C'$. Also $(1-C')(1+K)=(1+K)R(1-C)$, so $C'$ fixes the dressed occupied space. The charged statements follow by the identical calculation. The full resolvents exist by the preceding endpoint bounds.

A second reverse expansion in [Sprint04DressedDefect.lean](../XuGap/Sprint04DressedDefect.lean) gives
$$
\begin{aligned}
D'-C'={}&(1+L)S(1-D)(V-W)J\\
        &+(1-D')(L-K)J+D'(G-P)(1-C').
\end{aligned}
$$
Indeed the first two terms collapse to $-(1-D')C'$ using $WJ=J$ and $(1-D') (1+L)V=0$. The last is $D'(1-C')$. This formula requires **only the bare occupied defect and the quadratic defect** in addition to the detector. It avoids a separate weighted Gram inverse for the dressed occupied planes. In particular, the common extensive quadratic need not be localized near the patch.

Let $\ell=\|(1+L)S\|$, $r=\sqrt{12}\|R\|c$, $c'=\sqrt{12}\|(1+K)R\|c$. For the neutral lifts $J,C'$, apply the same orbit argument to their bounded columns. Signed translation covariance of $C,K$ is sufficient since it passes to products and inverses. The theorem only asks for the row-norm orbits, and the general dressed trace estimate can instead use independently supplied neutral row bounds. It follows that
$$
 \|D'-C'\|_1 \le r_1
 = \ell(1+a)d r +(1+\ell a)m r +8\ell a(1+c').
$$
Every charged dressed row is bounded by $c'+r_1$. Every left-weighted Hilbert–Schmidt norm is at most this times the weight's Hilbert–Schmidt norm, by the same weight lemma. No full operator norm of the singular charged transition occurs. Uniformity requires bounded input costs, bounded quadratic norms and a common resolvent margin.

## 5. Full signed higher response at fixed exterior

After quadratic evaluation, expand each endpoint in the common **normal-ordered symbol** basis. This means normal ordering the original projected letters first, before expanding in common coordinates. Inserting one ordered creation and removal into the normalized filled wedge gives the contraction $C'_{ij}$ for removal slot $i$ and creation slot $j$. To see the general rule, choose an occupied frame $w_k$ dual to an orthonormal test frame $f_k$, so $\langle f_i,w_j\rangle=\delta_{ij}$. A removal selects a column with its exterior sign. The normalized replacement by a creation $v$ contributes $\langle f_k,v\rangle$ at that column. Summing the replacements gives $C'v=\sum_k w_k\langle f_k,v\rangle$. Several replacements give the minor by antisymmetrization. Unequal numbers give zero by degree. Normal ordering and the permutation of spin partners contribute to the signed coefficients. This is an endpoint calculation for the original exterior expectation. Intermediate matrices define algebraic Wick functionals.

Let $A(x)=C'+x(D'-C')$. The Lean family of signed sums has arbitrary finite orders $k_a$, including zero,
$$
 Z(x)=\sum_a f_a(x)\det[A(x)_{i_a(p),j_a(q)}]_{p,q<k_a}.
$$
The coefficients may be any differentiable complex functions of the real parameter. In the physical application they come from the exact exponential of the affine interpolation of the two normal-ordered higher symbols in the common Grassmann algebra after scalar extraction. This is a polynomial because positive-degree elements are nilpotent. One must keep the common bulk terms in both endpoint symbols. The theorem applies equally to any correct differentiable coefficient path with those endpoints.

[Sprint04MinorPressure.lean](../XuGap/Sprint04MinorPressure.lean) proves equality to the signed permutation table on the full segment. [Sprint04WickResponse.lean](../XuGap/Sprint04WickResponse.lean) differentiates every occurrence of each contraction, even when entries coincide. Let $I$ be the sum with $f_a$ differentiated, and $T$ the matrix sum formed by deleting each designated edge $A_{ij}$ in turn and inserting the matrix unit $e_j e_i^*$, retaining the sign and all remaining factors. Then
$$
 Z'=I+\operatorname{Tr}((D'-C')T).
$$
There is no conjugation of a coefficient, no inverse covariance, and no estimate by a sum over absolute matchings.

Assume $Z(0)\ne0$ and, wherever $Z(x)\ne0$ on $[0,1]$, the bounds
$$
 |I(x)|\le j|Z(x)|,\qquad \|T(x)\|\le g|Z(x)|.
$$
They imply $|Z'|\le (j+r_1g)|Z|$ there. With $H_*=j+r_1g$, the derivative of $e^{2H_*x}|Z(x)|^2$ is nonnegative everywhere. At a zero the derivative vanishes automatically. The nonzero start gives nonvanishing on the whole segment. Reversing the path gives the upper bound as well. This is proved in [Sprint04Pressure.lean](../XuGap/Sprint04Pressure.lean).

Consequently for $z_0=\det(1+CK)Z(0)$ and $z_1=\det(1+DL)Z(1)$, the final Lean theorem proves
$$
 \boxed{z_0z_1\ne0,\qquad
 \left|\log|z_1|-\log|z_0|\right|\le Q+j+r_1g.}
$$
These are the regular nonscalar corrections **in the respective original bare-minor units**. If the ratio of absolute bare coefficients is at least $b_*>0$ and the scalar difference costs at most $s_*$, multiplying back gives a ratio at least $b_*\exp(-s_*-Q-j-r_1g)$. This last implication presumes the same exterior and vacuum normalization. No phase or positivity claim follows from log modulus alone.

### A bare coefficient bound

The triangular factorization below works for a matched neutral graph and accounts for the norms of both displaced kets. Use the hypotheses of the bare comparison and set
$$
 A_0=PWP|_P,\quad A_1=PVP|_P,\qquad
 T=A_0^{-1/2}A_1A_0^{-1/2}.
$$
Invertibility of $P|_W$ gives $A_0>0$. The floor then gives $t>0$ and $T\ge t^{-2}I$. Let $N=V\cap\ker P$, of complex dimension eight by surjectivity onto $P$. In the splitting $V=(V\ominus N)\oplus N$ into columns and $G=P\oplus E_0$ into rows, the test restriction is block triangular. Its plus block has squared determinant modulus $\det A_1$, and every singular value of $E_0|_N$ is at least $B^{-1}$. Thus
$$
 \frac{|\det(G|_V)|}{|\det(P|_W)|}\ \ge\ B^{-8}(\det T)^{1/2}.
$$
Here and below restrictions between subspaces use orthonormal frames. Write $V-W=UMU$ as in the local defect bound. Since $C=(P|_W)^{-1}P$, we have $C^*C=P A_0^{-1}P$ with the inverse extended by zero. For $Y=A_0^{-1/2}PU$,
$$
 T-I=YMY^*,\qquad \|Y\|_2^2=\|CU\|_2^2\le c^2\|U\|_2^2,
 \qquad |\log\det T|\le\max(1,t^2)c^2 d .
$$
The last inequality applies $|\log\lambda|\le\max(1,t^2)|\lambda-1|$ to each eigenvalue and uses $\|T-I\|_1\le c^2d$.

For the original displaced kets write $W_0=W,\ W_1=V$, with reference projections $H_i$ and displacements $C_{s,i}$. Assume $\|C_{s,i}\|\le u$ and $\|H_1-H_0\|_1\le d_H$. Set $J_i=I-H_i(I-W_i)H_i$. On $H_i$ this is $(I+C_{s,i}^*C_{s,i})^{-1}$, by the graph isometry in Sparse 83–98. It is identity on the complement. Hence $J_i\ge(1+u^2)^{-1}I$ and telescoping the three factors gives $\|J_1-J_0\|_1\le2d_H+d$. Jacobi along the positive segment controls the difference of log determinants by $(1+u^2)(2d_H+d)$. The graph factors in Sparse (4) are exactly $(\det J_i)^{-1/2}$. Consequently in the original displaced bare units one can take
$$
 b_*= B^{-8}\exp\!\left[-\tfrac12\left\{\max(1,t^2)c^2 d+
 (1+u^2)(2d_H+d)\right\}\right].
$$
This excludes the separately charged scalar, quadratic and higher corrections.

For the smooth reference column $M>1$, a sufficient source for $d_H$ is a fixed set of $m$ changed **reference links** on the same mesh, with both endpoints in the uniform band cap. Write $B_z$ for the free coefficients of $2P_M-1$. For a given displacement and coordinate order, at most $m|z|_1$ starting sites counted with multiplicity can meet a changed link. Each changed block costs at most $24\|B_z\|$ in trace norm by the twelve internal slots and the two unitary transports. Sum the separate translates before taking the norm of the periodized difference, retaining all winding signs. Bands 132–157 yields a uniform first moment and a common spectral gap for the two transported Hermitian matrices. Integrating the resolvent identity on a fixed contour enclosing their positive spectra bounds $d_H$ by a constant times $m\sum_z |z|_1\|B_z\|$. This comparison permits unequal ranks. The hypotheses on the actual occupied defect, detection, floor, same exterior and normalized higher responses still require proof on a contributing family of histories.

## 6. Physical inputs still needed

1. Register one admissible matched history pair with the correct charge orientation, uniformly controlled neutral columns and neutral orbits, relative compression floor, detection on four complete observed lines, and a doubly localized occupied change. Fixed support labels must agree outside the surgery, including transports, auxiliary choices and windings. For general exteriors the orbit conditions need a replacement by actual neutral estimates. A fixed identity-flat example by itself supplies no probability statement.
2. Verify the actual projected quadratic change, full quadratic norm and margin for that pair. The short wave calibration alone cannot certify the long coefficient or a uniform margin. Retain all scalar terms and the genuine common bare normalization.
3. Instantiate the higher minor family from the physical source with its signs and demonstrate a nonzero corrected neutral start and the two uniform normalized estimates. The local coefficient norm in Components lines 38–54 and Reset (1) precedes the normalized final transition. Sparse (5) has explicit volume growth. Neither proves those interacting estimates. Fixed-order graph bounds alone also do not prove them.
4. Keep the exceptional packing unless the history is wholly good. Transfer to the actual conditional vacuum law would require a suitable positive-weight exterior event and the integrated normalization on that event. Margin lines 167–182 explicitly limit its finite-volume lower bound. There is no infinite-volume trace-class limit assertion, reconstruction theorem or unconditional U05 result here.
