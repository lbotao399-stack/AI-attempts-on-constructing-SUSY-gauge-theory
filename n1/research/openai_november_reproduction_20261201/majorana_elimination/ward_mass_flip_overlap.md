# Changing the mass on a set of Wilson charge planes

Wilson–Majorana B08.3.3 and C14, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [9e0cfcd3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9e0cfcd31d983b2ff6c3397f2b5763118fad8ac7). The November massive-QCD calibration transports the marked density. The chiral SU(5) marked reading divides by the partition of that density. Here the reference is the original positive-mass Wilson–Majorana Pfaffian $p_b$ on one gauge field at bare mass $b>0$. The [occupation sampler](ward_positive_mass_coefficients.md) represents the ratio to $p_b$ by a parity when a set of plane masses is changed to $-b$. [QCD calibration](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171) · [SU(5) marked reading](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77)

## Vacuum and arbitrary ordered sources

Use the orthonormal site charge basis, ordered in adjacent pairs of charge entry $+1$. Write $R$ for a union of these pairs, $r$ for its number of coordinates (two per pair), and $P_R$ for its coordinate projection. Write $D_b=D_0+bI$ for the Dirac matrix and $W=(D_0+D_0^\dagger)/2$ for the Wilson term. The [four unitary directional hops](heavy_patch_reduction.md) give $\|4I-D_0\|\le4$, hence $D_0^\dagger D_0\preceq8W$ and $0\preceq W\preceq8I$. On every site $W$ has diagonal block $4I$ because the hops go to other sites. The spatial and temporal seams are retained.

Set $T=D_{-b}D_b^{-1}$. For every fine vector $v$,
$$
\|W^{1/2}D_b v\|\le \sqrt{8}\,\|D_0v\|+b\|W^{1/2}v\|
\le(8+b)\|W^{1/2}v\| .
$$
Subtract the two squared Dirac matrices and conjugate by the reference inverse to obtain
$$
 I-T^\dagger T=4b(D_b^{-1})^\dagger W D_b^{-1}
 \succeq \frac{4b}{(8+b)^2}W .
$$
After reversing the masses on $R$, the Dirac matrix times $D_b^{-1}$ has upper triangular blocks $[T_R,T_{R R^c};0,I]$, where $T_R$ is the compression to $R$. Its determinant is $\det T_R$. Writing $p$ for the target Pfaffian, the squared Pfaffian identity and Hadamard's diagonal determinant bound give
$$
 \left|\frac{p}{p_b}\right|^4=\det(T_R^\dagger T_R)
 \le \det\left(I_R-\frac{4b}{(8+b)^2}W_R\right)
 \le\left(1-\frac{16b}{(8+b)^2}\right)^r .
 \tag{1}
$$

For $2k$ ordered source rows $F$, let $I(F)$ be their original undivided coefficient and $\|F_1\wedge\cdots\wedge F_{2k}\|$ their exterior norm. Set $n=12N^4$, the number of coordinates at period $N$, and let $\phi=(1+\sqrt5)/2$. Then
$$
 |I(F)|\le p_b\,\|F_1\wedge\cdots\wedge F_{2k}\|
 (\phi/b)^k
 \exp\left[-\frac{b\max(4r-16k,0)}{(8+b)^2}\right].
 \tag{2}
$$
For a flip on the entire lattice the factor $\phi$ can be replaced by one. To prove (2), factor the triangular matrix as a shear with off-diagonal block $T_{R R^c}$ times $\operatorname{diag}(T_R,I)$. This block has norm at most one. The shear has determinant one and inverse norm at most $\phi$, by the two-by-two scalar triangular norm bound. The product of its largest $n-2k$ singular values is at most $\phi^{2k}$ by taking the complementary singular values of its inverse. The corresponding product for $D_b$ is at most $|\det D_b|b^{-2k}$ by accretivity. For the middle factor, at most $2k$ squared singular values of $T_R$ are discarded. By min–max and the displayed deficit inequality, the retained squared singular values have total deficit from one at least
$$
 \frac{4b}{(8+b)^2}\max(\operatorname{tr}W_R-2k\|W_R\|,0)
 \ge\frac{4b}{(8+b)^2}\max(4r-16k,0).
$$
Apply $1-x\le e^{-x}$ to their product. Exterior-power submultiplicativity multiplies the three singular-value products. The charge matrix is unitary, and the ordered cofactor is bounded by the exterior norm of its rows times the square root of the largest $n-2k$ singular-value product of the target skew matrix, by skew normal form. This proves (2) including singular targets.

The same estimate (2) holds for arbitrary real plane masses $-b\le m_j\le b$ on replacing $r$ by the trace of the diagonal matrix $L$ with entry $(b-m_j)/(2b)$ on both coordinates of plane $j$. To see this, double the space and use the projection
$$
 \Pi=\begin{pmatrix}L&\sqrt{L(I-L)}\\\sqrt{L(I-L)}&I-L\end{pmatrix},
 \qquad T'=\operatorname{diag}(T,I).
$$
The matrix $I+\Pi(T'-I)$ is block lower triangular in the two copies. Its diagonal blocks are the actual relative Dirac matrix $I+L(T-I)$ and the identity. Wedge a vector of exterior degree $n-2k$ on the first copy with the full volume form of the second. All off-diagonal contributions then vanish. The resulting norm is bounded by the exterior norm of degree $2n-2k$ of the doubled matrix. In the splitting by $\Pi$ and its complement the same triangular factorization as above applies. The compressed Wilson term now has trace $\operatorname{tr}(LW)=4\operatorname{tr}L$ and norm at most eight. Only the original $D_b$ is needed to restore the cofactor units.

## Cost of sampling the unmarked parity

For independent draws of the occupation parity, with signed mean $\mu$ and sample count $M$, the sample mean has variance $(1-\mu^2)/M$. If $\mu\ne0$, root-mean-square error at most $|\mu|$ requires $M\ge|\mu|^{-2}-1$. Bound (1) holds on each gauge field and hence also after averaging over the positive reference gauge law. For a homogeneous flip at $b=1/2592$ and $N=48$,
$$
 \frac{4br}{(8+b)^2}
 =\frac{660451885056}{430023169}>1535,\qquad
 |\mu|<e^{-1535},\qquad M>e^{3070}-1 .
$$
For a global flip and $0<b<1$, the canonical positive-transfer bound $Z(m+h)\le[1+h/(1+m)]^{6N^4}Z(m)$ applies at $m=-b$, $h=2b$. Together with (1) it gives the finite-volume enclosure
$$
 \left(\frac{1-b}{1+b}\right)^{6N^4}\le\frac{Z_{-b}}{Z_b}
 \le \left(1-\frac{16b}{(8+b)^2}\right)^{3N^4}.
$$
[Canonical mass comparison, equations (11)–(12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_theta_interface_control/response/sources/previous_source_domain.md)

This is a sample requirement for the explicit $\pm1$ parity average. The denominator in $\mu=Z_{-b}/Z_b$ is the positive-mass partition. The sign in the negative-mass absolute ensemble has denominator $\int |p_{-b}|e^{-\beta E}\,dU$, with $E$ the gauge energy and $dU$ product Haar measure. Neither its sign average nor the sign of the integrated Ward numerator follows from (1).

## Exact evaluation of a local flip

In the same charge basis let $A=CD_b$, where $C$ is the fixed charge matrix, and let $U$ embed the $r$ real coordinate slots of $R$ into the fine coordinates. Write $B=-2b\,U^TCU$ and let $F$ now denote the matrix with the $2k$ ordered rows. The target precision is $A+UBU^T$. With the original negative Gaussian and $n/2=6N^4$ even, its ordered row coefficient has the signed formula
$$
 \frac{I(F)}{p_b}
 =
 \frac{1}{\operatorname{Pf}(B^{-1})}
 \operatorname{Pf}\begin{pmatrix}
 B^{-1}+U^TA^{-1}U & U^TA^{-1}F^T\\
 FA^{-1}U & FA^{-1}F^T
 \end{pmatrix}.
 \tag{3}
$$
In the skew matrix with diagonal blocks $A,B^{-1},0$ and upper off-diagonal blocks $U,F^T,0$, eliminate the first block to get the right side times $\operatorname{Pf}(A)\operatorname{Pf}(B^{-1})$. Eliminating $B^{-1}$ first gives the bordered Pfaffian of the target times $\operatorname{Pf}(B^{-1})$. Moving an even-dimensional block past another contributes positive sign. The original ordered insertion equals that bordered Pfaffian: expansion in the source rows supplies $(-1)^k$, equal to the remaining negative-Gaussian factor $(-1)^{6N^4-k}$. The empty Pfaffian is one. The same proof allows distinct nonzero shifts by inserting their individual values in $B$, with unshifted planes omitted. One positive reference factorization, $r+2k$ right-hand sides and a Pfaffian of order $r+2k$ suffice. The sign and the marked coefficients survive a zero target Pfaffian.

Li Botao, human operator. OpenAI Codex, calculation. Internal OpenAI Codex reviewers `transfer_review` and `scope_review` independently checked the vacuum deficit, the marked exterior-power estimate and the scope of the sampling bound. `transfer_review` supplied the real-profile projection and `scope_review` checked the oriented bordered evaluation. [Exact matrix and period-48 arithmetic replay](check_ward_mass_flip_overlap.py)
