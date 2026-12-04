# Complete Ward source coefficients on a positive reference mass disk

Wilson–Majorana B08/C14, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). At any positive reference bare mass $b$, let $p_b$ be the physical oriented Pfaffian at a fixed gauge field. For $2k$ ordered gluino rows $F_j$, write $I_z(F)$ for their complete undivided Berezin coefficient at bare mass $z$. The exterior norm of their wedge is the square root of their Gram determinant. All temporal seam signs, clover leaves and gauge multipliers are those of the original law. The November massive-QCD density comparison bounds a tested coefficient by integration against the source norm. Here the fieldwise bounds also cover complex target masses. [QCD coefficient pairing](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21)

## One uniform mass variable

The entire closed disk obeys
$$
 |I_z(F)|\le p_b (\sqrt{2}/b)^k\,\|F_1\wedge\cdots\wedge F_{2k}\|,
 \qquad |z|\le b .
$$
For real $z$ the [pointwise singular-value comparison](ward_positive_mass_sampling.md) gives the smaller constant $1/b$ per pair. To cover the disk put $X=D_z^\dagger D_z$, $Y=D_{\bar z}^\dagger D_{\bar z}$ and $Q=D_b^\dagger D_b$. The Wilson adjunction identity gives $Y=\gamma_5 D_zD_z^\dagger\gamma_5$, so $X,Y$ have the same eigenvalues including multiplicities at zero. Since $W=\operatorname{Re}D_0\succeq0$,
$$
 Q-(X+Y)/2=2(b-\operatorname{Re}z)W+(b^2-|z|^2)I\succeq0,
 \qquad Q\succeq b^2 I .
$$
For $l=2k>0$ choose projections $P,P'$ onto $l$ lowest eigenvectors of $X,Y$, respectively; degeneracies can be split arbitrarily. Write $n=12V$ for the dimension of the fine Wilson matrix. For $t>0$, determinant log concavity and determinant monotonicity on positive matrices give
$$
 t^l\!\prod_{j=1,\ldots,n-l\;\mathrm{largest\ eigenvalues}}\lambda_j(X)
 \le\det(X+tP)
 \le\det(Q+t(P+P')/2).
$$
The middle determinant equals $\det(Y+tP')$. Concavity at singular endpoints follows by a positive identity shift and continuity. The relative perturbation $Q^{-1/2}(P+P')Q^{-1/2}/2$ is positive, has rank at most $2l$ and trace at most $l/b^2$. Padding its nonzero eigenvalues to $2l$ by zeros and applying the arithmetic–geometric mean bounds the right side by $\det Q\,(1+t/(2b^2))^{2l}$. Set $t=2b^2$. The largest $n-l$ eigenvalues of $X$ are squared singular values of $CD_z$ and occur in skew pairs. Taking the fourth root bounds their product in Pfaffian units by $(\sqrt2/b)^k p_b$. Compressing to the complement of the source rows gives the stated exterior bound, also for a singular target. For $k=0$ the same concavity gives $\det X\le\det Q$, recovering the [earlier vacuum disk estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_theta_interface_control/response/sources/previous_source_domain.md#L115-L160). If $|z|<b$, taking $t=b^2-|z|^2$ gives $X/2+Y/2+t(P+P')/2\preceq Q$ and the alternative factor $(b^2-|z|^2)^{-k/2}$.

There is a constant-one bound on the full source norm. In an orthonormal fine basis let $I$ be any even set of source slots. Its complementary Pfaffian is a coordinate of an exterior power of the skew two-form. The sum of squared coordinates at fixed degree is unchanged by unitary skew normal form. Thus for any real $s\ge0$,
$$
 \sum_{I\;\mathrm{even\ source\ subsets}}s^{|I|/2}
 \left|\operatorname{Pf}\big((CD_z)_{I^c,I^c}\big)\right|^2
 = \det(X+sI_n)^{1/2}
 \le \det(Q+sI_n)^{1/2}.
$$
Here $I_n$ is the identity matrix. For the equality, each skew singular pair contributes its squared singular value plus $s$ to the product. For the inequality apply the same determinant concavity to $X+sI_n$ and $Y+sI_n$. The right side equals the same complete source sum at positive bare mass $b$, with its original fieldwise value. This controls every nonnegative scalar source weight $s$.

With $b=2d$ and $d=1/2592$, Cauchy's bound for the $j$th common mass derivative anywhere on $[-d,d]$ costs $j!d^{-j}$ in $Z_b$ units. For a two-history reading integrate the two row bounds on independent copies of the positive reference. If their resulting bound for one normalized determinant on $|z|\le2d$ is $M$, its Taylor polynomial through degree $J$ at zero has error at most $M2^{-J}$ on $[-d,d]$. This follows by summing the geometric tail of the Cauchy coefficient bounds. To certify the two raw endpoint signs, it suffices that this polynomial's odd part at $d$ exceeds the absolute value of its even part at $d$ by more than $M2^{-J}$. This condition uses the same positive reference units at both ends.

## Independent site masses with arbitrary ordered sources

Let $c_\alpha(F)$ denote the coefficient of the monomial with site exponents $\alpha_y$ in the original marked Pfaffian polynomial. Write $|\alpha|$ for their sum over the sites and let $K=32\cdot3^4(2+\sqrt2)$. At each gauge field,
$$
 \sum_{\alpha\;\mathrm{site\ mass\ monomials}} b^{|\alpha|}|c_\alpha(F)|
 \le p_b(K/b)^k\,\|F_1\wedge\cdots\wedge F_{2k}\|.
$$
In particular the same positive measure bounds all profiles $|z_y|\le b$ simultaneously. The left side also bounds taking arbitrary phases separately on different monomials.

First let $X$ be an accretive source perturbation of $D_0$ compatible with charge transpose and $\gamma_5$-Hermiticity. The normalized Pfaffian of $C(D_0+X+\operatorname{diag}z)$ has nonnegative scalar-mass coefficients. To see this define the antiunitary $J_C v=C^{-1}\bar v$. It squares to $-I$ and commutes with $\gamma_5$, since $C$ is unitary skew and $\gamma_5^TC=C\gamma_5$. At every site choose an orthonormal basis of pairs $(u,J_Cu)$ inside the two $\gamma_5$ eigenspaces. Each pair has $u^TCJ_Cu=1$, and distinct pairs are charge-orthogonal. Selecting a set of mass factors deletes whole pairs. After division by the site charge orientation their coefficient is the monic normalized Pfaffian on the complementary planes. The complement is invariant under both $J_C$ and $\gamma_5$. Its compressed Dirac matrix stays accretive and $\gamma_5$-Hermitian. Adding a common positive mass makes it nonsingular, and its normalized Pfaffian is real and positive by continuation from large mass. Reality also follows by squaring: the determinant is real on the real axis and monicity fixes the Pfaffian polynomial under conjugation. Passing to zero added mass proves nonnegativity, including at singular compressions. The empty complement gives one. Grouping the six plane variables of a site into a single mass adds coefficients of the same sign. The original negative-exponential action contributes the common factor $(-1)^{6V}=1$ for the unmarked Pfaffian.

For the marked case divide first by the exterior norm and use orthonormal rows; linear dependence gives zero. A pair of source columns $u,v$ then generates the skew perturbation $uv^T-vu^T$. Let $B=C^{-1}(uv^T-vu^T)$, of norm at most one and rank at most two. Its charge transpose $C^{-1}B^TC$ equals $B$. The operation $\sigma(B)=\gamma_5 B^\dagger\gamma_5$ preserves charge compatibility. Decompose $B=B_1+iB_2$ with $B_1,B_2$ fixed by $\sigma$ and of norm at most one. The span of the ranges of $B,B^\dagger$ is invariant under $J_C$, since $J_CB^\dagger J_C^{-1}=B$. Include its $\gamma_5$ image and let $P$ project onto the resulting space of dimension at most eight. It supports both $B_1,B_2$ and commutes with $J_C,\gamma_5$. The matrices $P$, $P+B_1$ and $P+B_2$ are all accretive, charge-compatible and $\sigma$-fixed, of norm at most two and rank at most eight. Their linear combination
$$
 B=(P+B_1)+i(P+B_2)-(1+i)P
$$
recovers the original source direction.

Choose one of the three accretive directions per source pair and give it a real strength $0\le t_i\le b$. At positive mass $b$ each successive update has determinant ratio of modulus at most $3^8$: the preceding accretive inverse has norm at most $1/b$, and the update has rank at most eight and norm at most $2b$. Its positive Pfaffian ratio is at most $3^4$. By coefficient positivity the weighted coefficient sum of the resulting mass polynomial equals its evaluation at the uniform mass $b$, bounded by $3^{4k}p_b$ throughout the real source cube.

Each source variable enters its Pfaffian to degree at most four by the rank bound on its skew perturbation. The Markov derivative inequality on $[0,b]$ costs $32/b$ per variable. It holds in the weighted coefficient norm as well: apply the scalar inequality after any unit-norm linear functional and take the supremum. Differentiate once in each variable at zero. The source exponential gives the original ordered product up to a unit sign; the mixed derivative has no factorial. Multilinearity through the displayed decomposition costs at most $(2+\sqrt2)^k$. This proves the weighted coefficient bound.

For the vacuum, the nonnegative coefficients give an exact parity test. Jointly weighting a gauge field and an exponent vector by $e^{-\beta E}c_\alpha(1)d^{|\alpha|}/Z_d$ defines a probability (with Haar measure on the links). Its mean of $(-1)^{|\alpha|}$ is $Z_{-d}/Z_d$. For marked clover rows the coefficient bound controls total variation; each coefficient retains its own sign or complex phase. The physical endpoint still requires the signed mixed Ward rows on independent histories.

## Sampling a target row without a target-mass inverse

At a fixed field use the ordered unit charge planes of the proof. For one of the above real accretive perturbations $X$, give each of the six planes per site its own mass variable. At common mass $b$ the nonnegative coefficients times the corresponding powers of $b$, divided by $p_X(b)$, form a probability on subsets of the planes. Here $p_X$ denotes the oriented Pfaffian with $X$ added. For a target plane mass $z_j$ the random product of $z_j/b$ over the selected planes has expectation $p_X(z)/p_X(b)$ and modulus at most one when $|z_j|\le b$.

This subset can be sampled by successive conditional probabilities. In the current skew matrix $A$ delete all previously selected pairs, set previously rejected masses to zero and keep undecided masses equal to $b$. For a pair in slots $i,j$ ordered so its charge entry is $+1$, its inclusion probability is
$$
 b\,\frac{\partial_{b_{ij}}\operatorname{Pf}(A)}{\operatorname{Pf}(A)}
 = b(A^{-1})_{ji}.
$$
The variable $b_{ij}$ here varies only the scalar mass on this pair. This is the logarithmic derivative of its multiaffine conditional polynomial. Thus the number is real in $[0,1]$. Deleting this pair selects its coefficient, and setting its mass to zero selects its constant term. An initial positive reference and a positive-probability choice leave a strictly positive conditional normalization. A zero-probability branch is never needed. Planes with target mass $b$ may be left undecided once all the changed planes have been sampled. If the measured target mass is $-b$ on every plane the product is the parity sign of the selected subset.

For a prescribed set $M$ of $k$ native charge pairs there is a direct marked estimator. If $S$ is the sampled set from the unperturbed reference, multi-affinity gives
$$
 \frac{\partial_M p(z)}{p_b}
 = b^{-k}\,\mathbb E\left[\mathbf1_{M\subseteq S}
   \prod_{j\in S\setminus M}\frac{z_j}{b}\right].
$$
Here $\partial_M$ differentiates once in the mass of each designated pair. The equality follows by differentiating each monomial before inserting the target masses, including at $z_j=0$. The ordered row insertion in the negative Gaussian carries $(-1)^k$ for these positively oriented pairs.

To include $2k$ arbitrary ordered source rows, use the three charge-compatible directions for each source pair as above. For each resulting degree-four source variable, its derivative at zero is the exact weighted sum of evaluations at $0,b/4,b/2,3b/4,b$, with weights
$$
 (-25,48,-36,16,-3)/(3b).
$$
The first derivative of the negative Gaussian inserts minus the ordered row pair, so the mixed derivative is multiplied by $(-1)^k$ to recover the original row word. Include the polarization coefficients and multiply the conditional product by the positive ratio $p_X(b)/p_b$. This ratio is the positive square root of $\det(I+D_b^{-1}X)$; the determinant lemma reduces the determinant to the rank of $X$, at most $8k$. Average the stencil exactly or draw a term with probability proportional to the absolute weight and restore its phase and total absolute weight. The latter estimator has modulus at most
$$
 \left[3^4(2+\sqrt2)\frac{128}{3b}\right]^k
 \|F_1\wedge\cdots\wedge F_{2k}\| .
$$
On independent positive-sea gauge fields it estimates the original signed row in $Z_b$ units. Separate fields and conditional draws give the two factors of each Ward determinant. The finite-field recursion below checks both branch updates and the exact product expectation. For the raw unmarked parity at period 48, a [fieldwise determinant bound](ward_mass_flip_overlap.md) gives an exponential lower bound on the sample count for relative precision.

## Four positive comparisons per ordered pair

The weighted absolute coefficient bound above holds with $K=4$ on individual charge planes, hence also after grouping masses at a site. For $2k$ rows of definite chirality it holds with $K=2$. There is a finite estimator with envelope $(4/b)^k\|F_1\wedge\cdots\wedge F_{2k}\|$ for arbitrary rows.

Start with orthonormal columns $u,v$ of definite chirality for each source pair, and use its matrix $B=C^{-1}(uv^T-vu^T)$ from above. Write $E=B^\dagger B$, $H=BB^\dagger$ for its rank-two initial and final projections. For a phase $\zeta$ among $1,i,-1,-i$, the following directions $X$ preserve both charge transpose and $\gamma_5$ adjunction:
$$
\begin{aligned}
 X&=E+H+\zeta B+\bar\zeta B^\dagger
    =(B+\bar\zeta E)(B+\bar\zeta E)^\dagger
    &&\text{for equal chiralities},\\
 X&=\zeta B-\bar\zeta B^\dagger
    &&\text{for opposite chiralities}.
\end{aligned}
$$
Charge transpose reverses products and exchanges $E,H$. Conjugation by $\gamma_5$ multiplies $B$ by the product of the two chiralities. In the first line $X$ is positive and its rank is at most two because the factor on the right acts only on the range of $E$. In the second line $E$ projects onto the span of $\bar u,\bar v$ and $H$ onto that of $C^{-1}u,C^{-1}v$. They are orthogonal: the self-pairings vanish by skew symmetry and the cross-pairings vanish by opposite chirality in the charge basis. Thus $X$ is skew-Hermitian of norm one and rank at most four.

For any previous updates, let $D$ be the current matrix at reference mass $b$ and add $sX$ with $s>0$. Its real part stays at least $bI$, and the four positive Pfaffian ratios are computed from $D$ by the determinant lemma. For equal chiralities the ratio is affine in $s$ by rank. Its phase average is
$$
 1+\tfrac{s}{2}\operatorname{tr}\big(D^{-1}(E+H)\big)\le 1+2s/b ,
$$
since $\operatorname{tr}(E+H)=4$. For opposite chiralities the ratio is quadratic at most, with the linear coefficient of phase average zero. Its modulus at each phase is at most $(1+s/b)^2$ by rank and the inverse norm bound. Letting $s$ tend to infinity bounds the quadratic coefficient by $b^{-2}$, so the four ratios average at most $1+(s/b)^2$.

Choose the phase with probability proportional to its reference ratio, then multiply the reading by its conjugate phase times the mean of the four reference ratios divided by $s$. Do this successively for all pairs and evaluate the final mass profile by the occupation sampler. The conditional probabilities telescope: at fixed phases their product times these factors is $4^{-k}$ times the product of conjugate phases divided by the strengths, times the final reference Pfaffian in the original reference units. This last ratio combines with the final occupation expectation to give the target polynomial in those units.

The four-phase Fourier projection recovers exactly the coefficient for one $CB$ insertion per pair. For equal chiralities the Pfaffian is affine in that pair's strength. For opposite chiralities $CB$ and $CB^\dagger$ are each skew of rank two, so their squares as exterior two-forms vanish, and the quadratic term carries phase one. These facts hold with all other updates present and coefficientwise in every mass. The negative Gaussian supplies $(-1)^k$ for the original ordered word. At $s=b$ the reading costs at most $3/b$ per equal-chirality pair and $2/b$ per opposite-chirality pair. For a weighted absolute coefficient sum, the final occupation law has total mass one. Thus the same envelope bounds that sum; retaining arbitrary $s$ on the equal pairs and letting those strengths grow in the inequality reduces their factor to $2/b$ as well.

The factor $2/b$ for an equal-chirality pair is attained by a finite comparison as well. Process opposite-chirality pairs first with $s=b$. For each subsequent equal-chirality pair replace its finite positive update by the coefficient of $s$ itself. If the current positive Pfaffian is $p(b)$ and $q_\zeta$ is this coefficient as a polynomial in the plane masses, then
$$
 q_\zeta(b)/p(b)=\tfrac12\operatorname{tr}(D^{-1}X).
$$
After previous coefficient extractions $X$ in this formula is its orthogonal compression to the remaining coordinates. It is still positive of rank at most two and commutes with charge conjugation and chirality. Each nonzero compressed $X$ equals a positive scalar times the projection onto one charge plane: its positive eigenspaces have even dimension by the antiunitary charge symmetry squaring to minus one. In a compatible orthonormal basis its Pfaffian coefficient is that scalar times the Pfaffian on the complementary space. This also shows $q_\zeta(b)>0$ for every nonzero direction. Choose the phase proportionally to $q_\zeta(b)/p(b)$ and pass to this complement. Multiply the reading by $\bar\zeta$ times the four-point mean of the ratios. If this mean is zero the marked reading is zero. The mean is at most $2/b$ because $\operatorname{tr}(E+H)\le4$ after compression. These factors telescope just as before, using the normalizations of the successive coefficient polynomials.

For nonuniform target masses, the remaining original plane projections need not be disjoint after these deletions. Each compressed projection is still positive with rank zero or two and preserves charge and chirality. Selecting its mass coefficient deletes its range and supplies the positive scalar eigenvalue; rejecting it sets that individual mass to zero. Repetition proves that the resulting multiaffine mass polynomial has nonnegative coefficients, including when the final massless compression is singular. With all masses set to $b$ the compressed projections sum to the identity on the remaining space, so their total mass term is still $bI$. The subset estimator of modulus at most one therefore applies in precisely the original mass variables. Equivalently all the required weights can be computed by positive-rank-two Pfaffian differences at fixed field.

For general ordered rows first factor out their exterior norm by Gram–Schmidt, with linearly dependent rows giving zero. Decompose each unit row into its orthogonal chiral parts. The sum of their two norms is at most $\sqrt2$. Sample a nonzero component proportionally to its norm and restore that sum as a weight. Within each resulting chiral word, Gram–Schmidt preserves chirality because opposite chiralities are orthogonal. The remaining exterior Jacobian is at most one for the normalized components. This gives the factor $2^k$ for arbitrary rows, including complex ones. [Exact ordered phase and contact checks](check_ward_chiral_phase_sampling.py)

Li Botao, human operator. Internal OpenAI Codex reviewer `scope_review` derived the scalar-disk projection and determinant estimate and the finite-rank source argument. Reviewer `scope_review` also derived the chiral phase directions and checked the conditional normalization and the improved constants. Internal OpenAI Codex reviewer `transfer_review` checked the symmetry-completed rank, the site-pair orientations and the weighted coefficient norm.

[Exact scalar-plane, source-norm and singular-compression checks](check_ward_positive_mass_coefficients.py)
