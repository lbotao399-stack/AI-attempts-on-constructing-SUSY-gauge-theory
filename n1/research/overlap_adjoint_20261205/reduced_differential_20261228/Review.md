# Independent AI review of the first reduced differential

**Recommendation.** Accept Theorems 1 and 2 of [First](First.md), §§1–5, conditional on the stated continuum inputs. I found no counterexample. The lower bound on the curl column supplies the control needed to pass the Ward rules to every column of the reduced differential. The two shell operations then determine its leading term at every fixed cutoff. A separate computation using only the forward arrows gives exact ranks $36,10$ and $14,1$ in the two nonempty target blocks.

This review concerns the original manuscript before the insertions with SHA-256
**59c2d0692814e8b2fece11bdbc7d99a148f5c2725fcd47e4dd39bd32641c40ea**.
I checked the seven cited source blobs at commit
**4389351951c3d0d7d885a6ddcad02f286ae80fcb**. All seven coincide with those at the manuscript's commit **0d9f05203b3f9541830535dd9acb488aef6368af**. The two commits have different trees. The [input register](Inputs.md) lists the objects and the places used. The insertions now present in [First](First.md) make the most sensitive steps explicit.

## 1. The field complex and its nonzero scale

I use Spin, FE, Short, Charge, Curl, Expansion and Ring as named in the physical input table of [First](First.md). I take their stated continuum theorems and the underlying hypotheses as inputs. These include the selected functional, the prescribed limit order, zero vacuum energy, all separated-word tests and the inherited November assumptions. I have not reconstructed the measure, the estimates inside those packets, the anomaly or the nonzero curl identity. I have not assessed the marked contact problem or the implications proposed after Theorem 2.

**Chirality.** Exchange the spin groups in Spin (5)–(6) and Ring (1), and reverse the physical charge. Curl §6 explicitly gives the mirror of its Theorem 1. In this convention $q=Q_-$ has weight $-1/2$ and charge $-1$, the opposite charge $R_i$ has weight zero and charge $+1$, and $\{q,R_i\}$ is a common nonzero multiple of $d_i=P_{-i}$. The translation of a field pairs with the negative derivative of its test. With $p_i=P_{+i}$, a jet of $c$ of order $d>0$ has
$(2n,w,c_{\rm ph})=(d-1,d+1/2,-1)$.
For $b$ the tuple is $(d+2,d+2,0)$. Summing proves (1). In the one-letter complex multiplication by the excluded spinor coordinate pairs every target monomial containing it with a unique precursor. Passing to free superpolynomials and then to color invariants gives the positive-degree jet algebra. Total derivatives remain in this space.

**Finite cancellation.** For the free bidegrees of FIRST §2,
$$
 \beta\ge m+h/2,\qquad m+h/2-w/2=(2m+h-k)/4\ge0 .
$$
Spin Theorem 3(c) on consecutive tops transfers the bound. A reference through $w=3L$, enlarged for any auxiliary operations, suffices at $\beta\le3L/2$. FE Theorem 1 and Spin Theorem 3 allow fixed nested complements by the open minor criterion. Averaging the comparison map over the compact symmetries preserves each top, converges to the identity in normalized coordinates and matches the weight sectors. Continuous compact rotations can be covered by finitely many bounded exponential charts, so generator convergence suffices here.

The change $d_0Y\mapsto d_lY$ is invertible on each filtered space and its associated graded. With $h_l$ of §2, $h_l^2=0$ and $h_ld_lh_l=h_l$. Hence $1-d_lh_l-h_ld_l$ is a chain projection killing $Y+d_lY$ and inducing the identity on its quotient. This verifies both chain identities for $i_l,\pi_l$, including on a boundary grade. At fixed $n$, preserving the filtration bounds the field top. The shift of $2n$ and the charge congruence force
$$
 (N,r)\longmapsto(N-4s,r+1-4s),\qquad s\ge0 .
$$
No conservation of the number of $b$'s enters this step.

**Lower bound.** Write $I_l^{-1} B_*=\lambda_l i_l B$ using the unique physical line of Curl. By Ring (5) and the bounded left inverse, $|\lambda_l|\le C M^{2\epsilon}$. The nonzero vector $C=qB_*$ survives the quotient by top $7/2$. The state of weight $3/2$ and opposite spin zero at that lower top in Curl has the other charge. The top $9/2$ component of $I_l$ has norm at most $C M^{-1/2+2\epsilon}$. Consequently
$$
 c M^{1/2-2\epsilon}\le\|I_l^{-1}C\|
     =M^{1/2}|\lambda_l|\|i_lT_l B\| ,
 \qquad \|T_l B\|\ge c' M^{-4\epsilon}.
$$
Here phases have modulus one. This uses the upper bound for $I_l$ only on the top quotient. Lower components of $I_l$ could be much larger.

## 2. The analytic comparison at all columns

**Profiles and truncation.** The product profiles can have disjoint supports away from zero and vanishing moments about zero. Given an integral-one bump $\phi$, adding $\partial^A\phi$ for $|A|>0$ to a profile leaves all lower moments unchanged and changes its $A$-moment by $(-1)^{|A|} A!$. At the same total degree all other moments are unchanged. This gives a triangular construction with signed smooth profiles.

For the shell use the radial pair of Ring (6). The annulus supporting $d\chi$ and the unit ball supporting $\theta$ are separated in the scaled variables. The convolution cutoff is radial and identically one near the origin. Thus its detailed shape cannot change the contact coefficient in Ring (12). The profile-derivative convention of Short (3)–(4), (8) turns a normalized derivative into a derivative of a fixed shape. When a shape also contains $f$, first Taylor expand $f$, keeping the whole scaled profile derivative in each Taylor term.

For input tops $w_E,w_V$ the product is assigned $w=w_E+w_V$, and the shell $w=w_E+w_V-5/2-m$. The shell shifts the sum of weights by $-(1+m)/2$ and the sum of charges by $+1$. The derivative of the cutoff contributes $-1/2$ to the weight and $g$ contributes $-m/2$. Thus the shell output bound is $N_E+N_V-2-m$. The smallest shell assignment actually used is $B,S,m=2$, where $w=5/2$ equals the allowed zero space $w_{\min}-1$ of odd parity. Varying an input raises $w$ by $1/2$ and lowers the output weight by $1/2$, keeping the same $\beta$ cutoff.

For Taylor order $a$ apply Expansion Theorem 2 at
$\max(w-a,w_{\min}-1)$. The factor $M^{-a}$ gives error at most $O(M^{-w-1+3\epsilon})$, including the empty target. The center integral costs $M^4$. In the shell the extra factors from $g,d\chi,R_i$ are $M^{-m},M,M^{1/2}$, removed by the common shell normalization. Choose the output profile with sufficiently many vanishing moments. By Ring (5) its convolution error then fits inside $O(M^{3-w+3\epsilon})$. The Taylor remainder can be taken to the order required by the finitely many exterior seminorms. Terms past the last nonempty target add no coefficients to the output. This reconstructs the powers of Ring Lemma 1 for bounded normalized input vectors.

**Chain error.** Write $F_l$ for a normalized bilinear output and $F_l^{10}, F_l^{01}$ for the outputs formed with the first or second assigned top raised by $1/2$. Let $\eta=0$ for product and $1$ for shell. After projection to the indicated weights and charges, the operator identity with error is
$$
 d_l F_l(u,v)=(-1)^\eta F_l^{10}(d_lu,v)
    +(-1)^{|u|+\eta}F_l^{01}(u,d_lv)+R_l(u,v).
$$
For the shell the extra term is the integral of
$(d_1\chi)d_2 E-(d_2\chi)d_1 E$ times $g$ and the other factor. Integration by parts on the separated supports kills it since $d_ig=0$ and the mixed derivatives commute. Spin (3) moves the output variation to a fixed exterior, with factor $M^{-1/2}$. The vacuum term vanishes by the same identity with empty exterior. Both varied expansions have assigned top $w+1/2$. Finitely many detecting pairs of test functions and exteriors control the physical quotient norm, and Ring (5) gives
$$
 \|R_l\| \le C M^{3-w-1/2+3\epsilon}M^{w+1/2-4+2\epsilon}
          =C M^{-1+5\epsilon}.
$$
All matrices are between fixed finite spaces. The multilinear bounds are uniform on their unit balls. Translation commutation also follows directly by using a differentiated test in Spin (2) with the same surrounding cutoff. Spin §8 gives its normalized limit, including the profile derivative sign.

Now precompose with $i_l\otimes i_l$, postcompose with $\pi_l$, and only then divide by $t_l=\|T_l\|$. Each differential becomes $T_l/t_l$. The error is $O(M^{-1+9\epsilon})$. The three bilinear matrices only need ordinary convergence. This order of operations excludes an uncontrolled quotient of a free-limit error by $t_l$.

**Lower-grade inputs.** There is a finite-order check of the free closedness needed in FIRST §3. Take the same chain estimate without dividing by $t_l$, at the desired enlarged output order. Pass to the free limit on closed representatives. This proves closedness of the truncated free output. Equivalently the free Ward rule holds degree by degree in the finite Taylor expansion. The free differential has homogeneous shifts of top, weight and integer charge, so the pieces are separately closed. If an input has dropped by $4s$ in $N$, its actual field top is lower by $6s$ at fixed weight. At the corresponding integer charge $k$ the only survivor top is $2n-3k/2$. The graph without contractions and all higher shell Taylor terms lie above that top. They therefore give zero after cohomology projection. In the product the signed moments eliminate higher terms directly. This also permits replacing any closed representative by its homologous jet representative using the free chain rule.

## 3. Density signs and the two shell operations

The signs can be derived in the reflected convention by applying the mirror of Spin (6) directly to the ordered factors. Choose a nonzero constant $\kappa$ so that the contraction of $R_i b$ with $p_jc$ is $\kappa p_i p_j s^{-1}$, suppressing the color delta. The separated Ward rule gives the negative constant for $R_i p_jc$ with $b$, since the kernel is even. A derivative of order $a'$ on the receiving letter contributes $(-1)^{a'}$. Ring (12) contributes $(-1)^{a+a'}$, leaving $(-1)^a$ for a varied density jet of order $a$. The constant is independent of $a,a'$ by the Laplacian identity. In the Taylor expansion only the holomorphic terms reach the specified top. Every surviving antiholomorphic factor increases the dimension by two through the weight constraint.

For $B$ the two contractions have equal coefficients. The new odd letter passes the odd prefix of the receiver before contraction, giving the odd derivation $A_gc=gb,\ A_gb=0$ up to a nonzero common factor. For $Z_v$ and $X_v$ the varied letter is even and contracts only with $b$. Varying the $s$-th odd factor contributes $(-1)^{s-1}$. The remaining density factors must be moved to the receiving site, giving the Leibniz sign of an odd operator for $Z_v$, and of an even operator for $X_v$. In the triple, alternating color indices cancel the three variation signs upon relabeling. With the same normalization for both operations this gives
$$
 Z_{v,g} b=-p(gy)-p^2(gx),\qquad H_g(X_v,b)=-3p(g[x,x]),
 \qquad x=pc,\quad y=p^2c .
$$
All substitutions are prolonged before evaluation. For $C^0$ acting on $S$, the only needed contraction varies the $b$-jet. The antisymmetric combination cancels the second derivatives on $c$ and yields the translation along $(p_1g)p_2-(p_2g)p_1$, up to a common nonzero scalar.

Before removing $c(0)$, the graded Jacobi identity gives $\delta^2=0$. The ideal of its components is stable. After removal, $[\delta,p_i]$ on any letter $u$ is $[x_i,u]$. Its extension to an invariant vanishes by simultaneous color invariance with the odd parameter moved to the left. The anticommutator with $A_g$ vanishes on both letters. On the full formal series, before any truncation, one obtains
$$
 \delta p^2c=[c,y]+[x,x],\qquad
 \delta p^3c=[c,p^3c]+3[x,y].
$$
For linear $g$ the substitution reads $Z_{v,g}b=-2gp^3c-3(pg)p^2c$. In $\{\delta,Z_{v,g}\}b$, the terms involving $c$ without derivatives cancel against $Z_{v,g}[c,b]$. The remaining value is
$-6g[x,y]-3(pg)[x,x]=-3p(g[x,x])$. Both sides kill $c$. This proves (9) after prolongation. Taking the quotient earlier in this calculation could lose terms involving derivatives of $c(0)$.

**Smallest sign test.** Set $v=e_1,\ g=z_1$. On the invariant $J_1=x_1\cdot b$ of order three,
$$
 Z_{e_1,z_1}J_1=3Z_{e_1},\qquad
 H_{z_1}(X_{e_1},J_1)=-3X_{e_1},\qquad
 \{\delta,Z_{e_1,z_1}\}J_1=-3X_{e_1}.
$$
Reversing the relative sign produces a discrepancy $6X_{e_1}\ne0$. The order-two invariant $S$ contains no $b$ and cannot detect this sign. Even if the normalization of the triple shell were left as a factor $\rho$ times the displayed operator, applying (5) to $Z_{e_1},J_1$ after $TJ_1=0$ gives $\zeta(1-\rho)=0$. That identity alone would suffice for the commutator used below.

## 4. Determination on the entire finite space

The lowest nonzero color invariants are dots and triples. The selection rule leaves $TS=TX_v=0$, because lowering $n=0$ leaves the free survivor range. The six $c_i\cdot c_{jk}$ decompose as a doublet $p_i S$ and a quartet of polarizations of $Z_v$. The order-three triple has symmetric spin indices. The order-four scalar with $r=1$ is $C^0$, since $c_{ij}\cdot b$ is symmetric. These give (7), including uniqueness of the finite-level coefficient on $Z_v$.

The order-six test is decisive. In $T(J_1X_{e_1})=0$ the term
$(c_{11}\cdot x_2)X_{e_1}$ contains, for example, a nonzero multiple of
$c_{11}^1 x_2^1 x_1^1 x_1^2 x_1^3$.
The other term of $(p_1S)X_{e_1}$ vanishes. Hence $\alpha=0$. The linear $B$-shell on $S$ lies in the $J_i$ doublet and the $C^0$-shell gives a nonzero translation. Equation (5) forces $\gamma=0$. Since $\delta Z_v=-X_v$, the operator $K=T+\zeta\delta$ kills all the seeds. It commutes with translations and anticommutes with the indicated $A_g,Z_{v,g}$.

Here are independent details of the cutoff argument. For a jet with $a=A_i,d=A_j$ the two odd pairs in (10) respectively shift labels by $\pm2e_i$ and $\pm(e_i+e_j)$ while changing parity. The mixed positive shift follows from
$$
 [t]\{2z_i(p_i+t p_j)^3+3(p_i+t p_j)^2\}
       =6z_i p_i^2p_j+6p_i p_j .
$$
All four maps preserve $N$. The pair anticommutators are even derivations commuting with $K$. On the odd letters their diagonal entries are
$f(a)=a(a-1)(2a-1)$ and $a^2d$. On the even letters they are $f(a+2)$ and $(a+1)^2(d+1)$. They act additively on a product, including when the labels are repeated.

For a translation in direction $i$, the two increments on an odd letter are $6a^2,(2a+1)d$. Together these recover $a,d$, even for $a=0$. For the conversion $A_{z_i}$, the two pure-axis operators give increments $6a^2,12d^2+12d+6$ on a contributing odd letter. These also recover the label. Joint interpolation on the finite product span therefore isolates every distinct nonzero increment and preserves $\ker K$. No diagonal assumption on $T$ or $K$ is involved.

For completeness, color invariants in tensor powers of the doublet are spanned by pairings. The left endpoints of a noncrossing pairing determine its leading word and recover the pairing by a stack. Their number is the difference of the dimensions of weights zero and two. Symmetrizing each doublet pair into a triplet gives cycles of traceless two-by-two matrices. Their scalar anticommutator makes a trace alternating modulo products of shorter traces. An alternating multilinear form in more than three triplets vanishes. Polarization and passage to the symmetric and exterior quotients thus leave dots and triples as algebra generators.

For a pure odd dot of total order at least four, decrease the shorter label when its order is at least two and otherwise the longer label. The predecessor has positive, distinct labels. For triples any decrement preserving positive order works. Identical odd labels sum with equal signs under permutation because the color tensor and the odd interchange both change sign. This proves by translation and interpolation that all pure odd dots and triples are killed. To obtain $c_A\cdot b_B$, choose $i$ with $A\ne B+e_i$ before converting the second label. A second conversion gives even dots. In a triple convert the temporary $c_{B+e_1}$'s one by one. Even labels of a nonzero triple are distinct. For equal temporary odd labels the odd derivation sign cancels the transposition of color indices. Every conversion costs just one unit of $N$, and all predecessor and product orders fit the final cutoff. The sole separate seed test needs $L\ge6$.

It follows that on the whole finite space $T=-\zeta\delta$. The nonzero map $\delta$ already acts on $Z_{e_1}$. Every norm-one limit therefore has $|\zeta|=1/\|\delta\|$. By compactness $|\zeta_l|/t_l$ converges to that positive number. Normalizing the whole matrix by $-\zeta_l$ removes any subsequential phase. Also $T_l\to0$ and $\|T_lB\|/|\zeta_l|\to0$, so the lower bound in §1 gives $M^{4\epsilon}|\zeta_l|\to\infty$. This proves all three assertions of (3) at each fixed cutoff.

At a single associated grade both adjacent matrix limits persist on their nonzero minors. Their rank lower bounds subtract from the same middle dimension, since the arrows compose to zero. The canceled pairs are contractible on that grade. This proves the physical cohomology upper bound without assuming that passing to a graded space commutes with cohomology.

## 5. Independent check of the middle cohomology

**The proposed Hodge test.** In the manuscript's dual color basis, the raising coefficient $-(u+1)$ and the lowering coefficient $-(3-u)$ are adjoint for squared norms $\binom2u$. In the spin factor the coefficients $a,d-a$ are adjoint for squared norms $\big(\binom{d}{a}\big)^{-1}$. For a split $A=B+C$ the factorial identity is
$$
 \binom AB
 \frac{\binom{d_1+d_2}{a_1+a_2}}{\binom{d_1}{a_1}\binom{d_2}{a_2}}
 =\binom{d_1+d_2}{d_1}.
$$
This proves the spin factor of (15). The color metric supplies the remaining ratio. Removing two odd entries at positions $s<t$ gives $s+t-1$ transpositions of odd letters. For an odd and an even entry the number is $s$. The factorial of an occupied even species cancels the forward multiplicity of a merged letter and supplies the number of choices of the removed occurrence. The compact group metric implies equivariance of the adjoint. The characteristic-zero invariant dimension fixes the rank of the raising constraints. If a minor of that full rank is invertible modulo the prime, solving with its pivot variables over the local ring lifts the modular kernel. This is enough for the stated characteristic-zero implication. I inspected the proposed checker before constructing the following separate certificate.

**A forward calculation.** The [new script](forward.py) uses divided derivatives and primal color indices. Let $u_i$ be the three components in the original dual convention. Replace each jet by
$$
 (X_0,X_1,X_2)_A=\frac{1}{A!}(u_2,-u_1/2,u_0)_A ,
$$
and use $Y_i$ for the same change on the even letters. Substituting in (2) gives
$$
 \delta X=(2X_0X_1,\ X_0X_2,\ 2X_1X_2),\qquad
 \delta Y_k=t(X_iY_j-X_jY_i),
$$
where $(i,j,t)$ is the corresponding ordered pair and factor in the first formula. Products denote ordinary coefficient convolution. Odd constant terms are absent. The script uses exterior bit sets and the signs of moving newly created letters through them. The two pairs of Lie algebra operators in these coordinates act by the primal coefficients $i,2-i$ for color and by $a+1,b+1$ for divided derivatives $(a,b)$ when the source derivative to be decreased is positive. Integer checks on all 630 generators through order 14 verify square zero, the four commutators and the two Cartan relations.

Let $C_r$ be the joint weight-zero space at $N=14$ and fixed even count $h$. On $C_8$ form the integer operator
$$
 P_8=
 \prod_{j=1}^{8+h}\big(j(j+1)-F_c E_c\big)
 \prod_{j=1}^{7-h}\big(j(j+1)-F_s E_s\big).
$$
In a weight-zero line of spin $j$, $FE$ acts by $j(j+1)$. Color has spin at most $8+h$ and the sum of the derivative degrees is $14-2h$. Thus over the rationals this operator annihilates all nonsinglets and is a nonzero scalar on simultaneous singlets. Equivariance of $\delta$ implies
$$
 \operatorname{rank}(P_8\delta_7)=\operatorname{rank}(\delta_7|_{\rm inv}),
 \qquad
 \operatorname{rank}(\delta_8P_8)=\operatorname{rank}(\delta_8|_{\rm inv}) .
$$
For the first identity, split the source into its trivial and nontrivial summands. An equivariant map from a nontrivial irreducible to the trivial representation vanishes. The second identity follows from the image of $P_8$.

The program applies these two integral maps to fixed seeded test columns modulo $65537$. Any successful rank witness is a lower bound over the rationals because the chosen column entries themselves lift as integers. No probability estimate, modular semisimplicity, Hodge theory, reverse arrow or modular kernel lifting enters the independent computation. The dimensions follow from direct enumeration and character subtraction in characteristic zero.

| $N,r,h$ | $m_{00},m_{20},m_{02},m_{22}$ | Singlets | Incoming rank | Outgoing rank |
|---|---|---:|---:|---:|
| 14,8,0 | 4228,3688,3800,3306 | 46 | 36 | 10 |
| 14,8,1 | 975,851,822,713 | 15 | 14 | 1 |
| 14,8,2 | 16,14,12,10 | 0 | 0 | 0 |
| 14,8,3 | 0,0,0,0 | 0 | 0 | 0 |
| 18,12,0 | 8,6,6,4 | 0 | 0 | 0 |

For each nonempty block the two lower bounds sum to the exact middle dimension. Since $\delta^2=0$, they are exact and the compared cohomology is zero. The order-18 row is an additional dimension check only. At $N=14,n=3$ one has $r=8$, $w=18$, $\beta=21$, and $c_{\rm ph}=0$. Applying §4 at $L\ge14$ proves the asserted physical associated-graded vanishing for $j=0$.

The [verified stdout](forward.txt) includes the pivot rows. [Inputs and reproduction](Inputs.md) record the script, source objects and checks. This calculation tests the finite comparison algebra. The Ward estimates and the nonzero physical scale remain analytic claims under the inputs stated in §1.
