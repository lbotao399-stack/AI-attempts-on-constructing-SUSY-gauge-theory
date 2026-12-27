# Determining the first reduced differential by two odd shell operations

This paper proves two statements on the selected adjoint overlap functional. Both use the existing short-distance comparison for centered separated fields. Neither needs a nonzero chiral two-point constant, a periodic auxiliary state, a gap estimate or a pairing on high physical fields.

1. At every fixed order, after removing the free pairs, the normalized physical differential divided by a **single coefficient** converges to the explicit jet differential (2). The coefficient is nonzero eventually. It can be read in the order-three jet sector. The proof uses two families of even shell densities with odd shell operators. In particular it requires no commutator identity for a mixed density and its varied density.
2. At $N=14$, weight three, charge zero modulo four and opposite spin zero, the comparison complex has zero cohomology. So does the physical associated graded in that sector. One can check the decisive rank statement with [61 explicit invariant polynomials](Diagrams.md).

The conclusion concerns separated fields. Higher differentials and contact operations on products with coincident arguments require separate arguments.

## 1. Statement of the field comparison

Use the massless SU(2) adjoint Majorana overlap, periodic gauge links, trivial center background, the four antiperiodic spin axes, all saturations and the original denominator. Keep the selected coupling, the limit at fixed period followed by the selected period limit, zero vacuum energy and the analytic hypotheses of the inputs, including their November assumptions. Work over the complex numbers. Let $U$ be the centered quotient by vanishing against every separated word. Use $q=Q_-$ in the reflection of Ring (1), exchanging the spin groups and reversing the physical charge, $p_i=P_{+i}$, $d_i=P_{-i}$, $i=1,2$. Write $n$ for the left weight, $j$ for the opposite spin, $w$ for the field top and $c_{\rm ph}$ for the charge modulo four. The differential $q$ lowers both $2n$ and $c_{\rm ph}$ by one and preserves the filtration by $\beta=w+n$. All cohomologies at a filtration bound use the shifted adjacent bounds in $w$.

Take an odd formal color vector $c$ with zero constant coefficient and an even formal color vector $b$. Use ordinary derivative jets $c_A,b_A$ in the two directions $p_i$, with $|A|\ge1$ for $c_A$ and $|A|\ge0$ for $b_A$. A multi-index on a letter denotes differentiation followed by evaluation at zero. Put
$$
 \mathcal A=\big(\Lambda(c_A)\otimes\mathbb C[b_A]\big)^{\mathrm{SU}(2)}_{>0},
 \quad N=\sum_{c_A}|A|+\sum_{b_A}(|A|+2),
 \quad r=\#\{\text{odd letters}\}.
$$
The subscript excludes constants. The one-letter calculation of Ring (9) identifies the free $q$-cohomology with this space. The free survivors have
$$
             2n=N-r,\qquad c_{\rm ph}=-r\pmod4,\qquad
             w=2n+3r/2,\qquad \beta=3N/2.                      \tag{1}
$$
Use the color cross product for the Lie bracket with the Grassmann coefficients in their displayed order. Define the odd derivation
$$
       \delta c_A=\left.p^A[c,c]/2\right|_0,\qquad
       \delta b_A=\left.p^A[c,b]\right|_0 .                       \tag{2}
$$
Here $p^A$ means the ordinary multi-index derivative, without raising spinor indices. The constant term of $c$ is set to zero **after** differentiation. Jacobi gives $\delta^2=0$ on the full jet formulas and the zero-constant ideal is stable. On invariant polynomials $[\delta,p_i]=0$. The differential preserves $N$, raises $r$ by one and preserves the number of even letters.

The commutator on an individual truncated jet $u$ is $[\delta,p_i]u=[c_i,u]$, because the missing constant term would contribute precisely that derivative. Moving the odd parameter $c_i$ to the left through the preceding factors gives the simultaneous infinitesimal color action on a polynomial. This explains why commutation is asserted on the invariants.

Fix any integer $L\ge6$. At interior normalization level $l$ write $M=a_l^{-1}$ in the units of Ring. Denote by $T_l$ the normalized physical differential after the free cancellation in §2 at $\beta\le3L/2$. For a direction $v$ write
$$
              Z_v=c_v\cdot c_{vv},\qquad X_v=c_v\cdot[c_v,c_v].
$$
The subscript $v$ denotes $p_v$. The output of $T_l Z_v$ is necessarily $\zeta_l X_v$, with a scalar independent of $v$, by (1), the charge and the opposite spin.

**Theorem 1.** For every such finite cutoff and every fixed system of complements as in §2, $\zeta_l\ne0$ for all sufficiently large interior levels and
$$
              T_l/(-\zeta_l)\longrightarrow\delta,
        \qquad \zeta_l\to0,\qquad M^{4\epsilon}|\zeta_l|\longrightarrow\infty,
        \qquad \epsilon=1/100 .                                    \tag{3}
$$
The convergence holds on the filtered space in any fixed norm. In particular, for each $N\le L,n,c_{\rm ph},j$, the dimension of the physical cohomology on the corresponding associated graded of $U$ is bounded above by the dimension of the cohomology of (2). No preservation of the number of even letters by the physical differential is required. Here the associated graded means the complex on a single $\beta$-grade before taking cohomology.

The statement is per finite cutoff. It neither identifies the full physical differential with (2) nor excludes further cohomology loss. A normalization on a larger cutoff can use the same lower coordinates. The coefficient in (3) refers to the chosen normalized coordinates, with the color bracket and the definitions of $Z_v,X_v$ fixed.

## 2. Cancellation and a lower bound on the curl column

At a fixed $\beta$ the field complex is finite. For a free monomial of $m$ letters with spinor polynomial degrees $k,h$ in the two spinors, one has $w=m+(k+h)/2$, $k-h\le 2m$ and $n\ge-k/2$. Thus $\beta\ge m+h/2\ge w/2$. Spin Theorem 3(c) gives the same dimensional cutoff on the physical side. Choose a common reference for all orders involved. The convergence of the normalized equation kernels to the free kernels and Spin Theorem 3 permit a nested choice of fixed free complements at all these orders. In detail, choose representatives of the free quotient extending those already chosen on each smaller space. Their images are a basis modulo the nearby equation spaces by a nonzero minor. The projections along these equation spaces tend to the free projections. The changes of reference preserve the filtration. Identify the opposite rotation, weight torus and charge actions with the free ones by averaging the identity as an intertwiner over these compact symmetries. This gives a filtered map tending to the identity, since the finite generator matrices converge and hence the group matrices converge uniformly. The phase-corrected, pulled-back
$$
                d_l=\text{phase}\cdot M^{-1/2} I_l^{-1}q I_l
$$
now tends to the free differential $d_0$. We absorb the near-identity changes into the notation $I_l$ on the chosen complements.

Choose homogeneous equivariant splittings of the free complex
$$
              Y\oplus d_0Y\oplus\mathcal A_{\le L}.
$$
Here the last summand consists of the surviving jet representatives. Replacing the second summand by $d_lY$ is a filtered invertible change tending to the identity, since a pair has the same assigned $\beta$. The first two summands now form a contractible subcomplex. Set $h_ld_ly=y$ for $y\in Y$, and $h_l=0$ on the first and last summands. Restrict $1-d_lh_l-h_ld_l$ to the last summand to obtain $i_l$, and project along the pair subcomplex to obtain $\pi_l$. Then
$$
     T_l=\pi_l d_l i_l,\qquad d_l i_l=i_l T_l,\qquad
     \pi_l d_l=T_l\pi_l,\qquad \pi_l i_l=1 .
$$
These maps are filtered and uniformly bounded and converge to their free versions, in particular $T_l\to0$. The pair cancellation is valid on all the subcutoffs and on their consecutive quotients. At fixed weight $i_l$ cannot increase the assigned field top. On a homogeneous input in (1) the only possible output grades of $T_l$ are $N-4s$ with $r$ replaced by $r+1-4s$, $s\ge0$.

There is a quantitative lower bound on the column $B=b\cdot b$. The physical sector $(j,n,c_{\rm ph})=(0,2,0)$ through four is one-dimensional by Curl Theorem 1. Its free vector $B$ is already a free cohomology representative. Consequently $i_lB$ spans the normalized physical line. Curl gives a fixed vector $B_*$ in that line with $qB_*=C\ne0$ at top $9/2$. The sector of $C$ is absent through $7/2$, as in Ring §4. From the two bounds of Ring (5),
$$
        \|I_l^{-1}B_*\|\le C_1 M^{2\epsilon},\qquad
        \|I_l^{-1}C\|\ge C_2 M^{1/2-2\epsilon} .
$$
For the latter inequality project onto the top quotient, where the fixed vector has a nonzero image. Lower pieces of the representative do not contribute. Write $I_l^{-1}B_*=\lambda_l i_l B$. The bounded left inverse gives $|\lambda_l|=O(M^{2\epsilon})$. Taking norms in $I_l^{-1}C=(\mathrm{phase})^{-1} M^{1/2}\lambda_l i_l T_l B$ gives the asserted bound. The mirror statement is recorded in Curl §6. The weight-$3/2$ scalar at top $7/2$ in Curl carries the other charge.

Since $d_li_lB=i_lT_l B$, boundedness of $i_l$ and its left inverse gives
$$
                       \|T_l B\|\ge C_3 M^{-4\epsilon}.             \tag{4}
$$
All constants may depend on the finite cutoff.

Put $t_l=\|T_l\|$. Take any accumulation point $T$ of $T_l/t_l$. It has norm one. In the following sections we prove that it is a scalar multiple of (2).

## 3. The rules satisfied by an accumulation point

We need the product, the translations $p_i$, and the free limits $H_g(E,V)$ of the shell in Ring (6). The shell profiles are the radial profiles there and $g$ is a homogeneous polynomial of degree $m$ in the two holomorphic coordinates. The identities are
$$
 \begin{split}
 T(EV)&=(TE)V+(-1)^{|E|}E(TV),\\
 {}[T,p_i]&=0,\\
 T H_g(E,V)&=-H_g(TE,V)+(-1)^{|E|+1}H_g(E,TV).
 \end{split}                                                       \tag{5}
$$
Each operation is used with its inputs and its assigned output in range. These upper assignments in $N$ are $N_E+N_V$, $N_V+1$, and $N_E+N_V-2-m$, respectively. The only shell densities needed for the left input are $B$ and $Z_v$, with $m=1,2$ for $B$ and $m=1$ for $Z_v$, together with their variations on the right of (5).

Here is the argument at the smaller scale $t_l$. Use a pair of smooth thin profiles of integral one in disjoint balls, with zero higher moments through an arbitrarily large fixed order, for the product. Such profiles exist in either ball by correcting the moments of one bump successively by its derivatives. Integrate the translated pair against $M^4 f(z)\,dz$ as in Ring Lemma 1. An input in normalized coordinates is represented by the physical class $I_l u$ on the unnormalized shape $\varphi(M(\cdot-z))$. Derivative labels amount to differentiated fixed shapes in the scaled variables by Short §1. For the shell use Ring (6) divided by $M^{3/2-m}$, times the phase that normalizes the opposite charge. This division and the phase are the same for both varied inputs. The assigned output orders in $w$ are
$$
     w=w_E+w_V\quad\text{or}\quad w=w_E+w_V-5/2-m,
$$
respectively. Varying either input increases this assigned order by $1/2$.

The smallest assignment in a shell used here is $w=5/2$ for $B,S$ and $m=2$. This is the zero target of odd parity allowed by Expansion §1. For each Taylor order $a$ use $\max(w-a,w_{\min}-1)$. Derivatives of a scaled profile including $f$ can be taken on each entire Taylor term. Varying either input increases the assigned $w$ by $1/2$ and decreases the assigned weight by $1/2$, leaving the same output bound in $\beta$.

Expansion Theorem 2 gives bounded bilinear output matrices in the normalized coordinates, converging to the prescribed free expansions. For unit inputs the error beside any fixed separated exterior, after centering and realizing the output as a local field on $f$, is $O(M^{3-w+3\epsilon})$. For the product the factor $M^4$ multiplies the error $M^{-w-1+3\epsilon}$. For the shell, the extra factor is $M^{1-m}M^{1/2}$ before the stated division. In the expansion of $f$ in the second thin shape the term of derivative order $a$ uses order $w-a$ and factor $M^{-a}$, with the zero target below the lowest field order. This is exactly the estimate in the proof of Ring Lemma 1. Continue the Taylor expansion to the required fixed exterior seminorms. A final output profile of integral one and sufficiently many zero moments replaces its convolution with $f$ by $f$ within the same bound by Ring (5). The constructions are multilinear in the finite list of normalized inputs, so these estimates and free limits hold also on varying bounded vectors.

For the product use the separated Ward rule. For the shell, moving $q$ past the opposite charge gives the extra term with a $d_i$ derivative of the density. Its integral vanishes by integration by parts, commuting the two $d_i$'s on the cutoff and using $d_i g=0$. This is the computation of Ring Lemma 2 with both input variations retained. Moving $q$ past the varied density gives the last sign in (5). To estimate the output variation first move the charge onto the fixed exterior by Spin (3). The normalization contributes $M^{-1/2}$. For the other two terms apply the estimate at $w+1/2$, since the normalized variations of the inputs are bounded. The vacuum part cancels by the same Ward rule. The physical error in the chain rule is now $O(M^{3-w-1/2+3\epsilon})$. A fixed finite set of detecting exterior tests gives this bound in the physical output space, since its dimension is finite. Ring (5) at $w+1/2$ gives the normalized error
$$
                         O(M^{-1+5\epsilon})=o(t_l)                \tag{6}
$$
by (4). Project to the output weight and charge and their shifted values in the varied terms, using the intertwining with $q$. For the shell the output weight is $n_E+n_V-(1+m)/2$ and the charge is $c_E+c_V+1$ modulo four. The products add the weights and charges. The normalized translations use the exact commuting relation of Spin §8 and converge to the free $p_i$ by the coordinate formula after Spin (17).

Keep separate bilinear matrices for the unvaried tops and for each of the two raised assignments. The shell phase and the power of $M$ are common to these three matrices. Upon precomposition by $i_l$ and postcomposition by $\pi_l$, the chain identities replace every differential by $T_l$ before division by $t_l$. The error after division is $O(M^{-1+9\epsilon})$.

For a lower input the free closedness at the enlarged assigned order follows already by taking the limit of the same chain estimate without division by $t_l$ on closed free inputs. Thus only finite Taylor truncations are needed. At fixed weight a decrease of $4s$ in $N$ lowers the actual top by $6s$. The free integer charge $k$ fixes the cohomological top $2n-3k/2$, so every higher homogeneous component of that closed expansion is exact.

Precompose the two-input chain rule with $i_l$ on each input and postcompose with $\pi_l$. After dividing by $t_l$, every differential in that rule is $T_l/t_l$. The error tends to zero by (6). The bilinear maps themselves need only converge ordinarily. In particular no bound on the ratio of their free-limit errors to $t_l$ is used. At the free limit the product on the jet representatives is the ordinary graded product, since there are no contractions and the higher Taylor moments were suppressed. The shell is Ring Lemma 4(a). For a varied input with lower $N$, expansion to the original assigned output order gives the same projected shell at that lower degree. Indeed on closed free inputs the entire free shell is closed by the integration by parts just given. Its homogeneous field pieces are separately closed and have the fixed shifted weight and the shifted **integer** free charge. Equation (1) determines a unique field top for cohomology with those labels. The higher Taylor terms and the graph without contractions cannot contribute on that top. The argument is componentwise on each homogeneous part of the varied input, as in Ring §4. This proves (5) without imposing a multiplication of physical separated classes at a point.

## 4. The two odd operations determine the limit

Write $x_i=c_i$, $S=x_1\cdot x_2$, $J_i=x_i\cdot b$, $C^0=x_1\cdot b_2-x_2\cdot b_1$. By (1) and the opposite spin the only choices at the following positions are
$$
 TS=TX_v=0,\qquad TJ_i=\alpha p_i S,\qquad
 TB=\gamma C^0,\qquad TZ_v=\zeta X_v.                               \tag{7}
$$
In detail the first two have weight zero. The dots $c_i\cdot c_{jk}$ decompose into the spin $1/2$ spanned by $p_iS$ and the spin $3/2$ spanned by $Z_v$. Three odd jets of total order three couple to an alternating color tensor and hence symmetric spinor indices. At $N=4,r=1$ the only scalar is $C^0$, since the $c_{ij}\cdot b$ string is symmetric. Lower grades are absent in these tests.

There is an identity $J_1 X_1=0$, as $X_1$ uses all three color components of $x_1$. Apply (5). The term $(c_{11}\cdot x_2)X_1$ of $(p_1 S)X_1$ is nonzero, whereas its other term has a repeated $x_1$ component. Thus $\alpha=0$. With linear $g$, $H_g(B,S)$ is a combination of $J_i$, while $H_g(C^0,S)$ yields translations of $S$ by Ring Lemma 4(b). Formula (5) applied to this pair gives $\gamma=0$.

The explicit derivation (2) kills $S,J_i,B,X_v$ and sends $Z_v$ to $-X_v$. We check the needed commutators with (2) including the relative sign for the varied density. Normalize $H_g(B,-)$ up to an overall nonzero constant to the odd derivation $A_g$ of jets induced by
$$
                   A_g c=g b,\qquad A_g b=0 .
$$
As usual a substitution on a jet is prolonged by differentiating its whole right side before evaluation. For $g$ of degree one or two this respects $c(0)=0$. It anticommutes with (2), since the two components of the anticommutator before evaluation are $g[c,b]+[gb,c]$ and $[gb,b]$, both zero.

Put $p=p_v$, $x=pc$, $y=p^2c$. For $Z_v$ and $X_v$, both shells act only on $b$. With the **same** nonzero normalization their substitutions are
$$
  H_g(Z_v,b)=-p(gy)-p^2(gx),\qquad H_g(X_v,b)=-3p(g[x,x]).           \tag{8}
$$
Indeed the opposite odd charge varying the $s$-th odd jet gives the sign $(-1)^{s-1}$. The new letter contracts with an even $b$. Integrating by parts contributes $(-p)^a$ on a varied jet of order $a$, with one common kernel by Ring (11)–(12). The three cyclic contractions in $X_v$ agree, since the odd-letter sign is compensated by alternating the color indices. For $B$, the contracted letter crosses the preceding odd letters of the other input, giving exactly the odd Leibniz signs of $A_g$. These facts also fix the signs on an arbitrary ordered product in the second input.

For the two pure odd densities, the varied letter contracts with an even letter. Moving the remaining density factors to the receiving site contributes the sign of the preceding odd letters for $Z_v$, and contributes no sign for $X_v$. The contraction of an order-$a$ density letter with an order-$a'$ receiving letter gives $(-1)^{a'}(-1)^{a+a'}=(-1)^a$ times the same kernel constant. In particular the relative normalization survives a change of chirality.

For linear $g$, denote the first operator in (8) by $Z_{v,g}$. From
$$
  Z_{v,g}b=-2g p^3c-3(pg)p^2c
$$
one obtains
$$
                     \{\delta,Z_{v,g}\}=H_g(X_v,-).                 \tag{9}
$$
Indeed the terms involving the undifferentiated $c$ cancel. The result on $b$ is $-6g[x,y]-3(pg)[x,x]$, by differentiating (2) twice and three times. On $c$ both sides vanish. Thus $K=T+\zeta\delta$ kills all the seeds in (7), is a product derivation, commutes with $p_i$ and anticommutes with $A_g$ and $Z_{v,g}$ for the degrees just used. For (9), (5) and $TZ_v=\zeta X_v$ give precisely the opposite coefficient. In the rest of the proof scalar rescalings of the individual odd operators are immaterial.

For $v=e_1,\ g=z_1$, the odd Leibniz rule gives $Z_{e_1,z_1}J_1=3Z_{e_1}$, while $H_{z_1}(X_{e_1},J_1)=-3X_{e_1}$. This detects the relative sign on the first possible invariant receiver. Even an undetermined common ratio $\rho$ on the triple formula would give $\zeta(1-\rho)=0$ by (5) on $Z_{e_1},J_1$, which is sufficient for the anticommutator with $K$.

### 4.1. Two diagonal operators of degree zero

Fix $i\ne j$, let $a=A_i,\ d=A_j$ for a jet label $A$, and let $e_i,e_j$ denote the unit multi-indices. Take
$$
 U_i=A_{z_i^2},\quad V_i=-Z_{e_i,z_i},\qquad
 U_{ij}=A_{z_i z_j},\quad
 V_{ij}=-\tfrac16[t] Z_{e_i+t e_j,z_i}.
$$
The coefficient $[t]$ is taken in a cubic polynomial in the direction. Each operator preserves $N$, so the compositions below never leave the chosen cutoff. Their only nonzero substitutions are
$$
 \begin{array}{ll}
 U_i c_A=a(a-1)b_{A-2e_i},&
 V_i b_A=(2a+3)c_{A+2e_i},\\
 U_{ij}c_A=ad\,b_{A-e_i-e_j},&
 V_{ij}b_A=(a+1)c_{A+e_i+e_j}.
 \end{array}                                                       \tag{10}
$$
A term with a negative index is zero. The last formula follows by extracting the coefficient from $2z_i p_v^3c+3p_v^2c$. It is $6z_i p_i^2p_j c+6p_i p_jc$ before the factor $1/6$.

The even derivations $L_i=\{U_i,V_i\}$ and $L_{ij}=\{U_{ij},V_{ij}\}$ commute with $K$. They are diagonal, with the following eigenvalues.
$$
 \begin{array}{c|cc}
       &c_A&b_A\\ \hline
 L_i   &a(a-1)(2a-1)&(a+2)(a+1)(2a+3)\\
 L_{ij}&a^2d&(a+1)^2(d+1)
 \end{array}                                                       \tag{11}
$$
The eigenvalues add on a labeled product. On any finite list, projection to a specified pair of eigenvalues is a polynomial in the two commuting operators by interpolation. It therefore preserves $\ker K$. This construction avoids computing a shell with a mixed $c,b$ density acting on arbitrary inputs.

### 4.2. Generating the invariant algebra at the same cutoff

Color invariants are spanned by products of dots and alternating triples. To recall an elementary argument, realize the triplet as the symmetric square of a doublet. In degree $2s$ of doublets all invariant tensors are spanned by pairings. The noncrossing pairings have distinct leading words recording the left endpoints and their number $\binom{2s}{s}-\binom{2s}{s-1}$ equals the weight-zero minus weight-two dimension. Odd degree has no invariant. On passing to symmetric pairs, each contraction is a disjoint union of cycles, or traces of products of traceless two-by-two matrices. The anticommutator of two such matrices is their scalar pairing times the identity. Modulo shorter traces the trace is therefore alternating and vanishes above length three in the three-dimensional color space. Polarize first and impose the symmetric and exterior signs last. This proves the spanning assertion also for superpolynomials.

All pure odd dots through $N=3$ are in $\ker K$ by (7) and $p_iS$. The pure odd triples at $N=3$ are the polarizations of $X_v$. In a dot or triple of pure odd jets in the kernel, apply $p_i$. The increments of the two eigenvalues in (11) for the term raising a particular label $A$ to $A+e_i$ are
$$
                         6a^2,\qquad (2a+1)d .                      \tag{12}
$$
These determine $a,d$ separately, including $a=0$. Interpolation recovers every nonzero increment. Equal odd labels in a triple add with the same sign because both the color epsilon and the odd factors change sign under exchange. To reach an unequal pair of odd labels of total order at least four, reverse an increment of the shorter one when its order is at least two. Otherwise reverse an increment of the longer one, which has order at least three. Both choices avoid equality. In a triple one can reverse any derivative leaving a positive order. Induction generates all pure odd dots and triples.

Next apply $A_{z_i}$. It replaces $c_A$ by $a b_{A-e_i}$. For the two operators $L_i,L_j$ the eigenvalue changes are
$$
                       6a^2,\qquad 12d^2+12d+6 .                   \tag{13}
$$
They distinguish every contributing odd label, as $a>0$. Equal odd labels in a triple again add. Here the sign from moving the odd derivation past another odd jet cancels the exchange sign in the color tensor when aligning the new even labels. To produce $c_A\cdot b_B$, start with $c_A\cdot c_{B+e_i}$ choosing $i$ to avoid equality. Convert the remaining odd label to produce any even dot. For a triple replace each desired even $b_B$ temporarily by $c_{B+e_1}$ and convert successively. The desired even labels are distinct in a nonzero triple. Each conversion increases $N$ by one, so the construction respects the final $N$-bound. All products are now in the kernel by (5). The only seed product requiring a separate range check was $J_1X_1$ at six.

We conclude $K=0$ throughout the finite space. Thus **every** norm-one accumulation point satisfies $T=-\zeta\delta$, in particular $|\zeta|=\|\delta\|^{-1}$. Compactness in finite dimension gives $|\zeta_l|/t_l\to\|\delta\|^{-1}$ and the first convergence in (3) without a subsequence. Since $\delta B=0$, we have $\|T_lB\|/|\zeta_l|\to0$. Combining this with (4) proves the last limit in (3). Project the filtered convergence to each associated grade. At both adjacent arrows any nonzero minor of the limit persists for all sufficiently large levels. Rank-nullity and the contractible pairs of §2 prove the upper bound in Theorem 1.

## 5. A direct test on the single target space

**Theorem 2.** On the physical associated graded at $N=14,n=3,c_{\rm ph}=0,j=0$, equivalently at $w=18$ with those labels, the $q$-cohomology vanishes.

Here $r=8$ in the comparison space. We use a positive Hermitian form solely on the finite jet algebra over the complex numbers. This is independent of all reflection-positive forms of the physical functional. For the differential (2) and its adjoint let
$$
              D_{\rm pair}u=(\delta^*u,\delta u).
$$
Its kernel represents the cohomology. Indeed a cycle decomposes as its orthogonal projection onto the incoming image plus a vector in the kernel of the adjoint of the incoming arrow. Color and opposite rotations act unitarily for the metric below, so the same holds inside their simultaneous invariant space. It suffices to build the invariant vectors at the target and test $D_{\rm pair}$ on them. No spanning family in the neighboring invariant spaces is needed.

Use a color basis $f_u=x^{2-u}y^u$ for $u=0,1,2$ with bracket
$$
                  [f_i,f_j]=(j-i) f_{i+j-1}.
$$
Only terms in range are used. This is the adjoint representation, as seen by taking half the plane Poisson bracket on quadratics. It differs from the cross-product model only by a complex choice of basis and normalization. The coordinate functions on the components of a color vector use the dual basis. A letter $(e,d,a,u)$ has $e=0$ for $c$ and $1$ for $b$, $d=|A|$, $a=A_2$, and color component $u$. Its contribution to $N$ is $d+2e$. The two doubled Cartan weights are $2u-2,d-2a$. The color raising operator replaces $u$ by $u+1$ with coefficient $-(u+1)$, zero at $u=2$. The other raising operator replaces $a$ by $a-1$ with coefficient $a$. Give the monomial basis diagonal squared norms
$$
       \prod_{\text{letters}}\frac{\binom{2}{u}}{\binom d a}
                 \ \prod_{\text{distinct even letters}} m_\nu! ,  \tag{14}
$$
where $m_\nu$ is the occupation of an even letter. The single-letter norms make raising and lowering adjoint, and exterior and symmetric powers have the indicated Fock norms. In particular (14) is rotation invariant.

Order odd letters before even ones and then lexicographically. In $\delta$ a jet $A$ splits as $B+C=A$, with a first odd letter and a second letter of the original parity. The coefficient is $\binom AB(j-i)$ for their color coordinates $i,j$ with $i+j=u+1$, with the ordinary odd Leibniz sign. In an odd split use the two resulting letters in increasing order once, since the two color orders with the Grassmann exchange cancel the $1/2$ in (2). An odd component always has positive derivative order.

For the adjoint choose the reverse pair. Write $d_1,d_2$ for the two derivative orders. Before the signs the coefficient including the color bracket is
$$
           \binom{d_1+d_2}{d_1}(j-i)
             \frac{\binom2i\binom2j}{\binom2{i+j-1}} .               \tag{15}
$$
This follows by multiplying the split coefficient by the ratio of the single-letter norms in (14) and cancelling factorials. Choosing each identical even occurrence separately accounts for the remaining occupation factor, since the multiplicity of a merged even letter in the forward derivative cancels the corresponding factorial ratio. With zero-based positions $s<t$, moving the chosen pair to the front has sign $(-1)^{s+t-1}$ for two odd letters and $(-1)^s$ for one odd and one even. Put the merged letter first and sort with exterior sign, discarding repeated odd letters. These are exactly the formulas in the [checker](hodge14.py).

The following certificate uses the prime $1000003$. The count column is the dimension of the joint Cartan-zero space. The next column is the actual simultaneous invariant dimension in characteristic zero. The rank columns are certified lower bounds.

| $N,r$ | even count | Cartan zero | invariants | $\delta^*$ | $\delta$ | $D_{\rm pair}$ |
|---|---:|---:|---:|---:|---:|---:|
| 14,8 | 0 | 4228 | 46 | 36 | 10 | 46 |
| 14,8 | 1 | 975 | 15 | 14 | 1 | 15 |
| 14,8 | 2 | 16 | 0 | 0 | 0 | 0 |
| 14,8 | 3 | 0 | 0 | 0 | 0 | 0 |
| 18,12 | 0 | 8 | 0 | 0 | 0 | 0 |

For completeness the certificate has the following logic.

* Partition the derivative orders separately for the odd and even letters. On each block enumerate subsets or multisets of letters of each order. Compute the weight multiplicities $m_{ab}$ by integer convolution. The invariant dimension is $m_{00}-m_{20}-m_{02}+m_{22}$, by the two rank-one character subtractions. The odd and even counts in the table exhaust their ranges at $(14,8)$.
* Inside each block of positive invariant dimension take the joint kernel of the two raising matrices on Cartan zero. The two output weight spaces are disjoint. The modular kernel dimension agrees with the exact dimension above. Thus a rank minor invertible modulo the prime is also a full-rank minor over the rationals, and the modular kernel basis lifts to an actual invariant basis over the localization of the integers. The largest Cartan-zero block has dimension 1434.
* Apply the two explicit formulas to those kernel vectors. Their output monomials belong to disjoint odd counts, so concatenating the results computes the paired rank. Full column rank modulo the prime proves injectivity over the complex numbers. Complementary checks on the generators test the integer square-zero identity and the two raising commutators modulo the prime. Direct comparisons with (14) test both reverse operations on a representative monomial of each contributing block.

The row at $(18,12)$ is an extra dimension check. The first four rows establish injectivity for (2) on the whole required invariant space. Theorem 1 proves Theorem 2.

In divided derivatives with primal quadratic color coordinates, project the middle weight-zero space by the integer polynomial
$$
 P=\prod_{j=1}^{8+h}\left(j(j+1)-F_cE_c\right)
   \prod_{j=1}^{7-h}\left(j(j+1)-F_sE_s\right),
$$
where $h$ is the number of even letters. On weight zero $FE$ has eigenvalue $j(j+1)$ on spin $j$. In characteristic zero $P$ is a nonzero multiple of projection onto both singlets. Equivariance implies that $P\delta_7$ and $\delta_8P$ have the two required invariant ranks. Integer test columns reduced modulo $65537$ give lower bounds $36,10$ for $h=0$ and $14,1$ for $h=1$, exhausting the two middle dimensions. This supplies a second proof using the forward arrows. See the [independent calculation](Review.md#5-independent-check-of-the-middle-cohomology) and [source](forward.py).

## 6. Physical inputs

For Theorems 1–2 the physical inputs are the following files under **n1/research/overlap_adjoint_20261205** at the frozen tree **0d9f05203b3f9541830535dd9acb488aef6368af**, with their own declared analytic hypotheses. We use their reflected versions, exchanging the two spin groups and reversing charge. No finite matrix of a postulated nonlinear physical action is used.

| Name | Upstream file | Blob and input used |
|---|---|---|
| Spin | overlap_schedule_symmetry_dec26.md | 3d37f7dc1b91786a7556e9a66f32785911267f97, Theorems 1–3 and §8 |
| FE | overlap_schedule_field_equations_dec26.md | 674823e519b703f01a1f50f78ac91f3258a65b38, Theorem 1 |
| Short | overlap_schedule_short_distance_dec26.md | 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2, §1 |
| Charge | overlap_schedule_charge_equivariance_dec27.md | 774f7d196de902755b396a1c8f978bb5ead849b0, §4 |
| Curl | overlap_curl_identity_dec27.md | f37f07a161c5b09b9a96e44e9a544a7c2a681d17, Theorem 1 |
| Expansion | overlap_schedule_expansion_dec27.md | d30933e9051322c756825cefb24e514532ac7276, Theorem 2 |
| Ring | overlap_chiral_ring_relation_dec27.md | 4629843c811d36c8e112872260f01e1b62331204, Theorem 1(a), §§2–4 including (5), (6) and (9)–(12) |

The [source register](Inputs.md) gives the exact line ranges. The [independent AI review](Review.md) concerns §§1–5. The [integer diagram calculation](Diagrams.md) was added separately.
