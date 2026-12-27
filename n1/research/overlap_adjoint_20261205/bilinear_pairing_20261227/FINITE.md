# Finite comparison, two multiplicity lines and a double-image criterion

This appendix proves the finite inputs of [the pairing theorem](PROOF.md) in $U$. It uses the mirrored conventions of Ring, with $q=Q_-$ of charge $-1$, undotted weight $-1/2$ and dotted spin zero. All references use the [same fixed tree](README.md). The [code](verify.py) and [output](verify.txt) certify the finite calculations. We give the comparison argument because an equality of characters alone would not decide these ranks.

For clarity, the mirror operation here exchanges the two spin factors and reverses the charge. Reflection §5 (13) includes the reversal sign inside a field. Reflection preserves the top and the separated null space, by reflecting every test as well. Symmetry 555–559 and 569–576 and Older fields Theorem 2(c) identify the two current multiplets under this operation. Reflecting the flux identity of Symmetry (2) therefore transports the dotted variation to an undotted component up to a nonzero normalization and a spin-frame change. One can choose the frame so it is $Q_-$. Curl 392 states the mirror explicitly. This justifies the mirrored vanishing and derivative identities used here. Equivalently the free shell calculation can be made in the exchanged spin frames. The normalization of the separated *number* in (4) of the main proof uses linear parity separately.

## Bounded complexes

Filter by $\beta=w+n$ on the terms of fixed $c-2n\bmod4$. Each bound gives a finite complex. Indeed, for $m$ free letters with total two-spinor degrees $k,l$,
$w=m+(k+l)/2,\ k-l\le2m,\ n\ge-k/2$, so $w+n\ge m+l/2\ge w/2$. Symmetry Theorem 3 and Ring §2 identify the dimensions in the filtered physical terms. In nested complements to the free null spaces the normalized maps converge to the free ones by FE Theorem 1 and Symmetry Theorem 3. The same holds on the graded pieces because the changes of reference and the normalized identifications preserve the filtration. To fix the weight, opposite spin and charge spaces one may average the identity intertwiner over the compact group, obtaining a filtered change tending to the identity. The phases in Symmetry need no limit. Ranks of both adjacent maps are at least their limiting ranks for sufficiently large levels. This gives an upper bound on homology.

By reflected Ring (9) the free cohomology consists of the positive-degree color invariants in odd letters $c_I=p^Ic$, $|I|\ge1$, and even letters $b_I=p^I b$, $|I|\ge0$, where $b=F_{++}$, $p_i=\partial_{+i}$ in the reflected frame. The auxiliary $c$ has no undifferentiated letter. Denote the algebra by $\mathcal A$. Count an odd jet by $d=|I|$, an even jet by $d=|I|+2$. With $N=\sum d$ and $r$ odd letters one has
$$
                 2n=N-r,\quad c_{\rm phys}=-r\bmod4,\quad
                 w=2n+3r/2,\quad \beta=3N/2.                      \tag{10}
$$
In particular no negative weight occurs in bounded cohomology, using the same free comparison on the bounded complex. No continuous internal charge on the physical space is being assumed.

The comparison applies separately at every prescribed finite bound of the same physical module. The onset of the free approximation may depend on that bound. We use the single cutoff $\beta\le21$ only to sharpen the ranks at the surviving candidates in the two sectors.

## A first comparison differential

Use $\beta\le21$ and all its subbounds. Let $M=a_j^{-1}$ in reference units, $\epsilon=1/100$, and $d_j$ be $I_j^{-1}q I_j$ multiplied by $M^{-1/2}$ and the phase of Symmetry Theorem 3. Split the free complex as $L\oplus d_0L\oplus\mathcal A$ with homogeneous complements. Replacing $d_0L$ by $d_jL$ is filtered and near the identity. Set $h_j(d_j l)=l$ and $h_j=0$ on $L,\mathcal A$. The projection $1-d_jh_j-h_jd_j$ restricts on $\mathcal A$ to an inclusion $i_j$, and $\pi_j$ projects to $\mathcal A$ along $L\oplus d_jL$. These give bounded chain maps for the reduced differential $T_j=\pi_jd_ji_j$, with $d_ji_j=i_jT_j,\ \pi_jd_j=T_j\pi_j$. The discarded pairs are contractible on every subbound and on its graded piece.

Write $t_j=\|T_j\|\to0$. Reflected Curl Theorem 1 and Ring (5) imply $t_j\ge c_0M^{-4\epsilon}$. Indeed the input in spin $(2,0)$ at weight two through top four is a single free cohomology line, so no cancelled pair meets that input. Its fixed physical generator $B_*$ has normalized norm at most $CM^{2\epsilon}$, while $C=qB_*$ is nonzero with no lower top in its sector (reflected Ring 275–279). Its normalized norm is at least $c_1 M^{1/2-2\epsilon}$ by projecting $I_j\widehat C$ to the last top. Use the uniform bound on $i_j$ and the factor $M^{-1/2}$. Pass to a subsequence with $T_j/t_j\to T$, of norm one. Formula (10) allows $N\to N-4s,\ r\to r+1-4s$ for $s\ge0$.

### Why the free product and shell constrain $T$

For the ordinary free product, the translations and the actual free shell $H_g$ in reflected Ring (6), with the indicated order of the two insertions, the needed identities are
$$
 \begin{aligned}
 T(EV)&=(TE)V+(-1)^{|E|}E(TV),& [T,p_i]&=0,\\
 T H_g(E,V)&=-H_g(TE,V)+(-1)^{|E|+1}H_g(E,TV).
 \end{aligned}                                                       \tag{11}
$$
Use products through $N_E+N_V\le14$, translations through $N_V+1\le14$ and shells with both inputs in range and output $N_E+N_V-2-\deg g\le14$. Only shells specified below are used.

Here is the quantitative step in (11). Before cancellation take the product of two thin fields on smooth disjoint shapes integrated in the common center against $M^4 f(z)\,dz$. Use shapes of integral one and zero moments through every needed positive order about zero. These can be signed, since derivatives of a bump in each prescribed ball solve the triangular moment equations. Choose the final smoothing shape the same way. The output order is $w_E+w_V$. For the shell the order is $w=w_E+w_V-5/2-\deg g$, and divide by $M^{3/2-\deg g}$ and the phase for the opposite charge. Keep this divisor also for varied inputs.

For either operation of order $w$, Expansion Theorem 2 and Ring 134–153 give a bounded normalized bilinear output with its free limit and physical error $O(M^{3-w+3\epsilon})$ beside each fixed separated test. For the product this is $M^4 M^{-w-1+3\epsilon}$. For the shell each Taylor derivative of $f$ lowers the required order by one and supplies $M^{-1}$. Terms below the first field order use the empty subtraction there. Continue the Taylor expansion through the required fixed exterior seminorms. Smoothing $f$ costs arbitrarily high fixed powers by the moments. For derivative coordinates use the fixed differentiated shapes in scaled variables, as in Short (3). This is a finite matrix argument, so a finite basis of such shapes suffices.

Apply the graded Ward identity to the raw separated operations. For the shell the mixed-bracket term integrates to zero by $d_i g=0$ and commuting $d$'s as in Ring Lemma 2. Keep the variation on the second input too. Moving the normalized variation to the exterior costs $M^{-1/2}$ on the preceding error, while each varied input is bounded in normalized coordinates and has its estimate at $w+1/2$. Numbers vanish by the Ward identity or covariance subtraction. A fixed separating family and Ring (5) therefore give a defect in normalized coordinates of at most
$$
 C M^{3-w-1/2+3\epsilon}\,M^{w+1/2-4+2\epsilon}
                     =O(M^{-1+5\epsilon})=o(t_j).
$$
Project the output and its variation into corresponding sectors. The shell shifts the sum of weights by $-(1+\deg g)/2$ and the sum of charges by $+1$. The product adds the labels. For translations use the exact scaled derivative identity following Symmetry (17). Compose with $\pi_j$ and $i_j$ and divide the chain rule by $t_j$. Each differential becomes $T_j/t_j$, so the ordinary convergence of the other matrices suffices. No free-limit error is divided by $t_j$.

The shell has output bound $\beta_E+\beta_V-3-3\deg(g)/2$. Varying either input or the output shifts its top bound and weight oppositely, leaving this bound unchanged. Sector projection on the output is paired with projection to the shifted sector on its variation.

There are no contractions between surviving letters in the ordinary product. The moments remove positive Taylor terms. For the shell, Ring Lemma 4 gives the leading operation. When an input has dropped by $4s$ in $N$, the matching shell output has dropped by $6s$ in field top. Higher Taylor terms on these free closed inputs are individually closed in each homogeneous degree. They have the specified weight and **integer free** charge. Formula (10) allows cohomology at just one dimension for those two labels, so the extra terms disappear on projection, as in Ring 292–301. This establishes (11).

### Identification and generation

In ordinary derivative notation let $D$ be the odd derivation
$$
        Dc_I=p^I[c,c]/2|_0,\qquad Db_I=p^I[c,b]|_0
$$
using the color cross product and setting $c(0)=0$ after differentiation. Jacobi gives $D^2=0$. It commutes with $p_i$ on invariants since the discarded undifferentiated $c$ terms act by a simultaneous infinitesimal color rotation.

Put $x_i=c_i,\ S=x_1\cdot x_2,\ J_i=x_i\cdot b,\ B=b\cdot b,\ C^0=x_1\cdot b_2-x_2\cdot b_1$. For a direction $v$, put $Z_v=c_v\cdot c_{vv}$ and $X_v=c_v\cdot[c_v,c_v]$. Formula (10) and dotted rotations give
$$
 TS=TX_v=0,\quad TJ_i=\alpha p_iS,\quad TB=\gamma C^0,\quad TZ_v=\zeta X_v.
$$
Indeed the two odd letters at $N=3$ give spins $1/2,3/2$, the three give the symmetric cube, and at $N=4,r=1$ the only scalar comes from $x_i,b_j$ antisymmetrized. No lower terms are possible. Since $J_1X_1=0$ but $(p_1S)X_1\ne0$ by the term $c_{11}\cdot x_2$, $\alpha=0$. For linear $g$, $H_g(B,S)$ lies among the $J_i$ and $H_g(C^0,S)$ supplies the nonzero translations of $S$ by Ring Lemma 4(b). Hence $\gamma=0$.

The model $D$ kills $S,J_i,B,X_v$ and sends $Z_v$ to $-X_v$. We record the relative shell signs since the generation argument uses the same rule for $D$. For $B$ the substitution is proportional to $c_I\mapsto p^I(gb)$, zero on $b_I$, and it anticommutes with $D$ on invariants by $g[c,b]+[gb,c]=[gb,b]=0$. For $Z_v,X_v$ only $b$ is replaced. With $p=\partial_v,\ x=pc,\ y=p^2c$ the respective replacements up to a common nonzero factor are
$$
                   -p(gy)-p^2(gx),\qquad -3p(g[x,x]).
$$
Indeed the variation of the $i$-th odd factor gives $(-1)^{i-1}$, the replacement is even and has the same contraction with $b$, and (11)–(12) of Ring give $(-p)^j$ from $j$ differentiations. There are three identical terms for $X_v$. Expand the first expression as $-2g p^3c-3(pg)y-(p^2g)x$. Since $D(p^3c)=[c,p^3c]+3[x,y]$ before evaluation, its anticommutator with $D$ on $b$ gives $-6g[x,y]-3(pg)[x,x]$, exactly the second replacement. Terms involving $c$ cancel with the action on $[c,b]$. Prolong these substitutions to jets. Thus $K=T+\zeta D$ kills the seeds, is a derivation and commutes or anticommutes with the needed translation and $B,Z_v$ operations.

The invariant tensors are spanned by products of dots and alternating triples. Indeed, replace each color triplet by a symmetric pair of two-spinors. In even tensor degree $2m$ the noncrossing alternating pairings of two-spinors are independent by the leading monomials marking their left endpoints. Their Catalan count equals the weight-zero minus weight-two multiplicity. Odd degrees have no invariants. After symmetrizing the pairs the contractions give cycles of traces of traceless two-by-two matrices. Modulo shorter traces adjacent arguments anticommute by the polarized quadratic matrix identity, so the trace is alternating and vanishes in lengths greater than three. Apply graded symmetry after polarization.

In lengths two and three each admissible sorted multiset of jet labels contributes one independent color tensor, since the projected tensor is nonzero and has a distinct multiset. An equal odd pair in a dot or an equal even pair in a triple gives zero. Dots through degree three are spanned by $S,J_i,p_iS,Z_v$, and triples at three by $X_v$. Linear $B$ modes on $X_v$ span the $x_i x_j b$ triples. Linear $Z_v$ modes on these replace $b$ by a nonzero multiple of $(p_vg)c_{vv}$, giving the other triples at four. For all remaining degrees through 14 use the following operations from strictly lower degrees.

* The two $p_i$ increment each jet in turn.
* Constant and linear $B$ modes substitute $b_I$ and $I_i b_{I-e_i}$ for $c_I$.
* Constant $Z_v$ modes, polarized, substitute $c_{I+J}$ with $|J|=3$ for $b_I$.

The last two operations are odd. The function **span_check** constructs these maps on *divided* Taylor jets, with coefficients conjugated by the factorial change of basis, and the graded signs including the alternating sign of a triple. Every tested matrix has full row rank modulo 65537, hence over $\mathbb C$. The last dot and triple dimensions are 909 and 5908. Thus $K=0$ through the cutoff and $T=-\zeta D$, with $\zeta\ne0$ by norm one. In particular $T$ preserves $N$.

On the associated graded, the adjacent ranks of the reduced complex are at least the corresponding ranks of $D$. When the two neighboring homologies of $D$ vanish, square-zero and the two more distant lower bounds give matching upper bounds on both adjacent ranks. The middle dimension is then exact in the physical graded complex. This comparison uses no assertion that the full interacting differential is $D$.

## Independent rank calculation

Use divided Taylor jets in the color basis $(F,H,E)$ of $\mathfrak{sl}_2$, with $[H,E]=2E,\ [E,F]=H,\ [H,F]=-2F$. This Lie algebra is the complexified triplet with its cross product up to change of basis and common scale. For each $N,r,k$, with $k$ the number of even jets, split the monomials further by their jet orders and types. In each such pattern the two commuting raising maps have a simple action. On color coordinate functions take the derivation with rows of ${\rm ad}(F)$, raising the label in the order $F,H,E$. On a divided jet with exponents $i,j$, the dotted raising map gives $(i+1)$ times the jet $i+1,j-1$ for $j>0$. The code checks both commutators with $D$ and $D^2$ on each generator over the integers.

On the joint weight-zero space quotient out the sum of these two images from weights $(-1,0)$ and $(0,-2)$ in ordinary color and doubled dotted weights. Over characteristic zero this quotient is naturally the singlet space by the elementary irreducible strings. Its dimension is
$m_{0,0}-m_{-1,0}-m_{0,-2}+m_{-1,-2}$.
The code counts these integers by type and order without random sampling. On each pattern needed for elimination the modular relation rank is checked against this characteristic-zero codimension. Patterns of zero multiplicity may be discarded directly over $\mathbb C$. On all other used patterns the relation pivots therefore lift to a basis over the rationals with denominators prime to 65537. Reducing $D$ on quotient representatives computes the reduction of that rational map. A nonzero modular minor certifies a lower bound over $\mathbb C$. No assertion of modular semisimplicity is required.

In increasing $k$ starting at zero the entries give (dimension, incoming rank lower bound, outgoing rank lower bound).

| $N,r$ | Singlet blocks |
|---|---|
| 6,1 | (0,0,0) (1,0,1) (1,0,1) |
| 6,2 | (1,0,1) (3,1,2) (2,1,0) |
| 6,3 | (1,1,0) (2,2,0) |
| 8,4 | (8,3,4) (9,7,2) (2,2,0) |
| 10,4 | (10,1,9) (36,20,16) (9,7,2) (0,0,0) |
| 10,5 | (22,9,13) (22,16,5) (3,2,1) |
| 10,6 | (15,13,2) (5,5,0) (1,1,0) |
| 14,8 | (46,36,10) (15,14,1) (0,0,0) (0,0,0) |
| 14,9 | (11,10,1) (1,1,0) (0,0,0) |
| 14,10 | (1,1,0) (0,0,0) (0,0,0) |

At $N=6,r=2,k=2$ the previous dimension is one and the next is zero. At $N=10,r=5,k=1$ the previous row bounds the incoming rank by $36-20=16$, and the next dimension is five. Hence the two comparison classes exist and are unique. Both neighbors vanish after summing over $k$ at each line. The same dimensions hold for the physical associated graded. Only $D$ was split by $k$.

Summing over $k$, the reduced middle dimensions are $6$ and $47$. At the first line the neighboring dimensions bound the two ranks above by $2,3$. At the second line the more distant lower bounds give upper bounds $55-28=27$ and $21-2=19$ by square-zero. These agree with the adjacent lower bounds in the physical graded complex.

## The extra image at top ten

For $N=8,r=4$ a possible one-dimensional defect remains. It is spanned at the comparison stage by
$$
              F_0=(p_1^2S)(p_2^2S)-(p_1p_2 S)^2 .
$$
This is a closed singlet. Setting all letters in one color direction kills every $D$-image. The determinant survives, for example in the monomial containing $c_{111},c_2,c_1,c_{222}$. The function **determinant** checks this independently and also reduces the vector against incoming columns.

We show this direction belongs to a limiting **physical** incoming space. The normalized scalar $\bar\varphi$, after fixing a scalar at each level, tends to $S$ in free coordinates. Its normalized limit is closed, and the closed line at this scalar top and charge is precisely $S$ by (9) of Ring and the absence of lower sources. The scaled translation identity in Symmetry §8 gives $p_i p_jS$ from $p_i p_j\bar\varphi$ with a common normalization for the three entries. These top-five components are nonzero by that limit. By reflected Curl, $p_i p_j\bar\varphi=q p_j\mathsf a_i^*$, with primitive through $9/2$. The norm of the pulled-back primitive relative to the pulled-back field is $O(M^{-1/2+4\epsilon})$. Apply the first bound in Ring (5) to the primitive and the second to the nonzero top-five projection of the field.

In each product of the determinant choose the first factor exact and the second closed. Apply the integrated product construction above at orders 10 and $19/2$ to the product and its primitive product. The physical errors are $O(M^{-7+3\epsilon})$ and $O(M^{-7+7\epsilon})$, the latter including the primitive norm. Move $q$ by the exterior Ward identity. At order ten the inverse-coordinate factor $M^{6+2\epsilon}$ gives distance $O(M^{-1+9\epsilon})$ to the actual image in normalized coordinates. The limiting product is $F_0$, since there are no same-chirality contractions. Project to weight two, charge zero and dotted spin zero, then take the top ten quotient. These projections commute with the shifted $q$-map. The limit remains $F_0$ after the cancellation projection $\pi_j$.

Take a convergent subsequence of the normalized incoming subspaces along the comparison subsequence. Their limit also contains ${\rm im}\,D$ by convergence of the rescaled graded differential. Thus the extra independent vector raises the required incoming rank by one. In the reduced graded target of dimension $19$ the limiting incoming space thus has dimension at least $12+1$. The outgoing rank is at least $6$, so square-zero leaves no defect. This proves physical graded vanishing at $N=8,r=4$. In this sector through top ten the only other possible $N$ is 4, where the unique line at top four fails closure by reflected Curl Theorem 1. Descent by graded boundaries gives
$$
                   H(10;2,0)=0.                                     \tag{12}
$$
In particular each required cycle admits a primitive through $19/2$.

## Exhaustion of the two sectors

There are six undifferentiated odd components. Every further odd letter costs at least one unit of $2n$. Hence $r\le6+2n$. At $(n,c)=(2,2)$ this leaves $r=2,6,10$, and at $(5/2,3)$ it leaves $r=1,5,9$. In either case $N=6,10,14$. The table gives exactly one line in the first sector at 7 and one in the second at $25/2$. In particular the possible source at $37/2$ vanishes. The additional check $(N,r)=(18,12)$ has no singlets for any $k$. This last check is unnecessary once the arrow is known to be nonzero.

A closed vector can always be lowered past a vanishing graded position by subtracting the variation of a lifted graded primitive. The same operation lowers an oversized primitive without changing its output. To lift the top-seven line to a genuine cycle, start with any lift. Its variation lies below $15/2$ at weight $3/2$ and charge 1, where (10) would require $r\ge3$, hence $w\ge15/2$. Thus one can lower the variation all the way to zero by corrections of the lift. Lower target groups vanish, so the class of the lift is unique. These arguments terminate at each finite bound.

## Joint representatives and the double image

For each finite bound $w$ and charge $c$ use the complex on the projective line of undotted charge directions,
$$
 E_i=\mathcal O(i)\otimes U_{\le w+i/2,c-i}^{j_R=0},\qquad
 d_\lambda=\lambda_1 Q_++\lambda_2 Q_- .
$$
Rotations imply constant ranks. Use the holomorphic action obtained by complexifying the finite spin representations. Let $K_i,I_i,\mathcal H_i$ be the kernel, incoming image and cohomology bundles. At $Q_-$ the stabilizer lowers weights and the tautological line has weight $-1/2$. Filtering by increasing weights gives successive quotient lines of degree $i+2s$ for field weight $s$, with multiplicity the corresponding bounded cohomology. Every $s\ge0$ by free comparison. No splitting for the triangular stabilizer is necessary.

Global sections of $K_0$ are jointly closed fields. They surject onto sections of $\mathcal H_0$ because $H^1(I_0)=0$, as $I_0$ is a quotient of $E_{-1}$. The kernel is $H^0(I_0)\cong H^1(K_{-1})$ using the two vanishings for $\mathcal O(-1)$. It is a quotient of $H^1(I_{-1})$ since $H^1(\mathcal H_{-1})=0$, and thus a quotient of $H^1(E_{-2})$ since there is no second cohomology. A generator with coefficient $v$ of the latter group is $v/(\lambda_1\lambda_2)$. Apply $d_\lambda$, split $Q_+v/\lambda_2+Q_-v/\lambda_1$ between the two charts and apply $d_\lambda$ again. The result is $\pm Q_+Q_-v$, with $v$ of top at most $w-1$ and charge $c+2$. Conversely any double image is locally exact. This identifies the kernel exactly.

The quotient lines of $\mathcal H_0$ have nonnegative degree. Taking sections is exact along their filtration and gives one spin-$s$ representation per degree-$2s$ line. A highest section of spin $n$ lies in the filtration through $n$, and evaluation on the degree-$2n$ quotient at $Q_-$ is invertible on highest lines since $\lambda_2^{2n}$ is nonzero there. Lower weight terms cannot contribute. The map sends a highest jointly closed representative to its $Q_-$-class. A lower filtration factor of spin less than $n$ has no weight $n$, while a higher factor has no spin-$n$ summand in its space of sections. Thus the identification commutes with increasing $w$, independently of any choices of splittings. Taking multiplicities and using complete reducibility proves naturally in the bound
$$
 \operatorname{mult}_{(n,0)}
   \frac{(\ker Q_+\cap\ker Q_-)\cap U_{\le w,c}}
        {Q_+Q_- U_{\le w-1,c+2}}
           \simeq H(w;n,c).                                        \tag{13}
$$
This proof gives both existence of the representative in (1) and the exact shift for its double primitive. A bounded cohomology obstruction and its death at a later bound are compatible.
