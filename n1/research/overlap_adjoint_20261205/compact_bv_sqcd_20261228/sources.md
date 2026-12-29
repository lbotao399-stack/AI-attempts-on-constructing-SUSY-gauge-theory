# All-rank source contraction and separate contact transport

The fermion equation of the compact theory has a useful bounded homotopy **without a propagator**. We give the map and its cost. The distinction between a cancellation of a sum and a bound on each insertion survives the BV reformulation.

## 1. What is resolved

Fix the original links and any scalars. Let $\lambda$ now denote the complete $n$-column of odd integration variables at that background, $p=\lambda^*$ its commuting antifield and $S=\lambda^TA\lambda/2$, $A^T=-A$. This section works over the complex numbers. For the pure regulator $A=CD_m$, $0\le m\le1$. For SQCD take the full matrix of [regulator (8)](regulator.md#3-vectorlike-sqcd-with-exact-chiral-columns). In the latter case the norm hypothesis in section 2 will cost extra.

The usual classical Koszul term $-\sum_i (A\lambda)_i\partial_{p_i}$ is not in general acyclic away from degree zero. In a basis adapted to the radical of $A$, pair each independent equation coordinate $\ell_i$ with its corresponding $p_i$. The operator $-\sum p_i\partial_{\ell_i}$ anticommutes with the differential to give the sum of the two Euler degrees in the paired variables. Division in positive paired degree contracts them. The unpaired variables give the exterior algebra of the kernel coordinates tensored with the symmetric algebra of their antifields. Thus a rank loss changes the classical homology. Pointwise splittings need not fit together at rank jumps.

For the **quantum** integration equation use
$$
 d_A=e^{-S}\left(-\sum_i\partial^L_{\lambda_i}\partial_{p_i}\right)e^S
     =-\sum_i(\partial^L_{\lambda_i}+(A\lambda)_i)\partial_{p_i}.              \tag{1}
$$
The nilpotent exponential always has constant term one. Its inverse is a finite polynomial and does not involve the vacuum Pfaffian. Take $P_A f$ to be the top form $\lambda_1\cdots\lambda_n$ times $\int d\lambda\,e^S f(\lambda,0)$. It has no antifield dependence. Define
$$
 N=n+\deg_p-\deg_\lambda,\quad L=\sum_i\lambda_i p_i,\quad
 h_A=e^{-S}(-L N^{-1})e^S ,
$$
where $N^{-1}=0$ on the top form at $p$-degree zero. Then
$$
       d_A^2=h_A^2=0,\qquad d_A h_A+h_A d_A=1-P_A,\qquad
                  P_A^2=P_A,\quad h_AP_A=P_A h_A=0 .                            \tag{2}
$$
Indeed the anticommutator of $\sum_i\partial^L_{\lambda_i}\partial_{p_i}$ and $L$ equals $N$. The kernel of $N$ consists of the one displayed form, and conjugation gives (2). For an insertion of antifield degree zero this gives the **explicit primitive** of its difference from its saturated top representative. It retains the full top coefficient even if $\int e^S=0$. At $A=0$ the increasing product represents one while the empty word represents zero.

This contraction is equivariant for simultaneous orthogonal changes of the fermion coordinates and antifields with transport of $A$. The top generator transforms by the determinant as does its Berezin coefficient. All entries are polynomials in the original matrix, so the maps on the supported density can be differentiated through every rank change. They commute with the gauge CE action when the link and scalar derivatives of the coefficients are included. No splitting into neighborhoods with constant kernel rank is needed. This is a fiber theorem. It does not remove the gauge equations, stabilizers or relations involving several fields.

## 2. A dimension-independent bound, including marked link derivatives

For a homogeneous exterior form use the mass norm, the infimum of $\sum_j |c_j|$ over decompositions into wedges of orthonormal vectors times $c_j$. Sum these norms over exterior degrees. Write $\|f\|_k$ for the supremum of that sum over $\|p\|_2\le1$ at homogeneous $p$-degree $k$. External marks can be kept coefficient by coefficient. For an operator $B$ use spectral norm $\|B\|$ and trace norm $\|B\|_1$.

**Theorem.** For $\|A\|\le1$ and skew variations $B_1,\ldots,B_r$,
$$
 \begin{aligned}
 \|P_A f\|_0 &\le \|f(\cdot,0)\|_0,\\
 \|\partial_{B_1}\cdots\partial_{B_r} h_A f\|_{k+1}
    &\le \int_0^1 t^k(1-t^2)^r\,dt\
                      \prod_{j=1}^r\frac{\|B_j\|_1}{2}\ \|f\|_k .             \tag{3}
 \end{aligned}
$$
Only the map is differentiated here. The unmarked homotopy costs **at most $1/(k+1)$**, even at zero mass and arbitrarily large volume. The same marked product with factor one bounds derivatives of $P_A$ on antifield degree zero.

**Proof.** At exterior degree $m$ the integral formula for (2) is
$$
 h_A f=-\int_0^1 t^{n+k-m-1}\,
                 e^{(t^{-2}-1)S}\lambda(p) f\,dt,\qquad \lambda(p)=\sum_i p_i\lambda_i .
                                                                            \tag{4}
$$
Expanding in powers of $S$ proves the formula, since terms that would evaluate $1/0$ are killed by $\lambda(p)$. In particular a fully saturated input gives zero identically. A skew two-form with matrix $B$ has mass norm at most $\|B\|_1/2$. This follows by unitary skew normal form, pairing the equal singular values into blocks $\left(\begin{smallmatrix}0&s\\-s&0\end{smallmatrix}\right)$. For completeness, for a positive singular value $s$ of $A$ choose a unit eigenvector $u$ of $AA^\dagger$ with eigenvalue $s^2$. Then $A\bar u/s$ is unit and perpendicular to $u$, and $A$ followed on the right by conjugation squares to $-AA^\dagger$. The pair and its orthogonal complement are invariant under this antilinear map. Iterate. Compression of the two-form to any orthogonal complement preserves the bound $\|A\|\le1$.

For a fixed unit-ball $p$ first wedge $\lambda(p)$ and the $r$ marked two-forms with a decomposable input. Decompose the result into unit wedges, at cost at most $\prod_j\|B_j\|_1/2$ times the input norm by the Gram inequality. On each resulting wedge of degree $m+1+2r$ only the compression of $S$ to its complement survives. If this degree exceeds $n$ the term is zero. In complementary dimension $l=n-m-1-2r$ the mass sum of the exponential is bounded by
$$
 \prod_{j=1}^{\lfloor l/2\rfloor}\left(1+(t^{-2}-1)s_j\right)
            \le t^{-2\lfloor l/2\rfloor}\le t^{-l}.
$$
Multiplying by $t^{n+k-m-1}(t^{-2}-1)^r$ leaves at most $t^k(1-t^2)^r$. Taking the infimum over decompositions and the supremum over $p$ gives (3). For $P_A$ use the top exterior coefficient of the compressed exponential. Its magnitude is at most the product of the remaining singular values counted once per pair. The same proof with the marked forms gives the derivative assertion. $\square$

The constant for $h_A$ is sharp without further input. For $A=0$, take the first $n-1$ variables and $p_n^k$. The missing direction $p_n$ attains $1/(k+1)$. Merely bounding the norms of $e^S$ and $e^{-S}$ separately can lose exponentially in $n$.

**Actual overlap derivatives.** In [regulator (2)–(4)](regulator.md) the norm hypothesis holds on the full closed support. A normalized link derivative in representation $R$ has
$$
 \|XH\|_1\le4\|dR(T_a)\|_1,\qquad
 \|X(CD_m)\|_1\le \frac{2(1-m)}{h}\|dR(T_a)\|_1,\qquad h=1/\sqrt2 .
$$
Indeed the forward and backward Wilson spin factors are rank-two orthogonal projections up to sign. The resolvent derivative of the polar sign costs $\pi^{-1}\int_{\mathbb R}(h^2+t^2)^{-1}dt=1/h$, with the half normalization of $D$. Therefore a **specified link** derivative of $h_{CD_m}$ costs at most
$$
           \frac{2(1-m)\|dR(T_a)\|_1}{h(k+1)(k+3)} .                            \tag{5}
$$
For ordered derivatives with labels $I$ use one term for each partition $\pi$ of the labels into nonempty blocks, keeping the order internal to each block. Bound a block $J$ by the trace norm $b_J$ of the corresponding derivative of $A$, and multiply $\prod_{J\in\pi} b_J/2$ by the integral in (3) with $r=|\pi|$. For $b_J$, differentiating a resolvent creates an ordered partition $(K_1,\ldots,K_l)$ of $J$. Its contribution is at most
$$
 \frac{1-m}{2\pi}\int_{\mathbb R}
        (h^2+t^2)^{-(l+1)/2} dt\
         \|X_{K_1}H\|_1\prod_{j>1}\|X_{K_j}H\| .
$$
Each nonzero Wilson block hits one link only and is bounded by the two spin projections and the indicated product of generators. This proves fixed-order dimension-independent estimates even for repeated labels. It does not bound a sum over a growing set of links by itself. Include the product rule for marked source rows and the separate gauge density.

For a general skew $A$ one pays at most $\max(1,\|A\|)^{\lfloor n/2\rfloor}$ by the same calculation. This includes the coupled SQCD matrix on bounded scalar sets. At fixed cutoff its polynomial price can be integrated under the hypotheses of the [scalar estimates](regulator.md#4-normalization-with-interacting-squarks). A uniform estimate for an unrestricted Yukawa matrix or after physical division is **not** a consequence of (3). Nor is the primitive (4) generally spatially local.

## 3. A local version with a boundary cost

Let $J$ be the fermion coordinates in a set of sites, $K$ its complement. Take full color multiplets if gauge covariance is wanted. Split
$S=S_J+S_K+T$ with $T=\lambda_J^T A_{JK}\lambda_K$. Using the same conjugation by $e^S$ but the flat $N,L,P_0$ for $J$ only gives $h_J^A,P_J^A$. Then
$$
 \{d_A,h_J^A\}=1-P_J^A,\qquad P_I^A P_J^A=P_{I\cup J}^A .                     \tag{6}
$$
Before conjugation the outside odd differential anticommutes with the inside odd homotopy. The flat projection sets $p_J=0$ and keeps exactly the monomials containing all $J$ variables, hence the product rule even for intersecting sets. Conjugation gives (6). In particular the top projection on $J$ performs the undivided partial Gaussian integral, puts the top $J$ word back and leaves the outside Gaussian to be applied later. No inverse of a subblock enters.

Use the sum norm over inside and outside degrees, with the projective tensor norm of their two mass norms, and the unit ball in $p_J$ at $p_J$-degree $k$ (outside antifields coefficientwise). Let $b=\|A_{JK}\|_1$. If $\|A_{JJ}\|\le1$ then
$$
    \|h_J^A\|\le\int_0^1 t^k e^{(1-t)b}\,dt,\qquad \|P_J^A\|\le e^b.           \tag{7}
$$
Indeed $S_K$ cancels from the conjugation and the exponential in (4) becomes
$e^{(t^{-2}-1)S_J+(t^{-1}-1)T}$. The singular value decomposition of $A_{JK}$ decomposes $T$ into simple mixed forms at total cost $b$. At order $l$ in $T$ use up $l$ extra inside directions before compressing $S_J$. Each gains one power of $t$, leaving $(1-t)^l b^l/l!$. This proves (7) after summation. Projection is the same argument with the top coefficient. A variation of the cross block with trace norm $b'$ costs the extra factor $(1-t)b'$ inside the first integral or $b'$ in the projection. A variation of $A_{JJ}$ costs $(1-t^2)\|\delta A_{JJ}\|_1/2$ or $\|\delta A_{JJ}\|_1/2$ respectively.

For (2) of the regulator there are $C,c>0$, independent of volume at fixed color dimension, such that
$$
 b\le C|\partial J|,\qquad
 \|A_{J,K\setminus J_R}\|_1\le C|\partial J|e^{-cR},
$$
where $J_R$ is the graph $R$-neighborhood and $|\partial J|$ counts boundary bonds. To see this expand $(H^2)^{-1/2}$ on $[1/2,169]$ as in [the smooth comparison](bv.md#smooth-comparison-and-its-cost). Each power has range twice its degree and geometric operator decay. Hence each block at distance $l$ costs $C e^{-c_0 l}$ in trace norm. Assign each pair to a first crossing bond on a shortest path. For a given bond there are at most $C(1+l)^8$ pairs at distance $l$, by the polynomial growth of lattice balls even on a torus. Sum the geometric tail, decreasing $c_0$ if necessary. The two inequalities also hold for the trivial cases of empty or full $J$. Thus truncating the **outside fermions** at distance $R$ costs at most $C e^{C|\partial J|}|\partial J|e^{-cR}$ in (7). The straight interpolation of the two cross blocks has trace norm at most $C|\partial J|$ by the same pair estimate.

There is a version with only nearby **link dependence** as well. Approximate $CD_m$ by its radius-$R$ stencil from the geometric series, with operator error $\epsilon_R\le C e^{-cR}$. It can be skew-symmetrized without increasing this error, and divided by $1+\epsilon_R$ to keep the contraction property. Each inside row changes in Euclidean norm by at most $2\epsilon_R$. Thus the inside and cross trace norms of the difference cost at most $2\,\#J\,\epsilon_R$ each. Use the derivative bounds of (7) on the interpolation, whose boundary cost is bounded by the same summable pair estimate. Every input link of the truncated rows lies within $R$ hops of the region (allow one additional bond for rounding). This gives an explicit error $C e^{C|\partial J|}\#J\,e^{-cR}$. The gauge weight itself is still the original one. The primitive is useful on fixed local read spaces. A growing physical cell may pay a large boundary cost.

## 4. Transport of the defect and its separately marked rows

On a product of base and fiber variables with product reference density, put
$$
 \mathcal P B=\int d\mu_{\rm fiber}\,B\big|_{\rm fiber^*=0}.
$$
For a full even-dimensional fermion fiber, compact links and convergent scalar fibers as in the regulator one has
$$
 \Delta_{\rm base}\mathcal P B=\mathcal P\Delta B,\qquad
 \Delta_{\rm base}\mathcal P(\rho e^H)=\mathcal P(e^H\mathscr M_\rho).          \tag{8}
$$
The fiber part is a sum of Haar, Lebesgue and Berezin integrations by parts with no boundary term. For the alternative with limited moments check the degrees on both sides before applying (8). Formal ghost pairs are retained. If a change of coordinates is used, transform the antifields by the cotangent rule and include the reference Jacobian before using (8). An added independent Gaussian or auxiliary kernel must reproduce the original integral upon marginalization. A field-dependent normalized kernel contributes its own derivatives. In particular integrating an action or its separate defect without the exponential in (8) generally gives the wrong answer.

To see explicitly what the physical source projection reads, take $O=f(U)\prod_{i=1}^r(F_i(U)\lambda)$ in order. Let $O_{\widehat i}$ include $f$ and omit just that slot. Writing the odd link coefficient on the left,
$$
 Q_z O=\sum_{e,a}v_e^a X_{e,a}O+
                 \sum_i(-1)^{i-1}(F_i Q_z\lambda)\,O_{\widehat i}.           \tag{9}
$$
The even $X$ differentiates $f$ and **every** moving row. The massless positive-exponent equation in these variables is $\int e^S (CD\lambda)_i O=-\int e^S\partial^L_i O$. The link equation is $\int (X_{e,a}\rho)O=-\int\rho X_{e,a} O$. These are separated Euler identities, with the derivative of the *entire* density on their left. For repeated variations never replace an individual derivative of one factor of $\rho$ by the full one.

For the ternary block of [the physical contact note, (6)–(7)](../full_amputated_susy_contacts_dec07.md), hold the independent normalized noise fixed. Thus the two summands of the marked contact with $\chi_b$ are
$$
 b^{-1/2}Q_b Q_z\lambda,\qquad
 b^{-1/2}\sum v_e^a(X_{e,a}Q_b)\lambda .
$$
Noise integration gives the original $(1-b^{-1})C^{-1}/2$ source contact. For a gauge-dependent family of blocks (9) also differentiates their transport. Equations (6)–(9) above work coefficientwise before a connected or Legendre expansion. On the domain of the [actual Legendre map, (13)–(17)](../full_amputated_susy_contacts_dec07.md), the insertion $I$ in the amputated connected generator reads
$\langle I\rangle_{t,\eta(t,\varphi)}-\langle I\rangle_{t,0}$
in that note's convention. Here $t$ denotes its gauge sources. **Store the second summand separately** for absolute recovery. At fixed classical field the gauge derivative includes the transport
$$
     -\sum_j[(\partial_\eta^L\varphi)^{-1}
                  \partial_t\varphi|_\eta]_j\,\partial_{\eta_j}^L .
$$
It follows by differentiating the inverse equation at fixed $\varphi$, and acts on every insertion, also the gauge response of the vacuum subtraction. The inverse here is the integrated source Jacobian on its stated domain. It is unrelated to an inverse microscopic fermion matrix. No such invertibility for the new SQCD source map is assumed.

## 5. Independent tags and an exact test norm

Here is a way to use (8) without inferring separate contacts from cancellation of a total derivative. Work at a fixed finite source degree, and an actual physical test with its prescribed scaling, subtractions and denominator. Choose a finite list of derivatives, each with its own slot even if all labels coincide. Expand every input occurrence of the derivative by its ordered Leibniz rule **before** integration. Distinguish the factors of (11)–(12) in [the BV proof](bv.md), the two Euler equations, the two terms of the block contact, all moving rows, scalar subtractions, and the inverse-map responses. Assign an address to each separate output required by the test. Histories to be summed within a physical output must have the same address. Do not tag the separate summands of a required cancellation as distinct physical errors.

One explicit polynomial implementation uses square-zero marks $\epsilon_i$ of the same parity as the derivative at slot $i$. Apply the ordered maps $1+\epsilon_i X_i$ on factors with distinct commuting indeterminates on each possible hit. A repeated derivative hitting an earlier coefficient is a hit on that coefficient, including those of a variable frame. Extract the full ordered mark, moving odd marks to the left, and group addresses as specified above. This creates no modification of the unmarked measure. In particular one may tag an individual link derivative of $W_p$ without using $\log W_p$. For two factors $A,B$ even and two even derivatives $X,Y$, the four histories in $Y X(AB)$ are $(YXA)B,(XA)(YB),(YA)(XB),A(YXB)$. Their scalar sum loses the distinction between the middle two. A second-order identity for the full density cannot recover that distinction.

Let the resulting subtracted outputs be $e_i(\Phi)$, for $1\le i\le L$, including the physical test weights. For real or complex Hilbert outputs use the polynomial of independent commuting tags
$$
         E(s,\Phi)=\sum_{i=1}^L s_i e_i(\Phi),\qquad
         \|E\|_{\rm tag}=\sup_{\|\Phi\|\le1}
             \left(2^{-L}\sum_{s_i=\pm1}\|E(s,\Phi)\|^2\right)^{1/2}.
$$
Orthogonality gives **exactly** $\sup_\Phi(\sum_i\|e_i(\Phi)\|^2)^{1/2}$ on the same test ball, with $e_j=2^{-L}\sum_s s_j E(s,\Phi)$. For scalar distribution seminorms take the test supremum after the sign average. $L$ orthogonal columns of a Walsh matrix of order $2^{\lceil\log_2 L\rceil}$ suffice, since only the second moments enter. When independent test balls per channel are intended, use independent arguments $\Phi_i$ before taking the supremum. If a sum of absolute values is required instead, the scalar norm is $\sup_{|s_i|=1}|\sum s_i e_i|$ at fixed tests, exactly $\sum |e_i|$. The phases must be chosen **after** integration. Requiring this stronger norm on individual lattice sites would in general change a signed physical sum. This is an equivalence for the tagged coefficients with their stated grouping, including growing families. It is not an equivalence of an untagged Ward equation with a stronger list of tests.

For example $e=(A,-A)$ gives zero at $s=(1,1)$ and norm $\sqrt2\|A\|$ in the first convention. Thus the finite master consistency condition by itself cannot imply the four remaining E-channel estimates. One still needs estimates for the renormalized tagged rows on the common physical trajectory, with growing supports and the chosen continuum and volume limits.
