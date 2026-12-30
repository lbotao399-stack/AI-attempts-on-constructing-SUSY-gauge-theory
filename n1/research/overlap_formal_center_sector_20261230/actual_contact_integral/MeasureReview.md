# Finite Haar proof for the actual clover and polar rows

Issue #1655. Human operator Renko6626. OpenAI Codex `/root/gf2` supplied this separate same-model mathematical proof. The claims below are paper arguments. They do not count as Lean declarations.

The main input is `2132234d97c878a75827fbc268fe8642d228f42d`. I use [#907 F, local convention, (14) and (16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L45-L220), [the four oriented leaves and generator normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/ward20_current_and_defect.md#L33-L83), [the four AP cuts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L20-L62) and [the sector conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L56). The two local suppliers are `actual_support_transport` at `cf6cf904524f4c7c78e0d26bf306c64240abc48e` and `actual_contact_rows` at `db304286e4aee88ccf2dcbe86e4de706653d35c0`.

**Result.** At fixed finite volume the corrected source can be integrated with its true link-dependent rows, coefficient by coefficient. The polar prescription is bounded Borel, including at rank loss. Its six squared column lengths sum to three almost everywhere, giving an exact six-plane balanced insertion. In the untwisted sector the diagonal polar factor for one plane is exactly $1/2$ in the undivided identity below. No cutoff limit is needed.

## 1. Support and observable definitions

Fix equal even sides $N\ge2$, $V=N^4$, $a>0$ and $\beta>0$ for the physical tags, with $g=2/\sqrt\beta$. On $\mathcal U=SU(2)^{4V}$ use probability Haar independently on every positive oriented link, writing $dH$ for their product. Each backward step uses the inverse link at the preceding site. Keep a fixed closed binary plaquette field $B$ with six periods, and write $z_p=(-1)^{B_p}$. For a face holonomy $U_p$ use $G_p=z_pU_p$. Orientation reversal inverts the holonomy and keeps the sign. The untwisted prescription takes $B=0$.

Use the [original collar](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md#L13-L97). Put $t(Q)=1-240^2(2-\operatorname{Tr}Q)$ and $\phi(Q)=\exp(-1/t(Q))$ for $t(Q)>0$, zero otherwise. The trace is the ordinary fundamental trace. The unnormalized measure is
$$
 d\mu_B=\rho_B\,dH,\quad
 \rho_B(U)=\prod_{x,\ \mu<\nu}
 \left(e^{\beta\operatorname{Tr}G_p/2}
 \int_{SU(2)}\phi(Q)\phi(G_p^{-1}Q)\,dQ\right).
$$
Here $dQ$ is also probability Haar and $p=(x,\mu,\nu)$ in the product. This continuous density is between zero and $e^{6\beta V}$. In particular there is no identity-value division. A positive convolution requires a point at which both bumps are positive, hence $\|1-G_p\|<2/240$ by the operator triangle inequality. On the closed support $S=\overline{\{\rho_B>0\}}$ the cap is $\le1/120$. This is only a necessary cap. The represented face is unchanged by the center sign, and its distance from identity is at most twice the corrected fundamental distance by expanding $G_p X G_p^\dagger-X$. Thus the adjoint cap is $1/60$.

On $S$ use the mass-one Hermitian Wilson kernel $H_W$ with all four AP signs. The support supplier's `support_band`, `overlap_on` and `support_skew` apply. In particular $H_W^2\ge I/2$ and $\|H_W\|\le13$. The spectral sign and $D=(1+\Gamma\operatorname{sign}H_W)/2$ are continuous there, with $\|D\|\le1$. This also follows by approximating the sign uniformly by polynomials on the two compact spectral intervals. Set $D_m=D+m(1-D)$ and $A_m=CD_m$ on all $12V$ slots, with $C=C_{\rm spin}\otimes I_3$ at each site and $C_{\rm spin}=-\mathrm{spinJ}\,\Gamma$. Then $A_m^T=-A_m$ for every complex $m$ by the real-mass skew law and affine continuation. Positive-exponent increasing site, spin, color orientation gives $p_m=\operatorname{Pf}(A_m)$ and $p_1=1$.

For each increasing plane $p=(\mu,\nu)$ at $x$ take the four cyclic shifts of the word $(+\mu,+\nu,-\mu,-\nu)$, always starting at $x$. Their respective base faces have lower corners $x,x-\hat\mu,x-\hat\mu-\hat\nu,x-\hat\nu$. Multiply each loop by the sign of **its own** face. Denote the resulting holonomies by $G_\ell$. Each is conjugate to the corresponding corrected face. These are periodic gauge loops. The spin signs enter the fermion shifts separately. On F's chosen lift away from sheets these leaves are the literal ones. In another representative pull back the entire observable, including fundamental spectators.

Use $t_i=-i\sigma_i/2$ and write $G_\ell=c_\ell I+2\sum_i b_{\ell i}t_i$ with real $c_\ell^2+|b_\ell|^2=1$. Then
$$
 \mathcal F_p(x)=\tfrac18\sum_\ell(G_\ell-G_\ell^{-1})
 =\sum_i \mathcal F^i_p(x)t_i,\qquad
 \mathcal F^i_p=-2\operatorname{Tr}(t_i\mathcal F_p),\qquad
 Y_p=\mathcal F^{\rm vec}_p/g=\tfrac1{2g}\sum_\ell b_\ell .
$$
This $3\times6$ array is a continuous real polynomial in the link quaternion coordinates, restricted to the product of unit spheres. The column norm is at most $2/g=\sqrt\beta$ everywhere and $\sqrt\beta/120$ on $S$, since $|b_\ell|^2\le 2-2c_\ell=\|1-G_\ell\|^2$.

At each site write $K=YY^T$ and $P=P_{\rm pol}=K^{-1/2}Y$ on $\det K>0$. Set the **entire array to zero for every rank below three**. The positive definite inverse square root is continuous on its open domain. Thus $P$ is Borel, and $PP^T=I_3$ on that domain gives $\|P\|_{\rm op}\le1$ everywhere. A continuous bounded approximation on the full link space is
$$
 P_\epsilon=\frac{\det K}{\det K+\epsilon}(K+\epsilon I)^{-1/2}Y,\qquad \epsilon>0.
$$
Its norm is at most one by the singular values, and it converges pointwise to precisely this zero convention. Omitting the determinant factor can give a nonzero partial polar form at intermediate rank. Both types transform by the real adjoint under gauge rotations at $x$, including the zero branch. No assumption of continuity across rank loss is permissible, as the example in §3 shows.

## 2. Moving rows and the integrated polynomial

For a fixed unit $C^1$ spinor profile on the prescribed compact lift use the covector with entries $a^2 f_s(ax) h_c(x)$ in spin then color order, where $h$ is one column of $Y$ or $P$ and the profile vanishes off the chosen support. The argument also works for arbitrary fixed finite lists of bounded Borel covectors on $S$ independent of $m$. Each prescribed row has counting norm bounded by $a^2(\sum_x\|f(ax)\|^2)^{1/2}$ times the corresponding column bound. Let $V_e,V_o$ be the two row stacks and define
$$
 F=a^{-1/2}V_e,\quad O=a^{1/2}V_o,\quad X=FC^{-1},\quad
 E_m=FD_m=XA_m,\quad H_m=FD_mC^{-1}F^T=XE_m^T,\quad
 M=XO^T=V_eC^{-1}V_o^T.
$$
Use **bilinear** transposes. In the port basis let $T$ send real-adjoint coordinate columns to port columns. The support supplier's `axes_charge`, `axes_volume` and `axes_top` give $C_r=T^TC_pT$, $\det T=1$, and the top transformation. By `rotate_D` and `transport_rows`, $D_p=TD_rT^{-1}$ on $S$, $F_p=F_rT^{-1}$, $O_p=O_rT^{-1}$, $X_p=X_rT^T$ and $E_{m,p}=E_{m,r}T^{-1}$. Both $H_m$ and $M$ are unchanged. Here $T^{-1}=T^\dagger$ acts only on the coordinates. It does not conjugate the test data.

At fixed $U$ put the odd sources on the left with equations first. The corrected source is
$$
 \mathcal Z_m=e^{-\xi^T H_m\xi/2}
 [\lambda_{\rm top}]\exp\big(\lambda^TA_m\lambda/2+\xi^TE_m\lambda+\eta^TO\lambda\big)
 =e^{\xi^TM\eta}\mathcal Z_{{\rm ord},m}.
$$
Indeed $\lambda'=\lambda+X^T\xi$ completes the quadratic since $XA_mX^T=-H_m$. The ordinary term produces $+\xi^TM\eta$ on exchanging the two odd sources. Translation preserves the coefficient of the full field word. This proof applies at singular $A_m$ and agrees with `identity16` in the contact supplier. It uses one Majorana polynomial throughout.

Every displayed coefficient at fixed $U$ is a finite sum of products of bounded Borel entries on $S$, polynomial in $m$. This follows directly from nilpotence and the affine dependence of $A_m,E_m,H_m$. It also holds separately for each raw matching before cancellation. For each coefficient multiply its zero extension from the closed set $S$ by $\rho_B$ and, optionally, by any bounded Borel scalar spectator $L(U)$ independent of $m$. The result is bounded Borel on compact link space and absolutely integrable for $dH$. This proves the needed Bochner integrability **before** commuting sums with the integral. The earlier fixed-row `integrated_polynomial` alone would not justify a substitution of varying rows inside its integral. No off-support sign extension or gauge derivative of the polar selection is required.

For $k$ equations and $l$ ordinary sources let $\mathcal I_{k,l}(m)$ be their ordered coefficient integrated against $L\,d\mu_B$. Take $J=\{j_1<\cdots<j_k\}\subseteq\{1,\ldots,l\}$, and let $R_j(U,J^c)$ be the signed raw saturation of order $j$ on the remaining ordinary list $O_{J^c}$ in **source order**. In `numerator` this uses `left=true`. Multiply a field-order remainder instead by $(-1)^{\binom{l-k}{2}}$. If $r=l-k$ is negative, odd or greater than $12V$, the answer is zero. Otherwise put $d=(12V-r)/2$. The ordered expansion gives
$$
 \mathcal I_{k,l}(m)=
 \sum_{j=0}^{d} m^j(1-m)^{d-j}
 \int L(U)\sum_{|J|=k}
 (-1)^{\binom k2+\sum_{t=1}^k(j_t-t)}
 \det M_{:,J}(U)\,R_j(U,J^c)\ d\mu_B(U).
$$
The two signs count the crossings of the interleaved sources and the merge of selected positions into the ordinary list. Permuting the selected positions gives the determinant. The remaining $d$ action pairs independently use $(1-m)CD$ or $mC$ and $R_j$ already sums over all choices of $j$ copies of $C$. Thus no further binomial multiplier occurs. An upper bound on $k+l$ would ignore the subtraction.

For $[m^s]$ replace the mass factor by $(-1)^{s-j}\binom{d-j}{s-j}$ for $j\le s$ and zero otherwise. In particular the first coefficient uses $R_1-dR_0$, with $R_1=0$ at $d=0$. Equivalently differentiate the original moving program, including $C(1-D)$, $F(1-D)$ and the negative subtraction with $H'_m=F(1-D)C^{-1}F^T$. The mixed factor has zero **mass** derivative. It generally depends on the links. At balance the answer is
$$
 (-1)^{\binom k2}\int L(U)\det M(U)\,p_m(U)\,d\mu_B(U).
$$
In particular the mixed determinant remains inside the same integral as the vacuum. These identities impose no factorization of their expectations.

## 3. Rank loss is a Haar-null set

This statement concerns the **actual four-leaf array** and any fixed table of face signs. Fix $x$. We exhibit a field where the three columns $Y_{1\mu}(x)$, $\mu=2,3,4$, are independent. A polynomial witness may be anywhere on the link group. Its membership in the gauge support is unnecessary.

Set $U_\mu(x+\hat1)=R_\mu=\exp(2\theta t_{\mu-1})$ for the three directions with $\sin\theta\ne0$. Start the other links at identity. For each plane set $z_+=z_{1\mu}(x)$ and $z_-=z_{1\mu}(x-\hat1)$. At $N=2$ also set
$$
 U_1(x+\hat\mu)=s_\mu I,\qquad s_\mu=-z_+z_- .
$$
At $N\ge3$ let $s_\mu=1$. These assignments are distinct. In the first leaf the noncentral part comes from $s_\mu R_\mu$. Only when $N=2$ does $x-\hat1=x+\hat1$, so the second leaf then contains $R_\mu^{-1}$. The other two leaves are central. Indeed the four queried $\mu$-link bases offset along axis one are $x+\hat1,x-\hat1,x-\hat1-\hat\mu,x+\hat1-\hat\mu$ with exponents $+,-,-,+$, respectively. The added central $1$-link sign enters the first leaf and possibly a central leaf, never the second. Therefore
$$
 Y_{1\mu}(x)=
 \frac{\sin\theta}{2g}
 \left(z_+s_\mu-\mathbf1_{N=2}z_-\right)e_{\mu-1}.
$$
The coefficient in parentheses equals $-2z_-$ at side two and $z_+$ otherwise. This proves full rank for every sign assignment. The other three planes have zero clover at $x$, also when $N=2$. Indeed each bond in a leaf of such a plane has direction different from 1 and its base retains the first coordinate of $x$. The modified noncentral links have a different first coordinate and the compensating links have direction 1. No modified link can enter. A central face correction alone has zero quaternion vector. Thus the polar column has squared norm one on each trial plane and zero on every other plane, since exactly three columns are nonzero and mutually orthogonal. Relabeling the axes also shows that any specified column can be made nonzero. With $B=0$ and $N\ge4$, the other three planes at $x$ see only identity. For small positive $\theta$ these fields have positive density by continuity at identity. Their polar columns in the three trial planes are $e_1,e_2,e_3$, whereas $P=0$ at $\theta=0$. In particular the support itself does not remove the discontinuity.

For completeness, a nonzero polynomial restriction on $\mathcal U$ vanishes on a product-Haar null set. In unit quaternion coordinates, Haar is uniform area on $S^3$ by orthogonal invariance of quaternion multiplication. Omit a pole per factor, a null set, and use the rational chart $y\mapsto (1-|y|^2,2y)/(1+|y|^2)$ from $\mathbb R^3$. The area density is smooth there. The product chart is dense, so after clearing the positive denominators the numerator is a nonzero real polynomial. Induct on the number of coordinates. Outside the null zero set of a nonzero leading coefficient, a univariate fiber has only finitely many zeros. Fubini on bounded boxes and a countable union finish the proof.

Apply this to $\det K(x)$ and to $|Y_p(x)|^2$. There are finitely many sites and planes. Consequently all arrays have rank three and all columns of $Y$ are nonzero simultaneously almost everywhere. This holds under every measure absolutely continuous with respect to product Haar, including measures weighted by the undivided vacuum or a mass coefficient. It does not erase exceptional configurations from pointwise statements.

## 4. Exact integrated contacts

Write $Z_{B,L}(m)=\int Lp_m\,d\mu_B$. Let $\mathcal I^{IJ}_{pq}(m)$ denote the balanced one-equation, one-ordinary reading for types $I,J\in\{Y,P\}$, increasing planes $p,q$ and fixed profiles $f_1,f_2$ independent of these plane labels. Use the same spectator $L$ throughout. Since $C^{-1}$ is onsite and the color metric is the identity in the real frame,
$$
 \mathcal I^{IJ}_{pq}(m)=a^4\sum_x c_x
 \int h_{I,p}(x)\cdot h_{J,q}(x)\ Lp_m\,d\mu_B,\qquad
 c_x=f_1(ax)^T C_{\rm spin}^{-1}f_2(ax).
$$
The sign is **positive** in this source order. Direct field order would give its negative. The dot uses real color coordinates. Since $PP^T=I_3$ almost everywhere,
$$
 \boxed{\displaystyle
 \sum_{p}\mathcal I^{PP}_{pp}(m)
   =3a^4\Big(\sum_x c_x\Big) Z_{B,L}(m).}
$$
This is an identity of entire polynomials, including every mass coefficient, at every fixed sector. For the $YY$ and $YP$ sums the corresponding factors inside the integral are $\operatorname{tr}K$ and $\operatorname{tr}\sqrt K$, respectively, by direct multiplication on the full-rank set.

There is also a higher-degree local check. For profiles supported at a single site $x$, repeat the same two spin profiles over an increasing subset $J$ of planes, using polar tags for both lists. The mixed matrix on these lists is $a^4 c_x(P^TP)_{J,J}$. Almost everywhere $P^TP$ is a rank-three orthogonal projector in six dimensions. Hence $\det(I+tP^TP)=(1+t)^3$. Expanding by principal minors and summing the balanced readings over all $|J|=k$ gives exactly
$$
 (-1)^{\binom k2}\binom3k(a^4 c_x)^k Z_{B,L}(m).
$$
This is a finite site test. No estimate on a family of shrinking profiles is used.

### Plane symmetry with no spectator

Take $L=1$, and use $Z_B=Z_{B,1}$. For a signed coordinate permutation $R$ about $x$ preserving the six binary periods, the following is a symmetry of the weighted link integral with vacuum $p_m$.

1. Relabel oriented bonds by the lattice isometry, inverting a bond variable when its orientation reverses. This preserves product Haar even when $N=2$, where parallel bonds have distinct labels. Push forward the binary faces as cells. Inversion and a change of base vertex preserve the central inversion-invariant gauge factor. The pushed field has the same cohomology class as $B$, since the six periods classify closed binary fields on the cubical torus. Indeed the six coordinate two-tori generate homology by the product of circle cell complexes. Restore $B$ by a compensating link sign cochain with this face difference as its coboundary. That change preserves Haar, the corrected leaves and the represented shifts. No equivalence of distinct flux sectors is used.
2. The pushed AP signs are flat and still have negative product on each coordinate circle. Their quotient with the original signs is exact by the same path argument in degree one, so site signs restore the original seams. For a coordinate reflection of normal $n$, the unitary $\Gamma\gamma(n)$ conjugates $\gamma(v)$ to $\gamma(v-2(n\cdot v)n)$ and sends $\Gamma$ to $-\Gamma$ by the Clifford relations. Axis transpositions are also reflections with $n=(e_i-e_j)/\sqrt2$. Products implement $R$. Combining site relabeling, sign restoration and this spin action gives a unitary $Q$. In the [Wilson formula](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L51) reversal exchanges a shift and its adjoint. The symmetric term stays fixed and both the antisymmetric difference and its gamma factor reverse. Thus $H_0'=QH_0Q^{-1}$, $H_W'=(\det R)QH_WQ^{-1}$, and the two signs cancel in $D'=QDQ^{-1}$. This uses sign calculus only on $S$. The two vacuum polynomials have equal squares by $\operatorname{Pf}(CD_m)^2=\det(CD_m)$ and both equal $1$ at $m=1$. Therefore they coincide as polynomials. No sign choice across disconnected components is needed.
3. At the fixed site the four-leaf sum is permuted with the ordinary orientation sign for each plane. Reversing a leaf sends $G-G^{-1}$ to its negative. Consequently $Y$ transforms by a signed permutation on its six columns, leaving $K$ unchanged, and $P$ transforms the same way at all ranks. In this change of variables the spin scalar $c_x$ is already outside the gauge integral.

Reflection in an axis belonging to exactly one of $p,q$ preserves **every** binary period and flips just one of those two columns. Thus $\mathcal I^{IJ}_{pq}=0$ for distinct planes. Diagonal integrals coincide within each orbit of the period-preserving permutations. In particular at $B=0$ all six planes are equivalent, giving
$$
 \boxed{\displaystyle
 \mathcal I^{PP}_{pq}(m)=\tfrac12\delta_{pq}\,
 a^4\Big(\sum_x c_x\Big) Z_B(m).}
$$
This last formula also holds when the period-preserving permutations act transitively on the six planes. The six-plane sum alone does not assign equal diagonal factors to different orbits. General spectators can break these symmetries.

### Strict finite type Gram matrix

For any fixed $x,p$ let $d\nu$ be a **nonnegative**, finite, nonzero measure absolutely continuous with respect to $dH$. The $2\times2$ Gram matrix with entries $\int h_{I,p}\cdot h_{J,p}\,d\nu$ is positive definite. Indeed $Y_p\ne0$ and $P_p=K^{-1/2}Y_p\ne0$ almost everywhere. A nonzero real constant relation would force $Y_p$ to be an eigenvector of $K$ of one fixed eigenvalue $r^2>0$ almost everywhere for $\nu$. But $\det(K-r^2 I)$ is a polynomial nonzero at identity links for every $B$, since all leaves there are central. Its zero set is Haar-null by §3. This contradicts the nonzero mass of $\nu$. The off-diagonal entry is positive as well, since $Y_p^T K^{-1/2}Y_p>0$ almost everywhere.

### Why a mean mixed matrix fails

Use the same hypotheses on $d\nu$. In the one-site test of `gauge_checks.py`, choose the first two spin basis vectors for the equation profiles and the second and negative first for the ordinary profiles, all with the same nonzero real sampled amplitude $b$. For a common type and plane, $M=H I_2$ with $H=a^4 b^2|h_p(x)|^2$ by the [fixed spin charge](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/measure_and_chiral.md#L45-L61). The witnesses in §3, relabeled with the trial axis in $p$ and outside $p$, give distinct column norms for either type at full rank. For any fixed real $r$, the level-set polynomial for the clover is $|Y_p|^2-r$ and that for the polar is $Y_p^T\operatorname{adj}(K)Y_p-r\det K$ on full rank. Neither vanishes identically. Thus $H$ cannot be constant $\nu$-almost everywhere, and strict Cauchy–Schwarz gives
$$
 \left(\int H\,d\nu\right)^2
 < \left(\int 1\,d\nu\right)\left(\int H^2\,d\nu\right).
$$
The ordered balanced two-pair contribution uses $-\int H^2\,d\nu$ when $d\nu$ includes the vacuum factor. This unnormalized obstruction is a Haar-measure argument independent of the two-atom test. An example meeting the hypotheses is $B=0,m=1$, where $p_1=1$ and the [original collar has positive weight near identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md#L49-L69). For other choices of vacuum density or its mass coefficients the nonnegative and nonzero measure hypotheses must be checked separately. See the [spectral input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/spectral_mass.md#L66-L120) and four-cut transfer in the anchors.

Write $b_{ij}$ for the six periods and $h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2$. At odd label $h=1$, the A09 parity input of the anchors gives $p_0=0$ on support. Thus the balanced constant vanishes. The odd comparison reads $[m]$ on both sides and divides only after integration by a nonzero $[m]Z_B$. At $h=0$ the zero-mass prescription uses $Z_B(0)$. Positive-mass readings use $Z_B(m)$. Each division presupposes its own nonzero denominator. No denominator is needed in the polynomial identities. Saturated ordinary excess at zero mass remains its own undivided numerator. This proof supplies no all-sector denominator existence, quantitative lower bound on the Gram eigenvalues, Gaussian limit for the linear or mixed moments, spectral tail estimate, pressure estimate or continuum claim.

## Reproducible check of the parallel bonds

The following in-memory check iterates all $2^{12}$ independent signs on the three trial planes for each of sides two and four. Allowing independent signs is stronger for this local incidence calculation than requiring closedness. The code tracks the central sign and exponent of the single trial rotation encountered in each leaf. It printed `2 4096` and `4 4096`. The Haar-null argument uses the analytic witness above.

```sh
python3 -I -B - <<'PY'
from itertools import product
origin=(0,0,0,0)
def step(x,i):
    y=list(x)
    y[abs(i)-1]=(y[abs(i)-1]+(1 if i>0 else -1))%N
    return tuple(y)
def leaf(seq):
    site=origin
    sign=1
    mult=0
    for i in seq:
        end=step(site,i)
        base=site if i>0 else end
        if abs(i)==1 and base==step(origin,mu):
            sign*=s
        if abs(i)==mu and base==step(origin,1):
            mult+=1 if i>0 else -1
        site=end
    assert site==origin and abs(mult)<=1
    return sign*mult
for N in (2,4):
    count=0
    for z in product((-1,1),repeat=12):
        for mu in (2,3,4):
            a,b,c,d=z[4*(mu-2):4*(mu-1)]
            s=-a*b if N==2 else 1
            seq=(1,mu,-1,-mu)
            v=[leaf(seq[i:]+seq[:i]) for i in range(4)]
            assert v==[s,-int(N==2),0,0]
            assert sum(u*w for u,w in zip(v,(a,b,c,d)))==(-2*b if N==2 else a)
        count+=1
    print(N,count)
PY
```
