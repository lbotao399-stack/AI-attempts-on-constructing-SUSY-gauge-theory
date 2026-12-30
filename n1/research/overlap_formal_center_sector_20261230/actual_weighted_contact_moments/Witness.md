# Fixed compact tests attaining the clover powers

Issue [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), D11 F. Human operator Renko6626. OpenAI Codex, same-family subagent /root/flat. This is a finite mathematical argument with [an exact diagnostic](moments_checks.py). The statements about families of configurations hold pointwise. The probability examples use deliberately chosen finite measures.

## Setting and result

Take main `2132234d97c878a75827fbc268fe8642d228f42d`, [F §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L91-L220), [sector and mass conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/anchors.md#L3-L56), [the four AP seams](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/overlap_spin_regulator_dec25.md#L20-L62) and [the clover](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/ward20_current_and_defect.md#L33-L83). Use the [positive field exponent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/measure_and_chiral.md#L45-L65) on one Majorana field in site, spin, color order. Keep all $12N^4$ slots. Define
$$
 D=\tfrac12(1+\Gamma\operatorname{sign}H_W),\qquad
 D_m=mI+(1-m)D,\qquad p_m=\operatorname{Pf}(CD_m),\qquad
 C_{\rm spin}=-\mathrm{spinJ}\,\Gamma,\quad C^{-1}=-C .
$$
Here $C$ is onsite with identity color metric in the real Pauli frame. In indices $1,\ldots,4$,
$K=C_{\rm spin}^{-1}=\operatorname{diag}(J,-J)$ for $J_{12}=-J_{21}=1$, $J_{11}=J_{22}=0$.

**Claim.** For one or two balanced pairs containing a total of $r$ clover tags $Y$ among all equation and ordinary tags, the power $\beta^{r/2}$ in a pointwise bound on the mixed minor is sharp. There are fixed compact unit-ball $C^1$ test profiles and a family of untwisted fields with positive gauge density and $p_0>0$ attaining this order. Neither upper nor lower comparison constants require the physical torus to stay bounded. This concerns the mixed factor, without a lower bound on its integrated contribution.

Indeed $g=2/\sqrt\beta$ for $\beta>0$. Every column of $Y$ has norm at most $2/g=\sqrt\beta$ by the four leaves, improved to $\sqrt\beta/120$ on the [closed collar](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/gauge_weight.md#L13-L96). To see the latter, write the corrected leaf as $G=cI-i\mathbf v\cdot\sigma$ with $|\mathbf v|^2=1-c^2\le 2-2c=\|1-G\|^2$. Each leaf contributes $\mathbf v/(2g)$. The polar columns have norm at most one since the full-rank rows are orthonormal and the array is zero at lower rank. For each raw row $v(x)=a^2 f(ax)\otimes h(x)$ the counting norm costs at most $C_{\rm supp}\sup_x |h(x)|$ for profiles of supremum at most one. This uses the bounded scaled site count $a^4\#\{x: ax\in\operatorname{supp} f\}$ on a fixed compact lift, $a\le1$. The entries of the mixed matrix are bilinear contractions of two such rows through $C^{-1}$. The reciprocal row dilations cancel. Every term in a fixed-size determinant uses each row once, proving the upper power.

## Constant SU(2) links inside the positive collar

Use $B=0$, equal even side $N\ge2$, and the same fundamental matrix in each direction at every site. Put
$$
 z=1/64,\quad c=(1-z^2)/(1+z^2),\quad u=2z/(1+z^2),\quad
 U_j=cI-iu\,n_j\cdot\sigma\quad(j=1,2,3),\qquad U_4=I,
$$
where each $n_j$ is a real unit vector. Write $e_i$ for the three color axes. For the first field choose $(n_1,n_2,n_3)=(e_1,e_2,e_3)$. The same calculation will allow tilts of $n_3$ and relabeling of the free direction.

With $T_i=-i\sigma_i/2$ the coordinates $(c,v)$ represent $cI+2\sum v_iT_i$. Multiplication has vector part $c w+d v+v\times w$ for the two elements $A=(c,v)$, $B'=(d,w)$. Put $l=cd-v\cdot w$, $s=cw+dv$, $r=v\times w$. Then $AB'=(l,s+r)$ and $B'A=(l,s-r)$. The commutator $AB'(B'A)^{-1}$ has scalar part $1-2|r|^2$ and vector part $2lr+2s\times r$. Hence each face has chord $2|r|\le2u^2<1/240$. Both bumps in the convolution for that face are strictly positive at the integration argument $Q=I$, hence on an open neighborhood of it. This gives strict positivity of each face weight, including the Wilson factor, and of their product $\rho_0$.

At each site the four oriented leaves use the ordered generator pairs $(A,B'),(B',A^{-1}),(A^{-1},B'^{-1}),(B'^{-1},A)$. They are cyclic shifts of the word $(A,B',A^{-1},B'^{-1})$. The opposite two shifts keep $r,l$ and negate $s$. The next adjacent shift keeps $r$ and changes $l$ to $cd+v\cdot w$. Their vector sum is $8cd\,r$. This computation remains valid on the side-two graph, where a backward edge reads the inverse of the preceding positive bond. The periodic leaves carry no AP signs.

Now $F=\sum_{\ell}(G_\ell-G_\ell^{-1})/8$ and $F^i=-2\operatorname{Tr}(T_iF)$. Thus
$$
 Y_{ij}=2\sqrt\beta\,cd\,(v\times w),\qquad
 t=2c^2u^2,\qquad
 Y=t\sqrt\beta\,[e_3,-e_2,0,e_1,0,0]
$$
for the first field in plane order $12,13,14,23,24,34$ (the first identity uses the scalar parts and vectors of the two links). Here $YY^T=t^2\beta I_3$, so $P_{\rm pol}=(YY^T)^{-1/2}Y$ is exactly the displayed bracket. Moving the free direction to axis one and assigning the nontrivial links in order to axes $2,3,4$ gives another full-rank field whose two plane-$12$ tags are both zero.

## A free AP direction keeps the vacuum nonzero

Use the negative-mass [Wilson formula](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L51) and [half-overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L41-L49) used by the pinned port. Let $f$ denote the direction with identity link. Its AP shift has $N$th power $-I$ and commutes with all the other shifts and their adjoints because the links are constant and seams depend only on their own coordinates. Work on an eigenspace of this shift with eigenvalue $e^{ip}$, $p=(2l+1)\pi/N$. Since $N$ is even, $q=\sin p$ is nonzero. Put
$$
 H_0=-I+\sum_j\bigl(I-(S_j+S_j^\dagger)/2
                  +\gamma_j(S_j-S_j^\dagger)/2\bigr),\qquad
 H_W=\Gamma H_0,\qquad B_f=\gamma_f H_0-iqI .
$$
Here $S_j$ are the four represented shifts including their AP signs. The Laplacians are Hermitian and commute with the spin matrices. Each $\gamma_f\gamma_j$ for $j\ne f$ is skew-Hermitian and commutes with the corresponding skew difference. The free difference contributes exactly $iqI$ after multiplication by $\gamma_f$. Consequently $B_f=B_f^\dagger$. This does not need the other shifts to commute with one another.

We have $H_0=\gamma_f(B_f+iqI)$ and $H_W^2=H_0^\dagger H_0=B_f^2+q^2 I$. The sign formula yields
$$
 \gamma_f D=\tfrac12\left(\gamma_f+(B_f+iqI)(B_f^2+q^2 I)^{-1/2}\right),
 \qquad
 \frac{\gamma_f D-(\gamma_f D)^\dagger}{2i}
 =\tfrac q2 (B_f^2+q^2 I)^{-1/2}.
$$
The right side has definite sign on this block. Each shift is unitary, so $\|H_0\|\le 1+4(2+1)=13$. Applying the imaginary-part bound to a unit vector in this block gives $\|D v\|\ge|q|/26$. The orthogonal block decomposition gives $\sigma_{\min}(D)\ge \sin(\pi/N)/26$. By the [oriented spectral law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/spectral_mass.md#L66-L120), $c_0=p_0>0$ for these fields. This is an even-sector argument. It gives no assertion for a nontrivial binary period.

## Fixed physical profiles and the two signs

Choose an interior chart with a fixed positive margin around $[-1,1]^4$, away from the seams. This is allowed at sufficiently large sides on each [F family](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L1-L43). In these centered lift coordinates put
$$
 \phi(X)=\frac1{32}\prod_{j=1}^4(1-X_j^2)_+^2,\qquad
 S_n=a^4\sum_x\phi(ax)^2,\qquad n=a^{-1}.
$$
The profile and its first derivatives extend continuously by zero. Its supremum plus the sum of derivative suprema is at most $17/32$. Here $n$ denotes the inverse spacing only. For even $n$, the inner interval $|x_j|\le n/2$ contains $n+1$ sites. Hence
$$
 \frac{(3/4)^{16}}{32^2}\le S_n\le\frac{(2+1/n)^4}{32^2},\qquad
 S_n=\frac1{32^2}\left(\frac{256}{315}+\frac{16}{63n^6}-\frac1{15n^8}\right)^4 .
$$
The equality follows by summing $(1-(j/n)^2)^4$ for $|j|\le n$ in each direction and applying the four factors of $1/n$. No profile shrinks with the lattice spacing.

Write $s_i$ for spin basis vectors. Take the first $k$ equation profiles in $\phi(s_1,s_2,s_3)$ and ordinary profiles in $\phi(s_2,-s_1,-s_4)$, meaning a list with one spin vector times $\phi$ per tag. Their spin contraction through $K$ is $I_k$. With raw stacks $V_e,V_o$, set $F_e=a^{-1/2}V_e$ and $O=a^{1/2}V_o$. The equation rows are $F_eD_m$, with the negative contact exponent $-\xi^T F_e D_m C^{-1}F_e^T\xi/2$. By [F (16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L176-L220) the mixed matrix in source order is $M=F_e C^{-1}O^T=V_e C^{-1}V_o^T$.

On the first field take all planes $12$, with any assignment of types to the $2k$ tags. The mixed matrix is diagonal and its $i$th entry equals $S_n(t\sqrt\beta)^{r_i}$ for $r_i$ clover tags in that pair. The source coefficient for $k$ equations followed by $k$ ordinary odd sources is
$$
 (-1)^{\binom{k}{2}}\det M\ p_m
 =(-1)^{\binom{k}{2}} S_n^k (t\sqrt\beta)^r p_m,\qquad r=\sum_i r_i .
$$
Indeed each selected mixed pair places one equation next to one ordinary source. Grouping the equations first costs $\binom k2$ crossings. Permuting the ordinary labels yields the determinant. This gives $+M_{11}$ for one pair and $-\det M$ for two after extracting the mixed factor. Conversion to field order costs another $(-1)^{\binom{2k}{2}}$. This proves the claimed sharp power in the mixed minor, even where the actual weighted vacuum is strictly positive.

## Weighted diagnostics and exact recovery of a squared error

Use one sector throughout a reading. Put $c_h=[m^h]p_m$, with $h=0$ or $1$ as in the anchors, and assume it is real nonnegative. With the original product probability Haar $dH$ the unnormalized weight is $d\nu=\rho_B c_h\,dH$. For an atomic diagnostic replace $dH$ by explicitly assigned nonnegative masses. Write $Z=\int d\nu$ and $L$ for a bounded Borel spectator independent of mass. Then
$$
 R_k(L)=(-1)^{\binom k2}\int L\det M\,d\nu .
$$
The normalized reading is $R_k(L)/Z$ only for $Z>0$, using the vacuum without $L$. At $Z=0$ nonnegativity gives vanishing of every undivided balanced reading. For $h=1$ this uses the coefficient of $m$ of the whole corrected source, including its moving rows. The balanced constant in that case vanishes. No odd flux is assigned to any of the displayed untwisted configurations.

For two atoms of effective weights $w_0,w_1$ with mixed matrices $X,Y$ of size two and $L=1$, direct expansion gives
$$
 ZR_2(1)+\det(w_0 X+w_1Y)=-w_0 w_1\det(X-Y).
$$
In the case $X=A I_2,Y=B I_2$ for real $A,B$, this says $-ZR_2(1)-R_1(1)^2=w_0w_1(A-B)^2$ for the corresponding first pair. Take the two fields with free axes four and one and two positive atomic masses to get strict inequality. The script also tests arbitrary parity jets, including zero weights.

There is an exact way to measure the squared error in a one-pair contraction $X$ with complex profiles $f,g$, target $\tau$, and real tag columns $h_1,h_2$. Split
$$
 X=\sum_{i=1}^4 X_i,\qquad
 X_i=a^4\sum_x f_i(ax)(Kg(ax))_i\,h_1(x)\cdot h_2(x).
$$
For each ordered $(i,j)$ choose equation spin profiles $f_i s_1,\overline{f_j}s_3$ with tag $h_1$, and ordinary spin profiles $(Kg)_i s_2,-\overline{(Kg)_j}s_4$ with tag $h_2$. These component selections preserve the original profile bounds. The mixed matrix is $\operatorname{diag}(X_i,\overline{X_j})$. The conjugations are choices of profile and the source pairing is bilinear. Calling the two-pair readings $R_{2,ij}$ yields
$$
 \int |X-\tau|^2\,d\nu
 =-\sum_{i,j=1}^4 R_{2,ij}(1)
 -2\operatorname{Re}\!\left(\bar\tau R_1(1)\right)+|\tau|^2 Z .
$$
This identity holds for any of the finite nonnegative measures above. Thus an upper bound $Z\varepsilon^2$ on this combination is exactly the normalized $L^2$ estimate when $Z>0$. For the one-pair spectator error,
$$
 \sup_{|L|\le1}\left|R_1(L)-\tau\int L\,d\nu\right|
 =\int|X-\tau|\,d\nu
 \le \sqrt{Z\int |X-\tau|^2\,d\nu}.
$$
Use $L=\overline{X-\tau}/|X-\tau|$ off the exact-match set and zero on it. This proves equality for the supremum and explains why spectator control alone tests a first absolute moment.

## An adversarial three-atom family

This last check isolates what a second-moment premise can imply by itself. Use the first field $U_0$ and two variants $U_\pm$ with
$$
 n_3=\pm\tfrac35 e_2+\tfrac45 e_3 .
$$
They have the same free axis. The resulting three nonzero clover columns span color space since the triple of link axes is linearly independent. The computation above gives $Y_{12}=t\sqrt\beta\,e_3$ and $Y_{13}=t\sqrt\beta\,(\pm 3e_3/5-4e_2/5)$ on the variants. Take all equation tags $Y_{12}$ and ordinary tags $Y_{13}$ with the spin lists just used. The corresponding target in [F (14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226/sources.md#L91-L115) is zero since the planes differ. For $1\le k\le3$ the matrix is $M=X I_k$ with
$$
 X(U_0)=0,\qquad X(U_\pm)=\pm A_n\beta,\qquad A_n=\tfrac35 t^2 S_n .
$$

For $\beta\ge1$ prescribe probabilities $\pi_0=1-\beta^{-5/2}$ and $\pi_\pm=\beta^{-5/2}/2$. To exhibit both normalizations without dividing by any single-field mass coefficient, put $v_i=\rho_0(U_i)c_0(U_i)>0$ and assign atomic base masses $q_i=\pi_i\prod_{j\ne i}v_j$. After multiplication by $v_i$, the vacuum total is $Z=\prod_i v_i$ and the normalized masses are exactly $\pi_i$. The point is that the base measure was **selected** for this diagnostic. It is singular with respect to product Haar.

For this law $\mathbb E X=0$ and, for $r>0$,
$$
 \mathbb E|X|^r=A_n^r\beta^{r-5/2}.
$$
In particular the $L^2$ norm is $A_n\beta^{-1/4}$, smaller in order than $\beta^{-1/60}$. Moments decay for each $r<5/2$, stay bounded away from zero at $5/2$, and grow above it. For three pairs the spectator $\operatorname{sign}X$ gives the normalized ordered response $-A_n^3\sqrt\beta$. The example precludes an inference from the entrywise $L^2$ rate and deterministic clover bound alone to general cubic control. It supplies no obstruction to a stronger result from the actual gauge law. No probability estimate for a neighborhood of these fields under weighted Haar enters the argument.

## Reproduction and scope

Run `python3 -I -B moments_checks.py` with SymPy. The program computes the fundamental leaves, adjoint Wilson blocks for all side-two AP momenta on four fields, certified polar roots, the envelope sum, and the source permutations. It checks the formulas with exact symbolic weights and discrete diagnostics. The AP argument for every even side, the deterministic bounds and the general weighted identities above are paper proofs. The program does not enumerate the full many-site Pfaffian or approximate a Haar integral.
