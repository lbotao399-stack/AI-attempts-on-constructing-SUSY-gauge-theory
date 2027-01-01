# Microscopic standing waves visible through the physical low projection

Issue 908. Same author, immutable input, physical law and limits as [paired cut](paired_cut.md). We give a quantitative **pointwise** obstruction on a fixed fractional physical annulus, away from the divided pole at fixed cutoff. We also estimate the integrated isolated coherent part. [Quartet §§2–6](../quartet.md) supplies the transverse opening, auxiliary rows and saturation at smooth centers with clover $O(t^2)$, $t=\pi/n$. Here the clover can be $O(y^{-1/2})$ with coherent projection of order $y^{-1}$ at heights of order $t$.

## 1. Result

Set
$$
 t=\pi/n,\quad b_*=y^{-1/2},\quad
 t_N=b_*S_y,\quad S_y=\exp((\log\log y)^2),\quad
 Z_w=\exp\Big(\sum_{s\le j<N}z_j\Big),\qquad \theta=1/100 .
$$
Here $z_j$ are the actual wave logarithms, $Z_w^{\pm1}=n^{o(1)}$ by [AP raw (3)](../../overlap_adjoint_20261205/overlap_ap_raw_dec25.md). The stencil unit $t_N$ is as in [components §1](../../overlap_adjoint_20261205/overlap_occupied_components_dec24.md). Use the nonnegative bumps, separated roots, path and chiralities of quartet §1 and put
$$
  D_J=a^{-3/2} b_*^2/t_N,\qquad D_B=\sqrt{a Z_w}.
$$

There exist $\delta_0,\kappa>0$ independent of depth such that for every sufficiently fine cutoff and $0<\delta\le\delta_0$ there are open sets of positive vacuum probability and a history event of positive conditional probability with all the following properties.

* There is a single low quartet at $a\delta/2<c<a\delta$, with fifth height at least $\kappa a$. Take the low mask equal to one on the quartet, zero elsewhere.
* Each full physical current $J$ and gamma stack $S$ sees the quartet, with both norms bounded as follows,
$$
  c_0 D_J L^{-\theta N}\le
       \|J E_c\|,\ \|S E_c\|\le C_0 D_J L^{\theta N}.
                                                                    \tag{13}
$$
Each auxiliary end satisfies $\|B E_c\|\asymp_{s,d} D_B$ on the event.
* The low pair matrices of [paired cut §1](paired_cut.md) satisfy
$$
 \boxed{\quad
 c_1\frac{D_J^k D_B^{2-k} L^{-k\theta N}}{a\delta}
      \le\|A\|\le C_1\frac{D_J^k D_B^{2-k} L^{k\theta N}}{a\delta}.
 \quad}                                                            \tag{14}
$$
Use $J,J$, $S,S$, an open auxiliary end against either current type or $B,B$. For $B,B$ the same lower bound holds after contraction with the prescribed adjoint path.

Thus even at fixed $\delta$ the current-current reading can grow at least as
$$
        c_\delta\, a^{-4+2\theta}/(y S_y^2) .                       \tag{15}
$$
The projected one-end square $a\|J D^{-1}E_c\|^2$ is at least $c_0 a^{-4+2\theta}/(yS_y^2\delta^2)$ there, likewise for $S$. Hence the uniform Wilson gap, weak size $\|1-U_\ell\|\le C y^{-1/2}$ in some gauge and isolation of a low block do not imply the sought deterministic derivative gain. This is distinct from sixth-moment divergence as $\delta\to0$ at fixed cutoff.

## 2. The periodic carrier and its zero fiber

Use the laboratory axes of [the Clifford test](../check_quartet.py), $T_i=-{\rm i}\sigma_i/2$ and $L_i={\rm i}\,{\rm ad}_{T_i}$. For bounded real color vectors $V_{\mu q}$ with $V_{0q}=0$, put
$$
 Z_\mu(x)=\sum_{q=\pi/2,\pi/4}\sin(q x_0)V_{\mu q},\qquad
 U_\mu(x)=\exp\!\big(-[b_* Z_\mu(x)+t A_\mu]\cdot T\big),          \tag{16}
$$
where $A$ is the seed (23) of quartet §2 with $b,e$ fixed, $r,z$ adjustable. The eight-site period divides every selected $n$. Use Bloch factors $\exp({\rm i}k\cdot x)$ with the four AP frequencies, taking $k_0$ modulo $\pi/4$ with zero interior to the reduced interval. Each fiber has dimension $8\cdot12$.

In the *symbol* only put $t=0,k=0$ first and replace $b_*$ by $\lambda$. At $\lambda=0$ the small subspace of $|D|$ consists of the 12 constant spin-color columns, separated by a fixed gap from the rest. Its dimension stays 12 at small $\lambda$. Site inversion $I_0:x\mapsto-x$ commutes with $|D|^2$ and
$$
  I_0D I_0=D^\dagger=\Gamma D\Gamma .
$$
Indeed $Z_\mu(-x-\hat\mu)=-Z_\mu(x)$ exchanges forward and backward shifts on this periodic fiber, and polar calculus preserves the relation. The involution acts as $+1$ throughout the small subspace since its minus rank there is continuous and initially zero. Thus $D$ is self-adjoint on that reducing subspace. By $D+D^\dagger=2D^\dagger D$ all these heights are **exactly zero**. This expansion point is never used as an allowed AP momentum.

For the small projection $P$ use the polar frame $V=P U_0(U_0^\dagger P U_0)^{-1/2}$ from the normalized constants $U_0$. It preserves chirality and is real analytic near the origin by both gaps. With $D_{\rm eff}=V^\dagger D V$,
$$
 D_{\rm eff}(k,t,\lambda)=D_{\rm eff}(k,t,0)
                      +O\big(|\lambda|(|k|+t)\big).
                                                                    \tag{17}
$$
The difference vanishes at $k=t=0$ by inversion. Apply bounded mixed derivatives on a smaller box, also after bounded seed parameter derivatives. At $\lambda=0$ the effective symbol is the original constant 12-block. Away from the small momentum box all folded free heights have a fixed gap and the change is $O(t+|\lambda|)$.

At $p=t(1,1,1,1)$ the lower-left block of $(D_{\rm eff}-D_{\rm eff}^\dagger)/({\rm i}t)$ has seed limit $W$ of quartet §2 with error $O(t+|\lambda|)$. It extends analytically at $t=0$ for each small $\lambda$. The implicit function theorem on its scalar Schur complement by (24) there gives $r(t,\lambda),z(t,\lambda)$ with $O(t+|\lambda|)$ changes. Set $\lambda=b_*$. All small heights at $p$ are $O(t)$, so vanishing of the skew part gives a zero of $D$. The partner is at $-p$. On the rest of these fibers the gap is at least a fixed multiple of $t$ by the complementary Weyl singular values. At the other momenta within $Ct$ of zero use the seed gaps from quartet §2 and the $O_C(b_*t)$ error, including the changes of $r,z$. For $Ct<|k|$ in the small box the free gap is at least $c_0|k|$. Choose $C$ large to absorb the $O(t)$ perturbation, then take $b_*$ small in (17). Thus there is exactly a $(2,2)$ zero with fifth height at least $\kappa_0t$. The hard heights at $|k|>Ct$ in the low branch are comparable to the corresponding free heights.

## 3. Projecting the clover

At $t=k=0$ write a low column as $u+\lambda\psi_1(x)+O(\lambda^2)$, suppressing $1/\sqrt8$. Use one frequency $q$ and two transverse directions $i<j$, $V_{iq}=\mathbf e_2$, $V_{jq}=\mathbf e_3$. Put $M=\gamma_i{\rm ad}_{T_2}+\gamma_j{\rm ad}_{T_3}$. For the Wilson matrix $X=\Gamma H$ the first variation on constants is $-\sin(qx_0)M$, skew on the transitions to the two excited modes since transverse momenta vanish. At zero amplitude $X_0=-1$, $X_{\pm q}=-\cos q\pm{\rm i}\sin q\,\gamma_0$ are unitary. The derivative of the half polar factor gives
$$
   D'_{\pm q,0}=(1-X_{\pm q})X'_{\pm q,0}/4 .
$$
Indeed the polar derivative at a unitary $U$ is $(X'-U X'^\dagger U)/2$ before the outside half. Differentiating $D V=0$, with the constant projection of $V'$ zero by the polar frame, gives
$$
 \psi_1(x)=-\tfrac12\cot(q/2)\cos(qx_0)\,\gamma_0 M u .             \tag{18}
$$
For the sign, $D_q^{-1}(1-X_q)/4=-{\rm i}\gamma_0\cot(q/2)/2$, and the positive and negative sine coefficients multiplied by $-{\rm i}$ and $+{\rm i}$ respectively give $-\cos$.

The four oriented leaves give $F_{ij}=\lambda^2\sin^2(qx_0)T_1+O(\lambda^3)$ since $[T_2,T_3]=T_1$. For $F_{0i}$ they give $-\lambda\sin q\cos(qx_0)T_2+O(\lambda^3)$, the centered difference with no quadratic term since each leaf lies in one subgroup. For $F_{0j}$ replace $T_2$ by $T_3$. Contract with the column and average the cell. Writing $v$ for the first color coordinate of $u$, the coefficient of $\lambda^2$ in the six spinors has exactly these entries,
$$
  (ij):\tfrac12v,\qquad
  (0i):\tfrac{1+\cos q}{4}\gamma_0\gamma_j v,\qquad
  (0j):-\tfrac{1+\cos q}{4}\gamma_0\gamma_i v .                   \tag{19}
$$
Indeed the $T_2$ component of $\operatorname{ad}_{T_3}u$ is $v$, and $\sin q\cot(q/2)=1+\cos q$. Different frequencies are orthogonal in the eight-point sum. For general arrays (16) the mean at this order is a homogeneous quadratic polynomial in the coefficients. The linear term always averages to zero.

## 4. Detection after the physical inverse

As in quartet §4 take $e\to0$ in the limiting selected vectors in the explicit frame, with $b$ fixed. The $p$ vector on each chirality has color $c_+$ and spin up, the $-p$ partner has color $c_-$ and spin down up to phase. Their first color components span both spins. For a single example in (19) the $(ij)$ component alone gives an injective map on this pair. As the arrays vary the images together span the **entire twelve-dimensional** raw reading space on each chirality. In fact subtract the two choices of cosine in (19) to isolate the electric terms, then isolate the transverse terms. For the electric terms, write $A_j=\gamma_0\gamma_j$ restricted to the given chirality. They anticommute and square to $-1$. The three output entries of a linear combination are
$$
  A_2v_{12}+A_3v_{13},\qquad
 -A_1v_{12}+A_3v_{23},\qquad
 -A_1v_{13}-A_2v_{23}.
$$
Vanishing of the first two gives $v_{13}=A_3A_2v_{12}$ and $v_{23}=-A_3A_1v_{12}$. The last then forces $v_{12}=0$ by invertibility of the product of the three $A_j$.

For the actual bump at each end the column multipliers include $d^{-4}\int f(x)e^{\pm{\rm i}\pi\sum x_\mu/d}\,dx$, nonzero by the small positive support, with the lifted spin signs. Average periodic coefficients against the smooth profile times this plane wave cell by cell with error $O(t)$ in the normalized mean. The perturbation from changing $k,t$ in the analytic cell frame is also $O(t)$. In the constant coordinate of the selected low column the changes of the Weyl vectors are $O(b_*+t)$ for fixed $b,e$, by the complementary gap in the scaled block. They change the quadratic *mean* by $O(b_*^2(b_*+t))$. The mean of the linear term vanishes for every constant coordinate. Thus the normalized average divided by $b_*^2$ tends to the indicated quadratic map on the seed vectors at fixed $e$, with error $O(b_*+t/b_*^2)$.

The fitted orientation of [inverse (6)](../../overlap_adjoint_20261205/overlap_division_inverse_dec24.md) multiplies the raw sum by its original scalar and matrix. After the $a^{1/2}/g$ in the current and $n^2$ from the normalized wave, the scalar is a fixed positive constant times $a^{-3/2}/t_N$, with the normalized inverse matrix $L^{-7N/2}C_{N,0}^{(7/2)}$ still acting. Its singular values belong to $[L^{-\theta N},L^{\theta N}]$ by inverse §1. The gamma map has rank six and a fixed positive least *nonzero* singular value by quartet §4. Thus the composite costs at worst the same lower factor times a constant **after** projection off its kernel in raw coordinates.

For any two such six-plane kernels, some array in a bounded open coefficient ball in (16) has both projected norms bounded away from zero and both unprojected maps injective in the limit $e=0$. Indeed the four required nonvanishings are nonzero real polynomials (squared projected norms or Gram determinants) by (19) and the span. Their product is not identically zero. Compactness of the two Grassmannians now gives a finite set of arrays with a uniform positive maximum of the smaller bounds. Choose $e>0$ sufficiently small, then $t,b_*$ small, using this finite set. All estimates hold on at least one array at each depth. No favorable limiting orientation or equality of the two chiral renormalizations has been assumed.

## 5. Opening the quartet on actual configurations

Use the four translations of quartet §3. More explicitly fix the tuned center of (16), translate each link on the right by its center inverse times the link obtained by changing $r,z$ and adding the two $2p$ harmonics as in (25) there, with the same periodic carrier present. Each change in the Lie exponent includes the factor $t$. The scaled four-dimensional opening Jacobian at the center tends to the one in (24),(28) of that paper. For the constant variations use (17). For the harmonics, the two folded fiber spaces have fixed dimension, and $2p$ connects the two fibers, with no alias at $4p$ for sufficiently large $n$. Dividing the derivative by $t$ removes its explicit factor. The resulting matrix elements of the Wilson variation converge to their zero-carrier values by the analytic exponential and the $O(b_*+t)$ changes of the two cell columns. For the polar derivative use the two fiber resolvents of $X^\dagger X$ in the inverse-square-root formula. Their contour has fixed gap, hence the same continuity. Frame derivatives do not enter since the cluster is at zero. Thus the scaled smallest singular value stays positive. As in quartet §3 the contour of $\Gamma D/t$ about zero has fixed radius less than half the fifth scaled gap. The first two parameter derivatives of $D$ are $O(t),O(t^2)$ by the Wilson gap. The same resolvent proof therefore gives a uniformly covered ball in the four opening coordinates $\xi$ with $\rho=|\xi|$ and
$$
        2c\sqrt{1-c^2}=t\rho,\qquad
        K E_c=\frac{2(1-c^2)}{{\rm i}t}\frac{Q E_c}{\rho^2},
        \qquad Q=(D-D^\dagger)/({\rm i}t).
$$
This is the exact half-overlap formula (27). A small fixed cap and a subannulus of $\rho\asymp_d\delta$ map into the interval of §1, uniformly for $0<\delta\le\delta_0$.

Here the stability of the *averaged* projection needs care. A rough link displacement of at most $\varepsilon t$ changes a polar-identified unit column by $O(\varepsilon)$ in counting norm, and its clover by $O(\varepsilon t)$ pointwise. Write $\Delta\psi$ for that column difference. The free signed difference operator satisfies
$$
 \|\nabla\Delta\psi\|\le C\|D(1)\Delta\psi\|
       \le C\varepsilon(b_*+t).
$$
Indeed $D^\circ$ kills the original column, the new one has $D$ norm $O(\varepsilon t)$, $\|D-D^\circ\|\le C\varepsilon t$, and $\|D^\circ-D(1)\|\le C(b_*+t)$. The first inequality is the free symbol estimate with all signed seams. Decompose the center clover into its order-$b_*$ periodic zero-mean part and an $O(b_*^2+t)$ remainder. The former is a forward difference in direction 0 of a bounded eight-periodic function times $b_*$. Move that difference onto $f\Delta\psi$ by summation by parts. The profiles on a common lift cost $O(a)$ on differentiation. Since $\ell^1$ costs $n^2$ times counting norm, after dividing the sum by $n^2$ the resulting error is $O(\varepsilon b_*(b_*+t+a))$. The remainder costs $O(\varepsilon(b_*^2+t))$. Including the direct clover change, the total error is $O(\varepsilon b_*^2)$ after delay. A pointwise $O(\varepsilon b_*)$ estimate would have been too large. The same argument applies to all the translated fields within this radius. Reduce $\varepsilon$ uniformly before the opening radius and $\delta_0$ are fixed.

For the full current stack both outside maps are injective on the two columns, with their stated lower factors. For the gamma stack use the four-axis identity of quartet §4 on the projected maps before paying the singular-value factors. This gives a cap of fixed positive area with both gamma ends detected in the mixed product. A single gamma end against an open full-rank end needs only the one projected norm. In the paired frames $C^{-1}\bar P_-=P_-U_-$ for a fixed unitary $U_-$ as in quartet §4. The middle matrix is a unitary times $\sqrt{1-c^2}/c$ acting between the two column spaces. These are exactly the ordered source contractions with the original transpose.

## 6. The shared history and the measure

On the additional event of quartet §5 require the sampled links from level $N-1$ down to $s$ within $h_j=h_*(N-j)^{-2}(1+x_j)^{-1/2}$ of identity in the raw representative. At the fine level now use $h_N=C(b_*+t)$ with $C$ fixed by the finite list of arrays. All discrepancies are small at fixed radix and the weak repairs and clipping are inactive by [repair (1)–(3)](../../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md). The telescoping contraction of the actual signed four-box kernels against the identity-link kernels costs $O_L(h_*+b_*+t)$. The center columns themselves are within $O(b_*+t)$ of the seed columns at fixed $e$. At each selected root use (33) there, the four-axis sinc multiplier with nonzero fixed lower bound. This gives two singular values comparable to $D_B$ at each end. For the adjoint path choose a smaller cap with $|q_{\rm open}|/\rho$ bounded below, where $q_{\rm open}$ is the diagonal complex entry in (26) there. The $e\to0$ limit of the two color columns is still $c_+,c_-$ up to the phases. The contracted spin matrix therefore has the nonzero lower bound by the same trace calculation. All reductions of $e,h_*,\varepsilon$ can be made after fixing the finite list and the cap lower constants at $e=0$.

The shared event has probability at least $\exp(-C_{s,d}n^4)$ since $\beta_N h_N^2=O(1)$ and the proof of quartet §5 for later levels is unchanged. This proves (13)–(14) on genuine sets. They are within the strict collar since plaquette chords are $O(b_*+t)$, and the shifted gauge weight lies between $\exp(-C n^4)$ and one since $\beta_{\rm bare}(b_*+t)^2=O(1)$. The gauge neighborhoods can be chosen open by the strict annulus and cap and continuity. The probability of the saturated gauge-orbit tubes of radius $\varepsilon t$, restricted to the annulus and simultaneous detection, lies between
$$
 \exp\{-9V\log n+\tfrac92 V\log(1+\beta_{\rm bare})\pm C V\}
                         \delta^6,\qquad V=n^4,                     \tag{20}
$$
where the signs denote upper and lower constants. To verify the hard factor in (34) of quartet, compare each fiber to the free one using (17) and the hard gap away from the small box. The finitely many exceptional low momenta contribute at worst a fixed power of $t$ outside the quartet. On rough balls the extra $O(\varepsilon t)$ is absorbed by half the fifth gap. Thus $\exp(-CV)\le p_{\rm hard}\le1$ by the AP free product. The remaining proof of (20) is the Haar comparison of quartet §6. For the upper bound cover site gauges with $(C n)^{3V}$ net points and average the four right translations on an enlarged raw ball of volume at most $(C/n)^{12V}$. For the lower bound fix a spanning tree at the center values, paying $(c_0/n)^{9V+3}$ on non-tree links. For each fixed translation the restoring site gauges depend only on the tree and preserve Haar on the remaining links. The Jacobian bounds and uniform coverage above on the smaller starting ball give the factor $\int_{\rho\asymp_d\delta}\rho^3\rho^2\,d\rho\asymp_d\delta^6$ on the indicated cap. The second power comes from $p_0=c^2p_{\rm hard}$. Polynomial factors in $t$ enter the exponential constants. Divide by (35) there with the same unrestricted denominator. These bounds pay the restricted first absolute low moment with $\delta^5$ times the same small exponential. We use no symmetry of the full law for the signed integral.

At the tuned kernel the two-slot test vanishes while the injective $J$ and $B$ stacks detect the signed four-slot determinant in the full kernel top. Restore that top and its complementary polynomial at every rank, with all contacts as in paired cut §4. Formula (15) concerns divided readings on invertible fields. It does not imply a divergent signed or absolute vacuum first moment.

## 7. A restriction that does not need the tube volume

One can test the following conditions on **any** configuration, using the same fitted law. Require the annulus and fifth gap of §1, the relevant lower bound of (14), and the upper bounds
$$
  \|J\|,\|S\|\le C a^{-3/2} b_* L^{\theta N}/t_N,\qquad
  \|B\|\le C D_B .
$$
These bounds hold on the examples by their clover size and the Schur contraction. Use the open auxiliary matrices here. With $k=1,2$, condition (11) of paired cut follows when
$$
             \delta\le c_2 b_*^k L^{-2k\theta N}.
$$
Indeed then $\alpha\ge c_3 b_*^k L^{-2k\theta N}$ and $c/v\le\delta/\kappa$. On **all** configurations passing the tests in that range, write $\mathcal E$ for the event and
$$
      m_k=c_1D_J^k D_B^{2-k} L^{-k\theta N}/(a\delta).
$$
The integrated second moment (1) and detection imply
$$
  \mathbb P_0(\mathcal E)\le C R_N^k/m_k^2,\qquad
  \mathbb E_0[\|A\|\,;\mathcal E]\le C R_N^k/m_k .                  \tag{21}
$$
For $k=2,\eta=.001$ the latter is at most $C\delta\, y S_y^2 a^{3.878}$, for $k=1$ it is $C\delta\,y^{1/2} S_y Z_w^{-1/2} a^{1.939}$. For $k=0$ take a sufficiently small fixed $\delta_0$. The bounds in (21) are then $C(\delta/Z_w)^2$ and $C\delta/Z_w$, along with the unconditional-on-$Z_w$ bound $C$ for the restricted first moment by Cauchy–Schwarz. They retain the actual wave. None of these estimates assumes the field is close to (16). In particular the large pointwise projection alone is not the missing contribution. For the unrestricted low band one still needs to estimate interference, and the finite low readings and their limits. We have not supplied that step.
