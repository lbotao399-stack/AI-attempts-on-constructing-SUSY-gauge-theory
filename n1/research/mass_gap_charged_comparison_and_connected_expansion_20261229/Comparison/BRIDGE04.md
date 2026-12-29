# From the relative bound to a four-line comparison

This supplement gives the precise substitution into 04 and an alternative with local Hilbert–Schmidt inputs for general exteriors. The additional results here are paper proofs. Source names and intervals are in [SOURCES.tsv](SOURCES.tsv).

## 1. Choose one cap that works for both estimates

Use the conditions of 29, including the rank comparison and the unobserved minus cap. Write $P=P_+$, $W=P_0$, $V=P_1$ for the three orthogonal projections. Since $V i_+$ is injective, its adjoint takes $\operatorname{ran}V$ onto the plus space. Thus $U=\operatorname{ran}V\cap\ker P$ has complex dimension eight. Real adjoint colors and the spin antiunitary make this four quaternionic dimensions. Use complete spin pairs in the original metric.

Here is a direct check of 29 lines 113–129. Write the neutral range as $(p,Xp)$. Its plus-column inverse is $L_0=[I,X^*]$. For $u\in U$ the doubly localized difference applied to $u$ has components $(-p,u-Xp)=(J_+a,J_-b)$ with $\|a\|,\|b\|\le B_*\|J_-u\|$. Duality gives $\|X J_+\|\le D_0$. Therefore
$$
 \lambda\|u\|\le \|J_-u\|,\qquad
 0<\lambda\le1,\qquad \lambda(1+D_0)B_*\le1.
$$
For a real cutoff $0\le\chi\le1$ equal to one out to $R'$ and zero beyond $2R'$, enlarge $R'$ until $\|\chi u\|\ge\lambda\|u\|/2$ and $\|[V,\chi]\|\le\beta\lambda/4$, $\beta=\sqrt{c_K}\le1$. Exponential tails and the first moment suffice. Use a periodic Lipschitz cutoff, supported away from the cuts for sufficiently large sides. For the observed and unobserved parts $r,e$ of $\chi u$, Sparse 81–101 gives
$$
 \beta\|e\|\le\|(1-V)e\|\le\|r\|+\beta\lambda\|u\|/4 .
$$
Hence the full restriction $A:U\to\mathbb H^m$ to the fixed roster of $m$ observed minus site-color lines inside $2R'$ has $\|Au\|\ge h\|u\|$, $h=\beta\lambda/8$. This uses $\|r\|\le\|Au\|$. The sparse lattice and its translation are fixed in advance.

**Selection with a quantitative inverse.** Choose the four-line submatrix $A_S$ maximizing $|\det_{\mathbb C} A_S|$, breaking ties by any fixed order. In each successive quaternionic kernel of dimension $k$ the sum of squared norms of the row functionals is at least $kh^2$ by testing an orthonormal basis. A row of norm at least $h/\sqrt m$ is available and reduces the dimension by one. Orthogonalizing by these successive kernels yields triangular blocks, each contributing the square of the quaternionic pivot norm. Thus
$$
 |\det_{\mathbb C} A_S|\ge (h^2/m)^4.
$$
This is the determinant bound used in 29. It alone would give $s_{\min}(A_S)\ge(h^2/m)^2$ since complex singular values are paired and bounded above by one.

A stronger bound follows for this **same** maximizer. In $A A_S^{-1}$ the four selected rows give the identity. Replacing selected row $j$ by an unselected row $i$ multiplies the complex determinant modulus by the square of the norm of the quaternionic entry $(i,j)$ of $A A_S^{-1}$. To see this, multiply the replacement matrix on the right by $A_S^{-1}$ and eliminate the other identity rows. Reordering whole pairs changes no modulus. Maximality makes every such entry at most one in norm. Each unselected row therefore has squared operator norm at most four. Consequently
$$
 \|A A_S^{-1}\|^2\le 1+4(m-4),\qquad
 \|u\|\le B\|A_Su\|,\qquad B=\frac{\sqrt{1+4(m-4)}}{h}.
$$
This supplies the detector input to 04. It gives no lower bound on all four-line choices. The determinant and inverse bounds require no field-independent maximizing subset. There are finitely many choices, and the absolute determinants are measurable from the excess projection, for example by taking the square root of the coordinate Gram determinant.

## 2. Literal interface of 04

Let $E_0$ be the rank-eight mask for $S$ and $G=P+E_0$. Write $C=L_0^* i_+^*$ and $D=(G|_{\operatorname{ran}V})^{-1}G$ as full-space maps. Here $C$ is the neutral transition of 04, distinct from the stationary graph displacement. In block form $C=\left(\begin{smallmatrix}I&0\\X&0\end{smallmatrix}\right)$. The two transitions fix their occupied ranges and reproduce their test reads. The charged inverse exists by §1 and equality of ranks.

For Cap04 lines 101–116 and Pair04 lines 49–94 supply
$$
 t=\gamma^{-1/2},\quad B=\sqrt{1+4(m-4)}/h,\quad
 V-W=J M_0 J,\quad \|M_0\|\le B_*,\quad
 d=B_*\sup_n\|J\|_{\rm HS}^2 .
$$
Here $J=J_\alpha$ acts on full spin, and $D_0$ denotes the reference bound in 29 (1). Its squared Hilbert–Schmidt mass counts all twelve complex slots per site. It is finite uniformly at fixed $E,a$ by exponential summation. These data cover the rank, nesting, floor, detector and occupied defect. Two further inputs of the literal theorem are all neutral site-column bounds $\|C e_i\|\le c$ and the equal-norm orbits of the rows of $C$. The theorem uses $n^4$ slots in each such orbit. Estimate (1) of 29 gives $\|C J_\sigma\|\le D_0$, which controls columns near the patch.

On a constant-link Cartan reference with $\delta_n\ge c_0n^{-2}$ the Fourier sum and the full inverse perturbation in [the review](README.md#5-cartan-endpoint-and-the-frame-of-the-unmatched-test) give the uniform neutral columns. In the constant-link site frame, translation-averaged stationary arrays with signed endpoint transport commute with signed translations (Stationary 115–145,245–257,333–370 and Blocking 355–362). The same holds for $C$, so these row orbits are available. Use this frame for the cap selection too. If only the uniform row bounds and no exact orbit symmetry are available, use the row hypotheses of Rows04 and Dress04 directly or the local argument below. Small perturbation in norm does not prove exact equalities of orbit norms.

For Pressure04 lines 23–30,68–88 one still needs the actual quadratic maps $K,L$, the localized change $L-K$, a common margin $\max(\|CK\|,\|DL\|)\le q<1$, and uniform quadratic norms. With $R=(1+CK)^{-1}$, $S_1=(1+DL)^{-1}$, the literal dressed orbit assumptions concern **both** $RC$ and $C'=(1+K)RC$. Translation covariance of the neutral quadratic along with $C$ suffices. The higher signed coefficient family must be the true one after normal ordering the projected letters at each endpoint and then expanding in common coordinates (Integrand 63–107, Paper04 63–116). It must start at a nonzero value and satisfy the normalized insertion and two-leg estimates along the interpolation wherever the Wick sum is nonzero. These conditions do not follow from the bare determinant ratio.

## 3. A local alternative when there are no neutral orbits

Write $\|\cdot\|_{\rm HS}$ for the Hilbert–Schmidt norm and $\|\cdot\|_1$ for the trace norm. In this section the same weight $J=J_\alpha$ factors the occupied defect. Put
$$
 H=\|J\|_{\rm HS},\quad c_J=\|CJ\|_{\rm HS},\quad r_J=\|JC\|_{\rm HS},
 \quad e_0=\|E_0\|_{\rm HS}=\sqrt8,\quad \kappa=\|E_0 J^{-1}\|\le e^{2\alpha R'} .
$$
The hypothesis in 29 gives $c_J\le D_0\|J_{\alpha-\sigma,+}\|_{\rm HS}$. A neutral test equivalent to boundedness of $r_J$ at this fixed mesh is
$$
 \operatorname{Tr}\!\left[J_-\big(i_-^*(1-W)i_-\big)^{-1}J_-\right]\le H_-^2.
$$
Indeed this inverse equals $I+XX^*$ by the orthogonal complement graph formula. Thus $r_J^2=\|J_+\|_{\rm HS}^2+\|J_-X\|_{\rm HS}^2\le\|J_+\|_{\rm HS}^2+H_-^2$. Conversely the test trace is $r_J^2$ exactly, since the two chiral restrictions of the site weight have equal squared Hilbert–Schmidt mass.

For any input $f$, project $Df$ orthogonally onto $\operatorname{ran}(VP)$ as $y=VPu$, with residual $z\in U$. As in Floor04 43–103,
$$
 \|y\|^2=|\langle Cf,WPu\rangle|\le t\|Cf\|\|y\|,\qquad
 \|z\|\le B\|E_0(f-y)\|.
$$
The second bound uses $E_0D=E_0$. Hence
$$
 \|Df\|\le (1+B)t\|Cf\|+B\|E_0 f\|,\quad
 \|DJ\|_{\rm HS}\le a_J=(1+B)t c_J+B\|E_0J\|_{\rm HS},\quad
 \|D E_0\|_{\rm HS}\le B e_0 .
$$
The last bound uses $CE_0=0$. Use the reverse expansion of Rows04 24–33 and $E_0^2=E_0$ to obtain
$$
 \begin{aligned}
 D-C&=(1-D)(V-W)C+D E_0(1-C),\\
 \|D-C\|_1&\le r_0=(H+a_J)B_*r_J+B e_0(e_0+\kappa r_J),\\
 \|JD\|_{\rm HS}&\le r_J+r_0 .
 \end{aligned}
$$
This proves a volume-uniform local charged row estimate and a trace estimate without any global orbit or point-column assumptions once the indicated two local neutral tests are supplied. Conversely,
$$
 \|JC\|_{\rm HS}\le\|JD\|_{\rm HS}+\|J\|\,\|D-C\|_1.
$$
Thus under the 29 hypotheses, boundedness of the complementary neutral trace is **necessary and sufficient** for the joint conclusion $\sup_n(\|JD\|_{\rm HS}+\|D-C\|_1)<\infty$ for the selected caps. This equivalence concerns the one fixed weight. It does not give all point rows or the dressed conclusion.

**Why the other side matters.** Here is a finite-dimensional obstruction to deducing this conclusion from the matrix hypotheses of 29 alone. This example tests the algebra, with no claim of realization by a stationary gauge field. Take five orthogonal local minus quaternionic lines $e_1,\ldots,e_5$ in $E$, set $u=(e_1+e_5)/\sqrt2$, $v=(e_1-e_5)/\sqrt2$, and take a plus line $p$ at distance $l$ from $E$. Use the graph $X p=k u$, zero on the orthogonal complement, with $k=\exp(\sigma l)$. Add the orthogonal excess $U=\operatorname{span}_{\mathbb H}(v,e_2,e_3,e_4)$ to the graph to obtain the charged range. Other coordinates may be padded by trivial plus occupation. Then $V-W$ is supported on $E$, $VP=WP$, $\|J_\sigma L_0\|\le\sqrt2$, and the cap on $e_1,\ldots,e_4$ has least singular value $1/\sqrt2$ on $U$. It maximizes the paired determinant, tied with the cap using $e_5$. Yet $Cp=p+ku$, $Dp=p+ku-kv$, so $\|D-C\|_1\ge k$ and $\|JC\|_{\rm HS}\ge k$. The tied alternative reverses the sign of $kv$ with the same obstruction. In particular, merely taking an adjoint cannot supply the missing weight.

## 4. Dressed local comparison and the remaining response

Suppose also $L-K=J M_1 J$ with $\|M_1\|\le m_1$. If needed choose a common smaller exponent still strictly above $\sigma$ for both defects. This requires genuine rate slack. The quadratic trace cost is
$$
 \|DL-CK\|_1\le a_J m_1 H + r_0\|K\|.
$$
Jacobi differentiation on the straight segment gives the log modulus cost $Q=(a_Jm_1 H+r_0\|K\|)/(1-q)$. For the dressed comparison put $D'=(1+L)S_1D$, $b=\|(1+L)S_1\|$, $r=\|JRC\|_{\rm HS}$ and $s=\|E_0 C'\|_{\rm HS}$. Dress04 61–83 gives exactly
$$
 \begin{aligned}
 D'-C'={}&(1+L)S_1(1-D)(V-W)RC\\
 &+(1-D')(L-K)RC+D'E_0(1-C').
 \end{aligned}
$$
Factoring the weights and the mask as in §3 gives
$$
 \|D'-C'\|_1\le r_1=b(H+a_J)B_*r+(H+b a_J)m_1 r+b B e_0(e_0+s).
$$
Only $r,s$ are extra dressed row costs here. For example a bound $\|(1+KC)^{-1}\|\le u_0$ and $\|JKJ^{-1}\|\le v_0$ suffices, since $RC=C(1+KC)^{-1}$, $r\le r_Ju_0$ and $s\le\kappa(1+v_0)r$. The reversed resolvent norm requires a check of its own. A bound on $CK$ does not supply that norm by swapping the factors.

There is a more direct criterion when $K^2=0$ as for the projected particle–hole quadratic (Paper04 65–70), and $\|JKJ^{-1}\|\le v_0$ uniformly. Since $RC=(1-K)C'$, one has
$$
 r\le(1+v_0)\|JC'\|_{\rm HS},\qquad s\le\kappa\|JC'\|_{\rm HS}.
$$
Given the bare estimates of §3, bounded $b,m_1,v_0$ and the compatible weight, a single neutral dressed bound on $\|JC'\|_{\rm HS}$ then suffices for both $\|D'-C'\|_1$ and $\|JD'\|_{\rm HS}$. It is also necessary for their joint boundedness by the triangle inequality. This statement leaves the quadratic margin and higher response needed for pressure unchanged.

For the exact higher Wick sum $Z$ on this path assume $Z(0)\ne0$, $|I|\le j|Z|$ and $\|T_{\rm resp}\|\le g|Z|$ wherever $Z\ne0$. Differentiation gives $|Z'|\le(j+g r_1)|Z|$ there. At a zero the derivative of the squared modulus vanishes. Monotonicity of $\exp(2(j+g r_1)x)|Z(x)|^2$ excludes any zero, and the reverse estimate gives the other direction. Multiplying the displaced bare ratio $b_*$ of 29, with the Gram cost included once, by the scalar and correction factors gives the sufficient lower ratio
$$
 b_{\rm full}=b_*\exp(-s_*-Q-j-g r_1).
$$
Here $s_*$ bounds the scalar log modulus change including the compensated gauge action, stationary scalar and extracted regular scalar in the same units. Use the genuine density in Reset 25–47 and Margin 134–148. The exceptional packing must be one or accounted for separately with a verified bound. The local variant in §§3–4 uses weighted neutral rows in place of the global column and orbit conditions of the packaged Lean statement. Its quadratic defect is required to factor at a compatible weight. Neither variant establishes the physical response bounds.

## 5. A fixed physical sum and a sufficient mass transfer

Fix the roster of roots in §1. Include every pattern with zero plus count, four total minus lines and at most three per root, including **all** allowed color choices at each such root. There are at least two nonempty roots in each term. This is a fixed subsum of Probe (3) at the chosen spacing. Use Probe 40–129,133–189 including the actual waves, full contact exponential, original left-source order, the minus sign per line and the permutation signs when changing order. The product uses the one joint history justified by separation. Choose the cap in the physical site frame. If local frames are changed to prove the buffer hypotheses, return to the original axes before choosing the four lines. The norm of the full roster restriction is invariant under these color rotations, while the winning subset may change. The identity $X_i\Omega_+=0$ uses Erratum 2–8. The matched Wick prediction vanishes term by term by Probe 191–232.

For a fixed label set $A$ of four minus lines, the complete-pair functional on an individual substituted microscopic ket equals $P(A)\ge0$ by Square 18–61,122–151. Its modulus equals that of the coefficient against the filled plus wedge with the four minus pairs added. This is an operator identity in the coefficient basis, including for a general ket, with the source-order signs restored. At fixed output links **and tags**, let $n_A$ be that signed functional on the exact density $\mathcal H_s$. By linearity and the positive integration over finer histories (Variation 70–103), $n_A\ge0$ almost everywhere. Let $N=\sum_A n_A$ and $Z_0$ be the empty coefficient of the same density. Then $N$ dominates the largest such exact coefficient modulus, even when the maximizing label depends on the output. A simultaneous full-measure set is available because the roster is finite. No measurable sign or adaptive physical observable is needed. A stationary coefficient in place of the exact one would invalidate this deduction.

Let $\mu$ be the unweighted output probability and $\mathcal Z=\int Z_0\,d\mu>0$. One sufficient test uses a positive measure $\pi$ on matched pairs of outputs $(x_0,x_1)$ with identical exterior, supported on pairs where the full estimate gives $N(x_1)\ge b_{\rm full}Z_0(x_0)$. Suppose its first marginal is dominated by $\mu$ and carries $\int Z_0\,d\pi_0\ge p\mathcal Z$, while its second marginal is dominated by $A_{\rm dom}\mu$ for a finite positive constant $A_{\rm dom}$. Then
$$
 \frac{\int N\,d\mu}{\mathcal Z}
 \ge \frac{\int N\,d\pi_1}{A_{\rm dom}\mathcal Z}
 \ge \frac{p b_{\rm full}}{A_{\rm dom}}.
$$
In particular, if the first endpoints form a reference set of normalized vacuum mass $p$ and each has admissible second fillings of conditional unweighted mass at least $\eta$ at that exterior, sample from that conditional law restricted to the admissible fillings and renormalize. Integrating the first endpoints against restricted $\mu$ gives $A_{\rm dom}\le1/\eta$ by disintegration. This displays the required control on the second marginal, even for a many-to-one replacement. It never divides by a charged vacuum coefficient.

The joint reference event at the required buffer, a controlled change of fillings for the true output law, and the scalar, quadratic, higher and exceptional controls for the same pair remain open. The constants would have to persist through the actual fixed-period cutoff limit followed by the selected period limit with the stated observable included on that carrier. These requirements prevent an inference from the deterministic bound alone.
