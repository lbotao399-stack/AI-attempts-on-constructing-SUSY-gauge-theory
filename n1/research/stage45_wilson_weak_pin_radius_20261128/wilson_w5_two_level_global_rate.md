# Global exact two-level scalar rate at nonnegative mass

Use the exact generated two-level arithmetic W5 functional of [the joint forest theorem](wilson_w5_exact_two_level.md), with the original thermal seam and pins. This note evaluates its scalar with all retained and fine Grassmann marks zero. Keep \(0\le m\le m_2\). Every real terminal compact field \(V_2\), including arbitrary curvature and holonomy, is allowed. Singular rough joint histories at \(m=0\) occur as in the joint forest theorem.

For the actual period and original forest coordinates define
\[
 \begin{aligned}
 {\cal I}_2(V_2)
 =\min_{U_0,U_1}\bigl[
 &S_W(U_0)
    +4\kappa\sum_e\bigl(|q_0(e;U_0)|-U_{1,e}\cdot q_0(e;U_0)\bigr)\\
 &+4\kappa\sum_e\bigl(|q_1(e;U_1)|-V_{2,e}\cdot q_1(e;U_1)\bigr)
 \bigr].
 \end{aligned}                                                \tag{1}
\]
The two levels have equal \(g,\kappa\). There is \(C<\infty\) uniform in terminal volume, compact fields, holonomies and the stated mass range, such that the exact twice-blocked scalar is positive and
\[
 \left|
 \frac{g^2}{V_2^{\rm vol}}\log
          \frac{\rho_{2,g}(V_2,0,0)}{\rho_{2,g}(\mathbf1,0,0)}
       +\frac{{\cal I}_2(V_2)}{V_2^{\rm vol}}
 \right|
 \le Cg^2(1+\log(1/g)).                                      \tag{2}
\]
Here \(V_2^{\rm vol}\) denotes the number of terminal cells. The compact rate satisfies the exact minimization identity
\[
 {\cal I}_2(V_2)=\min_{U_1}
   \left[
     {\cal I}_1(U_1)+4\kappa\sum_e
                  (|q_1(e;U_1)|-V_{2,e}\cdot q_1(e;U_1))
   \right]
\]
with the original one-step rate. This is a real scalar assertion through the exact full first output by Berezin and gauge Fubini. It does not provide a complete rooted rough-output envelope, and it gives no sign statement at negative mass.

## Positive compact Pfaffian and a fixed-degree link comparison

In the two nested original forests, use the independent nonforest Haar links directly, with their fixed tree identities, rather than centering them at a staircase. The average \(Q_i\) at each level is then its original \(1/9\) site sum in the corresponding root frames. The joint internal precision of the previous note depends on the original compact nonforest \(U_0\) links through \(D_W(U_0,m)\). The two \(Q_i\) are fixed in these frames. The intermediate independent Haar links \(U_1\) still enter both original gauge kernels, but do not enter this scalar joint matrix.

Let \(x=(x_0,x_1)\) and \(r=x_1-Q_0x_0/\sqrt3\). For real \(m>0\) the real joint form obeys
\[
 \operatorname{Re}\langle x,Mx\rangle
     \ge m\|x_0\|^2+3\|r\|^2,\qquad
 \|x_0\|^2+\|x_1\|^2
     \le\tfrac53\|x_0\|^2+2\|r\|^2 .
\]
Thus \(M\) is accretive on every compact gauge configuration at positive \(m\), without any claim of a gap uniform down to \(m=0\). It is charge symmetric and \(\gamma_5\)-Hermitian under the block-diagonal spin involution. An interpolation of \(M\) to the identity preserves these properties and the positive real part. The determinant is real, cannot vanish and is positive at the identity. The normalized Majorana Pfaffian, whose square is that determinant, is therefore real, nonzero and positive with the original analytic orientation from identity. At \(m=0\) the same Pfaffian is nonnegative by continuity. Denote the oriented ratio by \(p(U_0)\).

The operator norm of \(M\) is uniformly bounded. At the coherent identity \(U_0=\mathbf1\) its actual gap for \(m=0\) follows by the compound rooted-cell inequality of the previous note, retaining the same antiperiodic time seam. This gap also holds for nonnegative \(m\). Since the numbers of fine and intermediate sites are fixed multiples of \(V_2^{\rm vol}\), uniformly
\[
       0\le p(U_0)\le e^{CV_2^{\rm vol}},\qquad
                      p(\mathbf1)\ge e^{-CV_2^{\rm vol}}.
                                                               \tag{3}
\]

With every other link fixed, \(p\) is a polynomial of degree at most 12 in the four quaternion components of a single original independent fine link. Indeed that link changes the pair of offdiagonal Wilson hopping blocks between its original endpoint sites. In the skew Majorana precision these blocks are \(B\) and \(-B^T\), and \(B\) is linear in that link's adjoint rotation matrix with spin rank at most two, hence has rank at most six for every real \(3\times3\) color matrix. In the exterior expansion of the Pfaffian no more than six copies of its link-dependent skew form can occur, since its \(k\)-fold wedge contains \(k\)-row minors of \(B\). Thus the degree in the adjoint entries is at most six. Each adjoint entry is quadratic in quaternion components. The original fine periods, divisible by nine, ensure the two endpoints are distinct. The fixed thermal sign on a seam link changes no rank or degree.

The required one-link lower comparison is elementary. For any nonnegative function \(p_0\) on \(SU(2)\) that is the restriction of a real polynomial of degree \(\le D\), every Haar ball \(B_\varepsilon(c_*)\) of small radius, and every \(u_*\in SU(2)\), one has
\[
       \int_{B_\varepsilon(c_*)}p_0(u)\,du
              \ge c_D\,\varepsilon^{2D+3}\,p_0(u_*).
                                                               \tag{4}
\]
Left-translate the center, which is an orthogonal linear change of quaternion coordinates. In stereographic coordinates write the unit quaternion as
\((1-|y|^2,2y)/(1+|y|^2)\) for \(y\in\mathbb R^3\). Then
\(P(y)=(1+|y|^2)^D p_0(u(y))\) is a polynomial in three coordinates of degree at most \(2D\). On a Euclidean ball of radius \(c\varepsilon\) the Haar density and \((1+|y|^2)^D\) are uniformly bounded above and below. Scale to the unit ball. Equivalence of the coefficient norm and the integral of the absolute value on this fixed finite-dimensional polynomial space bounds each coefficient of \(P\) by
\(C_D\varepsilon^{-2D-3}\int_{B_\varepsilon}p_0\,du\).
The norm equivalence follows, for example, by minimizing the continuous integral norm on the compact coefficient unit sphere, where its minimum is positive. Each monomial of degree at most \(2D\) divided by \((1+|y|^2)^D\) is bounded on all \(\mathbb R^3\). This bounds the evaluation at any \(u_*\), including the missing antipode by continuity. Nonnegativity is exactly what replaces the integral of \(|p_0|\) with its original signed integrand. This proves (4).

Apply (4) successively to every independent original fine link, always evaluating \(u_*=\mathbf1\). The function of each remaining link is still nonnegative, with the same one-link degree bound \(D=12\). Thus on every product of balls of radius \(\varepsilon\) around arbitrary fine centers, positivity and Fubini give
\[
        \int_{\prod_e B_\varepsilon(c_e)}p(U_0)\,dU_0
               \ge(c_D\,\varepsilon^{2D+3})^{244 V_1^{\rm vol}}
                                                    p(\mathbf1).
                                                               \tag{5}
\]
The fixed tree links and all original frame Jacobians are already retained. No separate averaging in the relative compact history is inferred from this pointwise polynomial estimate.

## Exact weak-coupling scalar asymptotics

Extract the two original factors \(3^{-6(V_1^{\rm vol}+V_2^{\rm vol})}k_t^{4(V_1^{\rm vol}+V_2^{\rm vol})}\), \(t=4\kappa/g^2\), from the exact scalar. Its real normalized integrand is
\[
      \exp[-G_{\rm cl}(U_0,U_1;V_2)/g^2]
       \exp[-\textstyle\sum_{i,e}h_g(a_i)]\,p(U_0),
\]
with exactly the compact action of (1), and the same exact \(0\le h_g(a)\le C(1+\log(1/g))\) as in the [first-step global rate](wilson_w5_global_rate_and_cap.md). The original product Haar reference on the independent fine and intermediate links is normalized. A minimizing history exists by compactness and continuity. The upper bound by \(e^{-{\cal I}_2/g^2+C V_2^{\rm vol}}\) follows from (3). For the lower bound restrict every independent fine and intermediate link to a Haar ball of radius \(g^2\) around that history. The original finite path incidence and Lipschitz norms of its Wilson and compact pin costs give
\[
             G_{\rm cl}\le{\cal I}_2(V_2)+C g^2 V_2^{\rm vol}
\]
pointwise on the product. The entropy factor is bounded below there by \(e^{-C(1+\log(1/g)) V_2^{\rm vol}}\). The intermediate balls have Haar mass at least \(c g^6\) per independent link. Apply (5) to the fine balls and use (3). This proves a lower bound \(e^{-{\cal I}_2/g^2-C(1+\log(1/g))V_2^{\rm vol}}\) after the same exact extracted constants. In particular the full exact scalar is positive everywhere on the real terminal compact cycle, even at zero mass. Since \({\cal I}_2(\mathbf1)=0\), comparison at the same volume to the exact flat scalar gives (2). Minimizing first in \(U_0\) gives the stated exact minimization identity. The simple product-ball proof cannot be continued to negative mass by taking absolute values, since the original scalar could then have cancellations inside these neighborhoods or between sectors.
