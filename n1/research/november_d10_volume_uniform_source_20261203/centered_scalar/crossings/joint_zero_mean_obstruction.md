# Compact mass sources with zero temporal and spatial means in the same witness

On the original signed AP Wilson–Majorana lattice, take $3\mid N$, $N\ge36$, $-1/2592\le m<0$, $\beta>0$, $a=\ell/N$, $x=1+m$. Let the real profiles $f_{ly}=a b(al)\varphi(ay)$ and $g_{ly}=a c(al)\varphi(ay)$ have disjoint physical temporal supports and nonzero sampled $b,c$. Suppose that, for some spatial coordinate, the sampled marginal of $\varphi$ on the planes perpendicular to that coordinate is not identically zero. Label this coordinate $z=x_3$ and put $\Phi_z=N^{-2}\sum_{y_1,y_2}\varphi(ay_1,ay_2,az)$. Then both conclusions of `separated_scalar_absolute_obstruction.md` hold. The conditional log Hessian has infinite first absolute moment under the absolute sea. The complete globally centered Berezin estimator has finite first and infinite second absolute moments under that law. Both divergences occur on either sign of the Pfaffian at the same finite cutoff. There is **no** nonzero-mean requirement in time or in space. For example, take two disjoint temporal differences of smooth bumps and a compact profile odd in $z$, multiplied by nonnegative bumps in $y_1,y_2$. Profiles with every coordinate-plane marginal identically zero remain outside this witness.

## A two-dimensional charged Wilson block on the original periodic/AP torus

Use the homogeneous isolated kernel at $1-\cos\theta=-m$ from the pinned source, with its original thermal rotation $R_z(\phi_0)$ and its original two-layer spatial-3 split $R_z(+\eta),R_z(-\eta)$ at physical times $0,1$. Vary the **common** spatial-1 and spatial-2 link angle to $\theta_{lz}$ at each physical time $l$ and spatial coordinate $z$, keeping it independent of $y_1,y_2$. Parameterize these angles by

$$m+1-\cos\theta_{lz}=h+w_{lz}.$$

At fixed negative $m$, all sufficiently small real $h,w$ are obtained by actual real SU(2) links. On the same spatially constant $y_1,y_2$ spin-color planes the two transverse skew Dirac terms cancel for each such angle separately. Their Wilson terms add the scalar $1-\cos\theta_{lz}$. The other two Dirac matrices preserve the locked spin plane. The two opposite charged sectors are invariant, and so is their orthogonal complement by $\gamma_5$ hermiticity. The complement to the two complete charge blocks stays invertible for small $(h,w,\eta)$ by the homogeneous isolation. [Pinned spin-color cancellation, isolation and real splitting](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L7-L58)

Within one charged section, extract the original temporal phase $e^{-i\phi_0l}$ as in the source. The physical AP boundary condition and its charged rotation cancel **within this sector**, making the residual two-dimensional spinor periodic in $l$ and in $z$. At $\eta=0$ its operator is exactly

$$D_2(h,w,0)=W_{lz}+\gamma_0\nabla_l+\gamma_3\nabla_z+h+w_{lz},$$

with ordinary two-axis Wilson half-Laplacian $W_{lz}$ and central differences $\nabla$. Choose real symmetric anticommuting $2\times2$ matrices $\gamma_0,\gamma_3$. With the real skew matrix $J=\gamma_0\gamma_3$, $JD_2(h,w,0)$ is real skew. Its determinant is the square of its real Pfaffian. At nonzero $\eta$, keep the actual two spatial-3 Abelian phase hops. The charge-block determinant is still real for all real $(h,w,\eta)$ by $\gamma_5$ hermiticity on the reducing charge-spin subspace. The opposite-charge determinant is its complex conjugate. The full original Pfaffian along this family is therefore $\det D_2$ times a nonvanishing real analytic factor, with its orientation fixed by the original Berezin measure.

## Scalar potential root and strictly positive second derivative

At $h=w=\eta=0$ the residual $D_2$ has two constant spin zero modes. Eliminate all nonconstant $l,z$ Fourier modes in the skew matrix $JD_2$ at $\eta=0$. The resulting real $2\times2$ skew matrix is a scalar times $J$. Its scalar has first derivatives one in $h$ and the ordinary site mean in $w$. Thus the reduced real Pfaffian has a simple root $h=h_0(w)$, real analytic near the origin. Normalize Fourier coefficients by $N^{-2}$; put $W(k)=\sum_{\mu=0,3}(1-\cos k_\mu)$. Expanding the two-spin Schur complement to second order gives

$$h_0(w)=-\widehat w(0)+\sum_{k\ne0}|\widehat w(k)|^2
 \frac{W(k)}{W(k)^2+\sin^2 k_0+\sin^2 k_3}+O(\|w\|^3).$$

Indeed the second-order term in the Schur scalar has the negative of the displayed quadratic form, since on the nonzero modes the free inverse has numerator $W(k)I-i\gamma\cdot\sin k$. The odd Clifford terms cancel between $k$ and $-k$ for real $w$. The uniform $h$ has no off-diagonal compression. These are Taylor expansions at fixed finite $N$.

The mass directions in these two coordinates are $F_{lz}=x a b(al)\Phi_z$ and $G_{lz}=x a c(al)\Phi_z$. For **any** nonzero real $F$, the analytic function $\partial_F h_0(w)$ is not identically zero. A nonzero mean gives this at $w=0$; if its mean vanishes, its derivative in $w=F$ at zero is twice the strictly positive displayed quadratic form, since $W(k)>0$ on all nonzero momenta. The same holds for $G$. The product $\partial_F h_0\partial_G h_0$ is therefore nonzero on a nonempty open set arbitrarily close to the origin.

At the unsplit configuration $(h_0(w),w,0)$, the original Pfaffian and its first mass derivatives vanish. Its quadratic variation for $F,G$ has mixed coefficient $2K\partial_F h_0\partial_G h_0$, $K\ne0$, because the original two-charge Pfaffian is a unit times the square of this scalar-root function. The same mixed coefficient is obtained for the original nonconstant $y_1,y_2$ profiles. Both right and left zero spaces are constant in $y_1,y_2$, hence their first-order mass maps only see the plane averages. Equivalently, eliminating the invertible skew complement of the four-dimensional original kernel shows that its quadratic Pfaffian coefficient depends only on the two restricted linear source marks. This argument does not assume that the physical source of nonzero transverse momentum preserves either charge block at nonzero source strength. In particular the complete globally centered numerator $n=p_{fg}-c_f p_g-c_g p_f+c_fc_g p$ is nonzero at some unsplit double zeros for any constants $c_f,c_g$ fixed by the actual gauge integration.

## Real simple zeros for the two sources and the full numerator

The finite charge block is $hI+D_2(0,w,\eta)$. The two eigenvalues of $-D_2(0,w,\eta)$ near zero form an analytic spectral cluster with real characteristic factor

$$H(h,w,\eta)=(h-A(w,\eta))^2-B(w,\eta).$$

For example, use a small contour about zero disjoint from all other eigenvalues at the origin and take the trace and trace-square of the matrix on its Riesz projection to obtain the symmetric polynomial coefficients. Gamma-five hermiticity makes the coefficients real on the real parameter family. All remaining factors in the full Pfaffian are nonzero nearby. At $\eta=0$ the real-skew argument gives $A(w,0)=h_0(w)$ and $B(w,0)=0$. At $w=0$ there are two distinct simple real roots at every sufficiently small nonzero $\eta$ by the pinned original split. Hence $B>0$ is a nonempty real open set arbitrarily close to the origin. Its two roots $h_\pm=A\pm\sqrt{B}$ are regular gauge zeros: varying $h$ varies actual spatial link angles and $\partial_h H=\pm 2\sqrt B\ne0$.

At a simple zero, $y_1,y_2$-translation makes the true first mass derivatives equal to the plane-averaged derivatives there. For these averaged mass changes, varying the underlying potential $w$ in the directions $F,G$ has exactly the same effect in the reducing block. Any complementary-unit derivative is multiplied by $H=0$. The product of the two root values of $\partial_F H$ is

$$R_F=B_F^2-4B A_F^2,$$

and similarly for $R_G$. If $B=\eta^L B_L(w)+O(\eta^{L+1})$ is its first nonidentically zero coefficient, then the coefficient of $\eta^L$ in $R_F$ is $-4 B_L(w)(\partial_F h_0(w))^2$. This analytic function is not identically zero; $L\ge1$ puts $B_F^2$ at higher order. Likewise $R_G$ is not identically zero. Thus both derivatives are nonzero at **both** simple roots on an open dense subset of $B>0$.

The actual full numerator $n(h,w,\eta)$ is real analytic in the gauge parameters. It includes all source contacts, and for disjoint temporal marks the equal-time excess and coordinate contact vanish. The symmetrized value of $n$ at the two roots has analytic continuation to all sufficiently small $w,\eta$, since the series

$$S_n(w,\eta)=\sum_{j\ge0}\frac{\partial_h^{2j}n(A,w,\eta)}{(2j)!}\,B^j$$

converges on a smaller neighborhood. At $\eta=0$ it equals $n(h_0(w),w,0)$, which was nonzero for some arbitrarily small $w$. Therefore $S_nR_FR_G$ is not identically zero. Select a point in the open $B>0$ region where this analytic product is nonzero. Both simple roots have $p_f,p_g\ne0$ and at least one also has $n\ne0$. The regular-box argument in the companion note now applies at this same root to the actual compact temporally separated tests. In particular, imposing both zero temporal mean and zero spatial mean does not restore the missing absolute first or second moments for this source class. The signed integrated covariance still uses its single physical normalization and its spectral upper estimate remains open.

## Replay and review

Run `python3 -I -B check_joint_crossing.py`. On a periodic $4\times3$ reduced lattice, the direct real 24-dimensional Wilson stencil obeys exact $J$-skew symmetry and has two constant zero modes. For two disjoint source profiles with both coordinate means zero, rational Schur inversion equals the independent Fourier evaluation $\partial_F^2h_0=\partial_G^2h_0=121/624$. The mixed derivatives in $w=F+2G$ are respectively $103/624$ and $233/624$. The two-root $R_F$ identity is also checked symbolically. The small reduced lattice tests the algebra; the compatible original-lattice existence result uses the pinned homogeneous-isolation and simple-split inputs and the analytic argument above. The separately tasked OpenAI Codex reviewer `/root/review` checked the real two-spin block, the skew Schur scalar, the analytic two-root argument and the distinct uses of averaging at simple and double zeros. The checker SHA-256 is `257f9a8ee1fb62cb7605c5a54b8d1176306e7bbb77350ff072ed28fde676126e`.
