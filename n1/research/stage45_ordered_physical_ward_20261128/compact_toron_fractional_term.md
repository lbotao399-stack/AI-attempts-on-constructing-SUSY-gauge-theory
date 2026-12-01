# A nonzero fractional radial term in the compact central toron integral

At fixed period the exact central toron action is \(2VQ(p)\), with \(p\in\mathbb R^{3\times4}\) and \(Q(p)=\sum_{\mu<\nu}|p_\mu\times p_\nu|^2\). This is the quartic action in the [compact Ward saddle analysis][log]. Let \(\mathfrak a(\tau)=\int_{S^{11}}e^{-\tau Q(\omega)}\,d\omega\) and write its leading coefficient as \(\mathfrak a(\tau)\sim \mathfrak l\tau^{-3}\). Then its radial degree-two term has the exact fractional coefficient
\[
 \int_0^\delta r^{13}\mathfrak a(t r^4)\,dr
 =\frac{\mathfrak l\delta^2}{2}t^{-3}
   -\frac{3\sqrt\pi\,\mathfrak l}{4}t^{-7/2}
   +O_\delta(t^{-4}).
 \tag{1}
\]
In particular a compact coefficient carrying this radial factor can contain \(g/\log(1/g)\) after division by the fixed-period vacuum. The result concerns this radial sector, and does not assign its coefficient to the complete projected Ward ratio.

## Exact angular density

Let \(\lambda_1,\lambda_2,\lambda_3\) be the squared singular values of a uniformly distributed \(3\)-by-\(4\) real array on the unit sphere. They sum to one, and \(Q=\sum_{i<j}\lambda_i\lambda_j\). Their density on the simplex is proportional to \(\prod_{i<j}|\lambda_i-\lambda_j|\). One elementary derivation starts with a real Gaussian array, applies row Gram–Schmidt, and writes its row Gram matrix as \(LL^T\). The three triangular diagonal powers of the row measure are \(L_{11}^3,L_{22}^2,L_{33}\), from spheres of dimensions three, two and one. The Jacobian of the Cholesky map has those same powers, so the Gram matrix has density proportional to its exponential trace weight. Diagonalizing it gives the three eigenvalue differences from the three orthogonal rotation directions. The Gaussian radius is independent of the matrix's uniform angular direction. Fixing the trace therefore yields the stated simplex density.

For ordered eigenvalues set \(u=\lambda_2+\lambda_3\) and \(v=\lambda_2-\lambda_3\). The domain is \(0\le u\le2/3\) and \(0\le v\le\min(u,2-3u)\). The eigenvalue difference product is \(v[(1-3u/2)^2-v^2/4]\), and
\[
 q=Q=u-\tfrac34u^2-\tfrac14v^2 .
\]
Changing \(v\) to \(q\) at fixed \(u\) gives, up to one common constant, the density \(2\int_{u_{\min}}^{u_{\max}}(1-4u+3u^2+q)\,du\). The lower boundary is \(2(1-\sqrt{1-3q})/3\). The upper boundary is \((1-\sqrt{1-4q})/2\) below \(q=1/4\), and \((2-\sqrt{1-3q})/3\) above it. Integrating the quadratic gives the density in the normalization
\[
 f(q)=
 \begin{cases}
 \tfrac4{27}(1-3q)^{3/2}+\tfrac23q-\tfrac4{27},
       &0\le q\le1/4,\\
 \tfrac8{27}(1-3q)^{3/2},&1/4\le q\le1/3,\\
 0,&q>1/3 .
 \end{cases}
 \tag{2}
\]
Since \(f(q)=q^2/2+O(q^3)\), its Laplace transform has leading coefficient one in front of \(\tau^{-3}\). Thus the constant converting this density to the angular area measure is exactly \(\mathfrak l\). Equation (2) also gives the needed angular remainder \(O(\tau^{-4})\).

## Exact fractional coefficient

Substitution \(\tau=t r^4\) in the radial integral gives \(t^{-7/2}\int_0^{t\delta^4}\tau^{5/2}\mathfrak a(\tau)d\tau/4\). The coefficient after removal of its \(2\mathfrak l(t\delta^4)^{1/2}\) large-\(\tau\) term is
\[
 \begin{aligned}
 c_2&=\int_0^\infty\tau^{5/2}
          [\mathfrak a(\tau)-\mathfrak l\tau^{-3}]\,d\tau\\
    &=\mathfrak l\,\Gamma(7/2)
          \int_0^\infty [f(q)-q^2/2]q^{-7/2}\,dq .
 \end{aligned}
\]
The absolute interchange is valid because \(f-q^2/2=O(q^3)\) at zero and the remaining tail has integrable power \(q^{-3/2}\). The antiderivative of the lower-interval \(f(q)q^{-7/2}\) is
\[
 -\frac8{135}(q^{-1}-3)^{5/2}
 -\frac49q^{-3/2}
 +\frac8{135}q^{-5/2}.
\]
At zero this is \(-q^{-1/2}+O(q^{1/2})\), which cancels the antiderivative contribution from the subtracted \(q^2/2\). At \(q=1/4\) it equals \(-232/135\). The upper-interval integral of \(f(q)q^{-7/2}\) is \(16/135\), by the antiderivative \(-16(q^{-1}-3)^{5/2}/135\). The combined finite integral is \(-8/5\), so \(c_2=-3\sqrt\pi\,\mathfrak l\). The upper radial tail after this constant is \(O_\delta(t^{-1/2})\) inside the scaled integral and gives (1).

## An actual fixed-period compact radial observable

This also produces an explicit nonzero fractional scale for a gauge-invariant compact scalar test. Use the fixed central Coulomb coordinates \(p,v\) in [the compact saddle analysis][log]. Take the test equal to \(|p|^2\) on a smaller central neighborhood, smoothly cut off inside each central chart by radial \(p\) and normal \(v\) cutoffs, and sum its center translates. It is invariant under the remaining global color rotations and is defined on the original compact gauge orbit by the tree gauge parametrization. Denote it by \(R_2(U)\). Let \(t=2V(4/g^2)\) and keep the original signed Pfaffian on a fixed admitted small mass interval.

Integration of the normal \(v\) coordinates gives the smooth scalar factor \(J_0(p)p_m(p,0)\). At the center it is strictly positive. Its linear part in \(p\) vanishes by global color covariance. Odd higher homogeneous terms give zero in its radial sphere integral. For a quadratic Taylor coefficient, the angular average with the weight \(e^{-\tau Q}\) is a scalar multiple of \(\mathfrak a(\tau)\), since the joint column and color orthogonal symmetries give the invariant bilinear form on the array. The remainder of degree at least four contributes a finite leading \(t^{-3}\) radial term and then \(O_N(t^{-4}\log t)\): its bounded angular jets are \(O(r^4)\), its angular coefficient remainder at \(\tau\ge1\) is \(O(r^4\tau^{-4})\), and \(r\le t^{-1/4}\) costs \(O(t^{-4})\) directly. The normal Laplace remainder and the noncentral flat part have the same error order or better. For the latter use ordinary normal Laplace on the fixed region outside the central cutoff.

After factoring the common full normal power, the actual vacuum and radial numerator therefore have the form
\[
 A\log t+B+D\,t^{-1/2}+O_N(t^{-1}\log t),\qquad
 B_2+D_2\,t^{-1/2}+O_N(t^{-1}\log t),
\]
with \(A>0\) and \(D_2<0\) by (1) applied to the positive central factor of \(R_2\). Dividing shows that after its leading rational term \(B_2/(A\log t+B)\) is removed, the observable has a nonzero leading fractional correction \(D_2\,t^{-1/2}/(A\log t)\), with a smaller order \(t^{-1/2}/(\log t)^2\) from the vacuum correction. This explicit scalar example concerns an actual compact integral. The original Ward current has several different mixed toron terms, whose summed coefficient need not equal this scalar example.

[log]: fixed_period_compact_ward_log.md
