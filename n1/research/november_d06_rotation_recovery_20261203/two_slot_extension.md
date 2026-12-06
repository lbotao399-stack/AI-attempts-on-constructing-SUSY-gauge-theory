# A two-slot diagonal extension on the original signed sequence

Use any two members of the [calibrated local jet family](local_jet_sources.md) on (J1), with their internal Wick subtractions, negative bare Ward zero, and full gauge and Majorana source integration. There is a further **pair** counterterm choice. The construction below gives a rotation estimate for every compact smooth test of the two source positions, including tests through their coincidence diagonal. Power-counting-order subtraction already yields a vanishing defect. Two additional Taylor orders suffice for an \(O(a^2)\) bound. The result specifies a scheme for this pair; an independently prescribed contact normalization must be matched separately.

Let \(\sigma\) be the sum of the two engineering dimensions, counting \(3/2\) per gluino, 2 per clover and 1 per derivative. Treat homogeneous summands separately. If the total fermion degree is odd, all pair readings and their counterterms vanish. Otherwise \(\sigma\) is an integer. Work in lifted coordinates \((X,Z)=(X,Y-X)\). Write \(\widetilde F(X,Z)=F(X,X+Z)\), with spin and tensor indices understood. Fix once and for all a compact smooth radial scalar \(\theta(Z)\) equal to one on a neighborhood of zero. For \(k\ge0\) set
\[
 (\mathcal R_k F)(X,X+Z)=\widetilde F(X,Z)
  -\theta(Z)\sum_{|\alpha|\le k} \frac{Z^\alpha}{\alpha!}
       \partial_Z^\alpha\widetilde F(X,0).
 \tag{D1}
\]
Write \(\mathcal R_{-1}=I\). The common physical compact envelope includes the fixed \(\theta\)-support around every \(X\) where diagonal jets of \(F\) are nonzero. It and all its rotations fit the expanding torus chart. The complete Taylor polynomial at each order transforms tensorially under rotations, so (D1) commutes with the simultaneous physical rotation of both arguments and of all source components.

Let \(K_n(x,y)\) be the full original, physically scaled normalized pair tensor; write \(T_n(G)=a^8\sum_{x,y}K_n(x,y)\cdot G(ax,ay)\). Define the finite and continuum readings by
\[
 T^{[k]}_n(F)=T_n(\mathcal R_k F),\qquad
 T^{[k]}_\infty(F)=\int dX\,dZ\,
 K_\infty(Z)\cdot(\mathcal R_k F)(X,X+Z),
 \tag{D2}
\]
where \(K_\infty(Z)\), \(Z\ne0\), denotes the oriented massless Maxwell–Majorana Wick pair from (J1), using the source order \(X,X+Z\). For \(k=-1\) we use (D2) only when \(\sigma<4\). For \(k\ge\max(-1,\sigma-4)\) the integral is locally absolutely convergent as shown below. It coincides with the separated distribution on tests vanishing in a neighborhood of the diagonal. The finite prescription differs from the raw signed distribution by the **explicit local diagonal terms**
\[
 T_n(F)-T_n^{[k]}(F)=
 a^4\sum_{x,\,|\alpha|\le k}
 c_{\alpha,n}(x)\cdot\partial_2^\alpha F(ax,ax),\qquad
 c_{\alpha,n}(x)=a^4\sum_j K_n(x,x+j)
                  \theta(aj)(aj)^\alpha/\alpha! .
 \tag{D3}
\]
Evaluation uses the full spin, derivative and color-contracted tensors, including finite anisotropy. Their definition uses the unmodified signed measure, and (D3) is a finite moment prescription at the chosen fixed subtraction scale. The two different variables have independent lattice sums; \(j\) ranges over the lifted support of \(\theta\) relative to \(x\). This reindexing is exact on the guarded chart. The operation introduces no new gauge weight. It fixes local diagonal finite parts by choice, without establishing that the target interacting Ward identities prescribe those same parts.

## Bounds down to one lattice spacing

The following bounds tighten the separated estimates only by making their dependence on \(r=|Z|\) explicit. Constants can depend on the fixed jets and an upper radius \(H\). For \(a\le r\le H\),
\[
 \|K_n(x,x+j)-K_\infty(aj)\|\le C_H a^2 r^{-\sigma-2}
                   +O_{H,B}(a^B),\qquad
 \|\partial_Z^\nu K_\infty(Z)\|\le C_{\nu,H} r^{-\sigma-|\nu|}.
 \tag{D4}
\]
The superpolynomial term is available for any fixed \(B\). To check this uniformly when \(j\) is small, use the annular proof in [the jet comparison](local_jet_sources.md), which bounds dimensionless Fourier coefficients for all \(|j|\ge1\). A cross-contracted fermion jet pair of dimension \(d=3+h\) has massless error \(C a^2 r^{-d-2}\), and bare-mass error \(C n|m| r^{-(d-1)}\) from (M3) and the differentiated estimate. The latter is at most \(C_H a^2r^{-d-2}\) on (J1). A clover pair of dimension \(d=4+h\) has massless error \(C a^2 r^{-d-2}\). All finite-grid and bounded conditional-harmonic errors are superpolynomial for bounded physical displacements. In particular every such cross contraction has modulus at most \(C_H r^{-d}\), since \(a^2/r^2\le1\). Telescoping the finite product, whose contracted dimensions sum to \(\sigma\), proves (D4). Products with residual internal pairs acquire a superpolynomial factor; the other pairs can grow at most polynomially in \(1/a\) even at \(r=a\). The same holds for the original marked cofactor error on this calendar. The continuum derivative bound follows from the explicit homogeneous massless kernels and their spatial derivatives. Terms with identically zero continuum pair cause no problem.

At \(j=0\) one instead uses \(\|K_n(x,x)\|\le C a^{-\sigma}\), from the actual weighted comparison and bounded **dimensionless** free on-site covariances, fixed-length difference words and fixed internal counterterms. For \(k\ge0\), (D1) gives \((\mathcal R_k F)(X,X)=0\) exactly. The lattice diagonal atom need never be replaced by the singular continuum formula. When \(k=-1\) its total contribution is \(O_F(a^{4-\sigma})\) on a fixed compact \(X\)-support.

## Rates, quadrature and rotations

For all \(k\ge k_{\min}=\max(-1,\sigma-4)\) the absolute difference of (D2), the arbitrary-angle defect of \(T_n^{[k]}\), and the infinitesimal angular-path residual are bounded by \(C_F E_k(a)\), where for \(a\le1/2\)
\[
 E_k(a)=
 \begin{cases}
 a, & k=\sigma-4,\\
 a^2(1+|\log a|),& k=\sigma-3,\\
 a^2,& k\ge\sigma-2 .
 \end{cases}
 \tag{D5}
\]
The rows with \(k<-1\) are inapplicable. These are upper bounds; tensor cancellations may improve a particular component. For singular pairs with \(\sigma\ge4\), \(k=\sigma-4\) stays within the diagonal-jet order allowed by the engineering scaling degree and already suffices for covariance recovery. For \(k=\sigma-3\) or \(\sigma-2\) the faster estimate uses one or two finite oversubtractions. The associated derivatives of the delta distribution are additional, scheme-dependent higher-order contact terms.

Here is the estimate including cubature at \(Z=0\). Near zero the residual test and its derivatives of \(Z\)-order \(l\le2\) are bounded by \(C_F r^{k+1-l}\), uniformly also after two \(X\)-derivatives of the test. Use the Taylor remainder for \(l\le k+1\) and bounded smooth derivatives for larger \(l\). For \(k=-1\) the same inequalities hold as upper bounds for a smooth test, interpreting \(r^0=1\). Thus the continuum integrand has size \(O_F(r^{k+1-\sigma})\); it is integrable in four relative dimensions exactly in the guaranteed range \(k\ge\sigma-4\). Its Hessian on the punctured chart is \(O_F(r^{k-1-\sigma})\) (increase constants on compact annuli). The change \((X,Y)\mapsto(X,Z)\) is unimodular on the lattice; use the corresponding symmetric cubes in these variables. For cells at relative distance \(r\ge4a\) the linear Taylor term integrates to zero. Their cubature cost and the summed lattice-kernel error in (D4) are each bounded by
\[
 C_F a^2\left(1+\int_{a}^{1} r^{\,k+2-\sigma}\,dr\right).
\]
For example each dyadic shell \(R\le r<2R\) contains \(O((R/a)^4)\) relative lattice centers and \(O_F(a^{-4})\) center-of-mass sites. The cells with distance \(<4a\) cost \(O_F(a^{k+5-\sigma})\) for both the integral and all nonzero samples by (D4); the exact lattice atom has the treatment above. These estimates prove (D5), including the logarithm in the middle row. They bound the difference by a fixed finite test seminorm, for example \(C_{H,k}\|F\|_{C^{k+5}}\) times \(E_k(a)\) for \(k\ge-1\). They also give a uniform bound on \(|T_n^{[k]}(G)|\) by the same type of seminorm for arbitrary \(G\) in the compact envelope.

The continuum extension is Spin(4)-covariant because (D1) is equivariant, the separated pair kernel is covariant and the subtracted integral is absolutely convergent. Apply the absolute comparison to \(LF_u\), including the orbital and all internal spin actions, and differentiate only the continuum extension to get \(T_\infty^{[k]}(LF_u)=0\). This proves the stated infinitesimal residual; applying the absolute comparison to each orientation proves the endpoint estimate. Finally the uniform test-seminorm bound on \(T_n^{[k]}\) gives
\(\sup_u|T_n^{[k]}((L_a^{(q)}-L)F_u)|\le C_{F,H,k,q}a^{2q}\)
by differentiating the finite-difference Taylor remainder to that finite order. This controls the stencilized residual also for colliding tests. Translations commute with the same relative-coordinate subtraction. Simultaneous collisions of three or more distinct slots require additional compatible extensions on the partial diagonals. This proof constructs only the two-slot extension in (D2).

## Keeping the power-counting continuum extension at the improved cutoff rate

One can keep the same continuum extension as the minimal allowed \(k_0=\max(-1,\sigma-4)\), while paying the extra finite-cutoff terms needed for the \(O(a^2)\) comparison. Put \(k=\max(k_0,\sigma-2)\). For each \(k_0<|\alpha|\le k\) define the known continuum tensor
\[
 c_{\infty,\alpha}=\int dZ\,K_\infty(Z)\theta(Z)Z^\alpha/\alpha!.
\]
These are absolutely convergent because \(|\alpha|>\sigma-4\). Restore them in the finite definition:
\[
 \overline T_n(F)=T_n^{[k]}(F)+
       a^4\sum_{x,\,k_0<|\alpha|\le k}
       c_{\infty,\alpha}\cdot\partial_2^\alpha F(ax,ax).
 \tag{D6}
\]
In the continuum the analogous addition is exactly \(T^{[k_0]}_\infty(F)\) by (D1). Every restored smooth diagonal jet has lattice quadrature error \(O_F(a^2)\) (the symmetric \(X\)-cell argument alone suffices). Consequently \(\overline T_n(F)\to T^{[k_0]}_\infty(F)\) with \(O_F(a^2)\) absolute, rotation and generator bounds. The sum at each order is a spin/coordinate tensor pairing; radial \(\theta\) and the full symmetric Taylor polynomial ensure covariance of the continuum restoration. The same test-seminorm proof controls finite differences of the generator.

In (D3) the coefficients for the higher orders are now \(c_{\alpha,n}(x)-c_{\infty,\alpha}\); they vanish. To see this, apply the shell and symmetric-cell estimates directly to the relative-coordinate test \(\theta(Z)Z^\alpha/\alpha!\), with \(X\) fixed in the compact chart. Its vanishing order is \(|\alpha|\) and its diagonal atom vanishes if \(|\alpha|>0\). For \(\alpha=0,\ \sigma<4\) use the diagonal bound already given. Uniformly in \(x\), the rate is \(O(E_{|\alpha|-1}(a))\) for these convergent moments. Thus the improved finite-cutoff prescription retains the minimally subtracted continuum finite parts, and uses only vanishing higher-order cutoff contact coefficients. Their values are a specified improvement choice, not an identification with any other contact prescription.

The [exact replay](verify_two_slot.py) checks relative Taylor jets under a rational non-hypercubic rotation, (D3) on a signed finite array, and the three rates in the dyadic shell sums. The analytic estimate for the original regulator uses (D4).

## Implementation from sampled tests alone

The derivatives in (D3) and (D6) can alternatively be implemented from lattice samples, while retaining (D5) and the improved \(O(a^2)\) limit. For each \(|\alpha|\le k\), let \(\ell_s\) be the cardinal polynomial for the integer nodes \(-Q,\ldots,Q\), and replace \(\partial_2^\alpha F(ax,ax)\) by
\[
 a^{-|\alpha|}\!\!\!\sum_{s\in\{-Q,\ldots,Q\}^4}
 \left(\prod_{i=1}^4\ell_{s_i}^{(\alpha_i)}(0)\right)
               F(ax,ax+as).
\]
Take a fixed \(2Q\ge k+\sigma+3\), also \(2Q\ge k\). Multivariate Taylor expansion to order \(2Q\) and exact differentiation of interpolating polynomials show an error \(O_F(a^{2Q+1-|\alpha|})\), hence \(O_F(a^{\sigma+4})\) for every replaced jet. This is a fixed lattice stencil inside a physical \(O(a)\) collar.

Indeed (D4), the \(j=0\) bound, and shell counting give uniformly in \(x\)
\(\|c_{\alpha,n}(x)\|\le C(1+a^{4+|\alpha|-\sigma})\) if \(4+|\alpha|\ne\sigma\), and \(C(1+|\log a|)\) at equality. For \(|\alpha|>0\) the sampled diagonal atom is zero in the defining moment. The crude common bound \(O_H(a^{-\sigma})\) also follows directly for every \(\alpha\) from bounded dimensionless moments and the compact \(\theta\)-support. The finitely many replacements, with or without the restored bounded \(c_{\infty,\alpha}\), therefore change each tested reading by \(O_F(a^4)\), uniformly on a rotation orbit and on its differentiated tests. This constructs a literal sampled-test implementation of the same claimed accuracy. The one-anchor formula treats an ordered pair. If graded exchange of two slots is required in a chosen scheme, one may average it with the swapped construction including the fermion sign and swapped source labels; each orientation obeys the same estimates. That average prescribes the corresponding symmetrized continuum contact extension.
