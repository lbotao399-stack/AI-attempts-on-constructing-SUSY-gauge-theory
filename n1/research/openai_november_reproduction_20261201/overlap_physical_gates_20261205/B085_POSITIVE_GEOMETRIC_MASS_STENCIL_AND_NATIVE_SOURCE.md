# A bounded-condition dyadic mass stencil and physical source factorization

The original same-shell mark is \(\mu(B)=Z_0^{-1}\int_{\mathcal E}p_W\,\operatorname{Tr}[W_-1_B(A)]\,d\mu_g\), \(A=D^\dagger D\), with the full fine sink and original anchored source. Neither the reference Pfaffian nor this measure may vary with a probe mass. Write \(u=m^2/(1-m^2)>0\), \(P_j(A)=2^j u/(A+2^j u)\), and \(F_v=(1-A)v/(A+v)\). In the physical source convention \(F_v=[m/(1-m)](\Re D_m^{-1}-I)\) for \(m^2=v/(1+v)\). Use the exact contact subtraction, not the bare inverse alone.

For \(k\ge1\), put \(G_{k,u}=(1-A)\prod_{j=0}^{k-1}P_j(A)\). The first difference is the exact positive block
\[
 \Delta_{k,u}=G_{k,u}-G_{k,u/2}
  =(1-A)\Bigl[\prod_{j=0}^{k-2}P_j(A)\Bigr]\,
   \frac{(2^{k-1}-1/2)u A}{(A+u/2)(A+2^{k-1}u)} .
\]
The product is empty at \(k=1\). It kills the exact kernel and the endpoint \(A=1\). At \(r=\sigma^2>0\) the multiplier is comparable, with constants only depending on \(k\), to \((1-r)(r/u)(1+r/u)^{-k-1}\). Thus it measures the genuinely occupied band \(r\sim u\), has \(O((u/r)^k)\) upper tail, and its very deep region behaves explicitly as \(O(r/u)\).

**Exact native source factorization.** Put \(S=(D^\dagger-D)/2\), so \(S^\dagger S=A(1-A)\) and \(S\) commutes with \(A\). Denote by \(O_m=(D_m^{-1}-D_m^{-\dagger})/[2(1-m)]\) the actual opposite-chiral propagator. Let \(m_-,m_+\) be the true positive probe masses for \(v=u/2,2^{k-1}u\). With \(B_{k-1}=\prod_{j=0}^{k-2}P_j(A)\),
\[
 \Delta_{k,u}=(2^{k-1}-1/2)u(1-m_-^2)(1-m_+^2)
                     B_{k-1}O_{m_-}^\dagger O_{m_+}.
\]
Every factor refers to the original field. Thus the high-tail cancellation retains the genuine opposite-chiral two-probe pairing with an explicit positive common spectral filter, while the auxiliary even contacts drop only in these opposite-chiral blocks by the established source identity. Do not replace the full fine sink by an unverified coarse projector. This is a same-field estimating identity, not a single-species Grassmann four-point function or an integrated pressure with a changed sea.

**Short stencil and error.** Write \(\Delta_{k,u}=\sum_{j=-1}^{k-1}(a_j-a_{j+1})F_{2^j u}\), with \(a_{-1}=a_k=0\) and
\[
 a_j=\prod_{\ell\ne j}\frac{2^\ell}{2^\ell-2^j}
  =\frac{(-1)^j2^{-j(j+1)/2}}
   {\prod_{\ell=1}^{j}(1-2^{-\ell})\prod_{\ell=1}^{k-1-j}(1-2^{-\ell})},\quad 0\le j<k.
\]
The formula is ordinary partial fractions for \(G_{k,u}\), followed by differencing. These coefficients have uniformly bounded total variation in \(k\): the two products are each bounded below by the strictly positive infinite product \(\prod_{\ell\ge1}(1-2^{-\ell})\), and the numerator is summable in \(j\). In particular \(k=3\) uses \((-8,14,-7,1)/3\) and total variation 10. For interval-enclosed input readings the absolute uncertainty is at most \(\sum_{j=-1}^{k-1}|a_j-a_{j+1}|\epsilon_j\); geometric cancellation does not upgrade absolute input precision. The physical amplitudes also span a growing mass interval if \(k\) is allowed to grow: use \(k\) fixed, or verify the actual valid probe range.

**What a Weyl-scale band would prove.** On the unchanged marked measure, \(\mu(0<r\le u)=O(u^\gamma)\) for every relevant small scale implies \(\mu(\Delta_{k,u})=O(u^\gamma)\) if \(0<\gamma<k\), by dyadic upper bounds and finite total actual marked mass. Conversely sum the exact nonnegative dyadic bands and keep \(G_{k,u\,2^{-L}}-P_{\ker A}\) as the genuine last-scale remainder at finite depth. The infinite sum controls occupancy because \(G_{k,u}\) is uniformly bounded below for \(0<r\le u\le1/2\). At \(k=3\), \(\gamma=2\) is the four-dimensional \(O(\sigma^4)\) occupancy target. A generic screened bound on the unweighted endpoint probe norm alone only returns \(O(u)\) after the factor \(u\); reaching \(O(u^2)\) requires an actual estimate in the extra spectral weight or its true same-anchor measurements. A physical theorem or score is not inferred from filter algebra.

An independent exact rational replay ran 8,434 assertions over orders \(k=1,\ldots,9\), including the explicit four-mass stencil, positivity, coefficient norm control and exact finite remainder.