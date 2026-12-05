# Physical massless inverse-soft window: actual moderate-scale Weyl bound by Fejér endpoint filters

This controls the **moderate** portion of the inverse-soft error in the original diffuse primitive AP-B02 comparison. The ensemble is the actual normalized massless adjoint-Majorana Pfaffian law with the full capped \(W_\beta\) on the isotropic AP \(N^4\) torus at \(\beta=4\log N\). There is no mass-lift reweighting, no free substitution for the physical vacuum, and no excision of gauge fields. The deeply soft inverse moment is not controlled.

Let \(D=D_0\) be the literal donor overlap and \(S=D^\dagger D\in[0,1]\). Write
\[
 d\nu(U)=Z_{\rm phys}^{-1}\operatorname{Pf}(CD(U))\,d\mu_g(U),\qquad
 {\cal N}_{\nu}(\eta)=N^{-4}\,\mathbb E_\nu\#\{\sigma_j(D)\le\eta\}.
\]
The trace includes all spin/color/site singular values, with multiplicity. Exact zero fields cause no division: the counting function is bounded even there, and \(P=\operatorname{Pf}(CD)=0\) in the normalized gauge law at those fields. The raw physical opposite-\(\Gamma\) two-row insertion in the diffuse comparison is separately known to vanish there by original cofactor saturation; the A09 chirality split remains in force. We use the established pressure fact
\[
 \mathbb E_\nu\|1-U_p\|^2\le C\,\frac{\log(2+\beta)}{\beta}
\]
for each actual plaquette orientation/site, including the original gauge collar and AP sign.

## Endpoint-localized bounded polynomial of degree \(O(\eta^{-1})\)

For \(s\in[0,1]\) write \(x=1-2s=\cos\theta\) and \(\sigma=\sqrt{s}=\sin(\theta/2)\). The normalized Fejér polynomial
\[
 P_M(x)=\frac1M\left[1+2\sum_{k=1}^{M-1}(1-k/M)T_k(x)\right]
       =\left[\frac{\sin(M\theta/2)}{M\sin(\theta/2)}\right]^2
\]
is nonnegative and bounded by 1, including the continuous value at \(\theta=0\). Use the cubic window \(F_M(s)=P_M(1-2s)^3\), of degree \(3(M-1)\). Then
\[
 0\le F_M(s)\le \min(1,(M\sigma)^{-6}),
 \qquad
 F_M(\sigma^2)\ge c>0\quad (0\le\sigma\le\eta)
\]
for \(M=\lfloor(4\eta)^{-1}\rfloor\) and small \(\eta\); for example \(\arcsin\sigma\le2\eta\) and \(\sin(M\arcsin\sigma)\ge\frac12 M\arcsin\sigma\) in that region. The polynomial resolves the **singular-value** scale \(\eta\) with degree \(O(\eta^{-1})\), instead of heat-kernel degree \(O(\eta^{-2})\).

On self-adjoint contractions \(X,Y\), the noncommutative Chebyshev recurrence gives the exact identity
\[
 T_n(X)-T_n(Y)
 = U_{n-1}(X)(X-Y)
   +2\sum_{k=1}^{n-1}U_{n-1-k}(X)(X-Y)T_k(Y).
\]
Since \(\|U_j(X)\|\le j+1\), its norm is bounded by \(n^2\|X-Y\|\). The normalized positive coefficients in \(P_M\) sum to one, and telescoping its third power then gives
\[
 \|F_M(S)-F_M(S')\|\le C M^2\|S-S'\|
\]
for positive contractions, without assuming commuting operators. The exact replay checks both the scalar Fejér identity \((1-x)P_M=(1-T_M)/M^2\) and the noncommutative matrix divided-difference identity on integer fixtures.

## Compare the actual normalized local trace, not the actual spectrum pointwise

Let \(D_\ell\) be the finite-hop binomial sign approximation to the literal massless donor overlap. The admitted actual gap and free gap give \(\|D-D_\ell\|\le Cq^\ell\) with some fixed \(q<1\), and \(S_\ell=D_\ell^\dagger D_\ell\) is a positive contraction on every norm-controlled gauge field (including any auxiliary patch field). Thus replacing \(S\) by \(S_\ell\) in normalized \(F_M\)-trace costs at most \(C M^2 q^\ell\). The diagonal site block of \(F_M(S_\ell)\) depends only on a box of radius \(R=O(M(\ell+1))\) around that site. For this local **polynomial** entry alone, straighten a contractible box by a coordinate tree, keep its actual links, and patch the exterior links to identity. AP line signs are unchanged; on a box that wraps a coordinate representation use its simply connected lift and the same actual flat AP reference. The patched field is only a device for estimating that already exact local polynomial entry, and no new measure or Pfaffian is associated with it.

By product telescoping over the paths filling coordinate tree-link loops, every straightened link differs from identity by at most \(CR^2\max_{\rm box}\|1-U_p\|\); these loops use at most \(CR^2\) plaquettes. The mean maximum is bounded by the square root of the sum of its second moments, and there are \(O(R^4)\) local plaquettes. Hence the expected norm difference between patched and free Hermitian Wilson kernels is at most
\[
 C R^4\sqrt{\log(2+\beta)/\beta}
\]
under the true \(\nu\), no near-flat event or independent patch hypothesis. The finite binomial sign polynomial comparison for bounded actual/free/patch kernels costs at most \(C(\ell+1)^2\) times this discrepancy by telescoping its bounded powers. We do not need a gap of the patched kernel. The \(M^2\) Fejér matrix comparison now gives, per normalized site trace,
\[
 \left|\frac1{N^4}\mathbb E_\nu \operatorname{tr}F_M(S)
       -\frac1{N^4}\operatorname{tr}F_M(S_{\rm free})\right|
 \le C\left[M^2q^\ell+M^6(\ell+1)^6\sqrt{\log(2+\beta)/\beta}\right].
\]
The site trace is gauge invariant and bounded, so one sums the local comparison over sites (actual AP translation is valid up to its usual real seam sign conjugation). At no stage is the massless gauge reweighted by a filter or a free determinant.

The free AP Fourier symbol has singular values bounded below by \(c|p|\) near the sole zero of its continuum symbol and bounded away from zero elsewhere. The AP clock omits the exact zero and gives a free normalized count \(\le C u^4\) above its smallest frequency (zero count below it). Dyadically summing \(F_M\le\min(1,(M\sigma)^{-6})\) against that count gives \(N^{-4}\operatorname{tr}F_M(S_{\rm free})\le C M^{-4}\). Therefore the **actual normalized massless Weyl upper bound** is
\[
 {\cal N}_{\nu}(\eta)\le
 C\left[\eta^4+\eta^{-2}q^\ell+
         \eta^{-6}(\ell+1)^6\sqrt{\log(2+\beta)/\beta}\right].
\]
At the actual \(4\log N\) trajectory take \(\ell=C_0\log\beta\) large enough and any fixed \(a<1/20\). The comparison boxes fit with \(R\ll N\), and uniformly for \(\eta\in[\beta^{-a},1]\), all error terms are \(O(\eta^4)\). Thus \({\cal N}_{\nu}(\eta)\le C_a\eta^4\) down to the moderate inverse-log scale \(\eta_*=\beta^{-a}\), with e.g. \(a=1/24\). This is independent of the unknown **deep** inverse spectral contribution; it is not a Weyl estimate below \(\eta_*\).

## Resolved part of the physical inverse-soft error for diffuse B02

In the actual same-vacuum inverse-soft density
\[
 \tau_\varepsilon = N^{-4}\mathbb E_\nu\operatorname{tr}
   \frac{\varepsilon^4(1-S)}{S(S+\varepsilon^2)^2},
\]
restrict first to singular values \(\sigma=\sqrt S\ge\eta_*\). On a dyadic bin with lower edge \(u\ge\eta_*\), the scalar inverse filter is bounded by \(\min(u^{-2},\varepsilon^4u^{-6})\), while the just-proved actual count yields at most \(C u^4\) normalized states there. Summation shows
\[
 \tau_\varepsilon^{\sigma\ge\eta_*}
  \le C\begin{cases}
       \varepsilon^2,&\varepsilon\ge\eta_*,\\
       \varepsilon^4\eta_*^{-2},&\varepsilon<\eta_* .
       \end{cases}
\]
This is a genuine **inverse-soft moment bound** on the moderate region, not just a count. With the existing source choice \(\varepsilon=\beta^{-1/100}\) and diffuse support \(|S_{\rm src}|\lesssim T_sL_s^3\), \(T_s,L_s\le\beta^{1/500}\), its true normalized source error \(\sqrt{|S_{\rm src}|\tau_\varepsilon^{\sigma\ge\eta_*}}\) vanishes. The previous physical signed bridge, quartic Wilson stencil and local collar errors can remain unchanged. The only inverse contribution not controlled by this packet is
\[
  N^{-4}\mathbb E_\nu \operatorname{tr}
      {\mathbf1}_{0<\sigma<\eta_*}(S^{-1}-1).
\]
Indeed the filter multiplier on that deep region lies between \((1+\eta_*^2/\varepsilon^2)^{-2}\) and 1 and approaches 1 for the displayed scales. Thus a norm-small *count* there is not a substitute for uniform inverse integrability on the same physical law. No statement about the deep tail, general full B02, or score is made.

The exact verifier replays 4,712 rational Fejér endpoint and noncommutative Chebyshev identities. The actual mean spectral and inverse-window bounds use the normalized pressure and finite-hop argument above; they are not sample statistics.
