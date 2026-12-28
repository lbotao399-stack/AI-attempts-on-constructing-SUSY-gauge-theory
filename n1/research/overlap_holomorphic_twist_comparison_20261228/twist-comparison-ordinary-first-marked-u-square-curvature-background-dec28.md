# Ordinary curvature-background computation of the first marked curvature-square product

December 28, 2026. New explicit ordinary continuum first-weak benchmark (pure gauge, one background variation), not an automatic physical lattice OPE/contact coefficient theorem. This matches the already independently established LLC marked correction of the undifferentiated u-square, in the declared canonical leading field/frame units. The exact actual selected weak comparison to this ordinary kernel is a separate next step.

## 1. Units, polarization and quadratic inverse

Use the native Euclidean gamma frame of the signed physical bridge and the exact free charge/current dictionary of LLC benchmark blob 37c14858fe822be588ceb002fb2cffb6d21a86d5 §§2–4. Native \(C^{-1}_{\rm dot}=-J_2\), its inverse \(C_{\rm dot}=J_2\), and \(t^\mu=\gamma_\mu C^{-1}\). The two fixed vectors in the plus undotted row are
\[
 n=t^\mu_{+\dot +}=(-i,-1,0,0),\qquad
 m=t^\mu_{+\dot -}=(0,0,i,-1).
\]
They obey \(n^2=m^2=n\cdot m=0\). The raw highest curvature is
\(f^a=n^\mu m^\nu F_{\mu\nu}^{\rm raw,a}\);
its plane coefficients are precisely (0,1,i,−i,1,0). Write \(U_{\rm raw}=\sum_a f_a^2\).

Use canonical gauge \(A_{\rm can}=A_{\rm raw}/2\), so \(F^{\rm raw}=2F_{\rm can}\) and canonical free vector propagator \(G_0(x)=1/(4\pi^2 |x|^2)\). Raw vector propagator is 4G0. The ordinary background Feynman-gauge quadratic operator on canonical fluctuations is
\[
 K_{\mu\nu}=-D^2\delta_{\mu\nu}-2g\,{\rm ad}(F_{{\rm can},\mu\nu}).
\]
Thus its linear inverse gyro contribution is \(+2g G_0\,{\rm ad}(F_{\rm can})\,G_0\). This is the same sign used and independently audited in the earlier ordinary dimension-six background calculation. Use \([B,X]^a=f^{acb}B_cX_b\), with \(f^{abc}=\epsilon^{abc}\) in this SU2 normalization. The raw fluctuation curvature expansion is
\[
 \delta f^a=(D_n a_m-D_m a_n)^a ,
\]
where \(a\) is the raw fluctuation and \(D=\partial+g\,{\rm ad}(A_{\rm can})\). Background-field gauge here is a proof-only ORDINARY perturbative evaluator, not a new definition of the lattice's gauge-invariant measure.

## 2. Why the one-background cross curvature contraction is so simple

Both fluctuation vector indices in this contraction lie in span(n,m). The orbital first-order variation of the inverse is proportional to \(\delta_{\mu\nu}\), and therefore zero after these two polarizations. The endpoint connection insertions in D_n and D_m contract over the same isotropic span with the zeroth vector propagator, hence also zero. The spin gyro term alone survives, with raw coefficient \(4\cdot2g\,F_{\rm can}=4g F_{\rm raw}\). Because \(m^\mu n^\nu F_{\mu\nu}^{\rm raw}=-f\), the direct two curl expansion gives at x,y
\[
 \langle\delta f^a(x)\delta f^b(y)\rangle_{\text{first background}}
  =4g f^{acb}
     (\partial_{x,n}\partial_{y,m}-\partial_{x,m}\partial_{y,n})
        \int_{\mathbb R^4}G_0(x-z)f_c(z)G_0(z-y)\,dz .
 \tag{1}
\]
Both minus signs from the two curl cross terms are included. A free same-highest f-f line is identically zero (including its separated derivatives). More generally same-duality contractions are contacts; the present same highest polarization kills even the invariant free contact.

Take a Fock–Schwinger jet at y=0, so radial Wilson transport of soft background fields from 0 to x is identity and their first radial Taylor derivative is covariant. Its first background curvature derivative is written \(f_c(z)=f_c(0)+z^\rho\partial_\rho f_c(0)+\dots\). In the ordinary massless local coefficient, convolution
\[
 L(x-y)=(G_0*G_0)(x-y)=-\frac{\log |x-y|^2}{16\pi^2}
\]
holds modulo smooth infrared polynomial terms. The linear moment of the convolution equals \((x+y)^\rho L(x-y)/2\), by exchanging z and x+y-z. One can first use a translation-symmetric infrared regularization of this local moment and then remove it after the derivatives. The constant background part gives zero in the alternating mixed derivative when L depends on x-y. The linear part yields exactly
\[
 \big(\partial_{x,n}\partial_{y,m}-\partial_{x,m}\partial_{y,n}\big)
   [\tfrac{x+y}{2}\cdot\partial f\,L(x-y)]
   =(\partial_m f)\,\partial_n L-(\partial_n f)\,\partial_m L .
\]
The factor 1/2 is canceled by the two opposite cross placements. Thus the first background derivative term of (1) at y=0 is
\[
 -\frac{g}{2\pi^2} f^{acb}
  \frac{(n\cdot x)\partial_m f_c-(m\cdot x)\partial_n f_c}{|x|^2}.
 \tag{2}
\]
Infrared choices changing the smooth part of the ordinary kernel do not affect the coefficient below. In particular an analytic term times the constant pair of external equal f spectators already vanishes by f^{acb} antisymmetry, and terms with an extra spectator displacement vanish as x→0 if that change is smooth. This is a local singular coefficient, not a global nonquantized homogeneous background on a torus.

## 3. Normalized spherical constant coefficient in Uraw(x)Uraw(0)

At the first positive weak degree, leaving three external gauge letters from the two quadratic curvature roots requires either one ordinary cubic gauge vertex and a cross-root tree (two internal edges), or the nonlinear field-strength endpoint completion of the cross-root line. These are exactly (1): the two internal edges are the first background propagator variation; the endpoint corrections were explicitly zero for this same highest polarization. A disconnected one-root correction belongs to the single-field source normal form, not this cross-root primitive. Ghost or spin cubic vertices cannot connect the two gauge roots with the requisite two tree edges and only three external gauge fields; a single internal-color vacuum tadpole gives zero. No quartic interaction enters at first weak order.

There are 2×2=4 choices for the contracted slots of Uraw(x)Uraw(0). The surviving background factors are \(f_a(x)f_b(0)\). A curvature derivative Taylor jet of degree j in the first background contraction has engineering singular factor of degree j−2; the two surviving curvatures contribute degree four, so to extract total weight eight across a common small sphere, its spectator Taylor degree \(\ell\) must satisfy \(j+\ell=2\).
- j=0, ell=2: constant background contraction zero by (1).
- j=2, ell=0: zero before any evaluation of the second derivative background integral, since the color factor \(f^{acb}f_a(0)f_b(0)=0\). This holds for every background derivative and position kernel.
- j=1, ell=1: use (2) and covariant \(f_a(x)=f_a(0)+x^\rho\partial_\rho f_a(0)+\cdots\).

The normalized BM sphere is the usual normalized SO4 sphere for this scalar angular extraction (as proved in the physical geometric BM note). Its second moment is exactly
\(\langle x^\rho(n\cdot x)/|x|^2\rangle=n^\rho/4\), similarly for m. Thus the dimension-eight three-curvature component is
\[
\begin{split}
 -\frac g{2\pi^2}\epsilon_{acb}f_b
   [(\partial_n f_a)(\partial_m f_c)
      -(\partial_m f_a)(\partial_n f_c)]
 &= -\frac g{\pi^2}\epsilon_{acb}
                (\partial_n f_a)(\partial_m f_c)f_b .
\end{split}\tag{3}
\]
Here the factor4 of the two roots was canceled by the angular factor1/4; exchanging a,c makes the two displayed terms equal with their signs. There is no further orientation or symmetry divisor. The ordinary product is of even bosonic fields. The common free canonical conversion is \(F^{\rm raw}_{++}=2 f^{\rm LLC}_{++}=8b\) and \(U_{\rm raw}=64u\). The compatible spin frame L,D of the pinned benchmark has \(L_+=1,\det D=1\), so it preserves the highest component and the dotted alternating derivative product (no manual sign). Dividing (3) by \(64^2\) and inserting \(f=8b\) yields
\[
 \boxed{\quad -\frac g{8\pi^2}\epsilon_{ABC}
       (\partial_{+\dot+} b_A)(\partial_{+\dot-} b_B)b_C
 =-\frac g{16\pi^2}\epsilon_{ABC}
       (\partial_{+\dot a} b_A)(\partial_+{}^{\dot a}b_B)b_C.\quad}
 \tag{4}
\]
The two forms agree by the actual dotted alternating contraction and antisymmetric color. This is the exact previously derived LLC first MARKED product correction \(m_1(u,u)\), not a raw Q1 action. It is a new ordinary four-dimensional gauge-field computation of the same finite top coefficient, independent of the holomorphic triangle prescription.

## 4. Coincident identical-root check (necessary, not sufficient, for actual source matching)

At an ordinary same-stencil local source \(U_{\rm raw}^2=f_a f_a f_b f_b\) with these undifferentiated identical highest curvatures, the first-background contracted covariance of any two identical f slots at the same root is symmetric in their color indices by bosonic interchange. A linear external adjoint gauge background in SU2 can supply only the antisymmetric invariant rank-three color tensor; derivatives do not change its color. Hence the complete linear-background same-stencil pair contraction is zero, even if one defines it by a regulated covariance rather than a point limit. The possible single nonlinear F tadpole at this order contracts \(f^{acb}\delta_{bc}\) and likewise vanishes. This verifies the absence of an extra ordinary self-contraction of this very particular coincident, undifferentiated f⁴ receiver at the one-background order. It does NOT assert that the original actual retained high-field source normalization has independently been shown equal to that ordinary same-stencil receiver, or that arbitrary lower/profile/contact counterterms vanish.

## 5. Actual remaining lattice comparison

For an actual physical first-weak result one must prove the complete original moving \(B_{q,8}\) coefficient through weak1 in this typed three-curvature component, in the actual same-reference source scheme. The previously audited maximal-tree and grade1 numerical model methods make this a relatively small list: the external coefficient has three gauge curvature jets with two derivatives, one positive ordinary occurrence and the two fixed pure quadratic roots. One must still restore all true lower field/profile recipients, actual nonlinear curvature/guard/frame terms, gauge-current covariance and actual compact inverse, and compare the declared ordinary BM spherical profile read (or rigorously controlled narrow smooth spherical approximation) with the actual physical source read. The output permitted primitive and its proper lower columns must be the actual original high marked recipients, not a freely chosen normal-order scheme. Any genuine physical finite local counterterm not covered by §4 must be measured or fixed by the actual original source prescription. Additionally u is not quantum closed; the proven physical BM associative **cohomology** product does not by itself identify its nonclosed representative with the LLC marked product. Equation (4) is an exact ordinary benchmark; it does not yet prove an actual physical weak1 product coefficient or the weak3 marked action in the adjacent minimal-assay note. No raw Q2, d2 survivor, flat NP coefficient or score claim.
