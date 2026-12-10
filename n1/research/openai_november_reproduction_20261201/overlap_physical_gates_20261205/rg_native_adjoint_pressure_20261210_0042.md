# Native AP overlap: adjoint-color cancellation in regularized pressure

Fix the original admitted adjoint overlap, bare collar measure and literal AP spin structure at \(\beta\asymp\log N\). Write \(A=\Gamma_5D\), \(p_\lambda=\det_{\mathbb H}(A^2+\lambda)^{1/2}\) and \(\mathcal Z(\lambda)=\int p_\lambda \,d\mu_{\rm bare}\). For each fixed \(b>0\), at \(\lambda=\beta^{-b}\), the free comparison has two-sided pressure error \(O_b(V(1+\log\beta)^2/\beta)\). This is a regularized statement and does not assume a massless pressure lower bound.

The bare estimate used below follows in temporal-tree gauge by dropping all but the \(3(V-N^3)\) non-wrap temporal Wilson faces in the upper bound at \(\beta/2\). The change of spatial-link variables to these increments has Haar Jacobian one, and each retained Haar integral is \(O(\beta^{-3/2})\). Bounded collar factors contribute \(e^{CV}\). For the lower bound at \(\beta\), maximal-tree gauge leaves \(3V+1\) Haar link variables; all of them in balls of radius \(c\beta^{-1/2}\) force all plaquettes into the positive core of the collar and cost only \(e^{-CV}\) in weights. The ratio is at most \(e^{CV+O(N^3\log\beta)}\le e^{C'V}\). This argument is for the four-dimensional periodic gauge lattice with the antiperiodic seam only in the fermionic comparison.

## Stronger direct resolvent proof

Put \(e=E_W/V\). At each anchor \(x\) use its rooted local axial gauge on radius \(R\), extending arbitrarily outside and relocating the AP seam by the common spin relabel if needed. For an internal link \(\ell=x+y\) with \(r=|y|\), let \(b_{\ell,x}=d(U_\ell^{\rm ax_x},I)\). The exact width-one strip construction has \(O(1+r)\) faces at known relative locations, hence
\(V^{-1}\sum_x b_{x+y,x}^2\le C(1+r)^2 e\)
by translating those actual faces and Cauchy. Outside set \(b_{\ell,x}\le C\). This is a deterministic spatial average for the original field, not an independent local randomization.

Let \(R_{F,v}=(A_F-iv)^{-1}\) for genuine free AP Hermitian overlap, with site column \(f^\pm_{x,v}=R_{F,\pm v} e_x\) including fixed site-spin-color multiplicity. For \(0<v\le1\) these have uniform pointwise block bound \(C(1+d)^{-3}\) and \(\ell^2\) norm \(O(1)\): the free Fourier multiplier has dyadic inverse-order-one derivative bounds above \(v\), a smooth low block with multipliers \(O(v^{-1})\), and periodized AP phases. Combes–Thomas (conjugate the uniformly exponentially local free operator by an exponential distance weight) gives exterior \(\ell^2\) column tail \(C v^{-1}e^{-c vR}\). At \(v\ge1\) both bounds may be replaced by \(C v^{-1}\) times exponential localization of fixed length. All reflected/negative imaginary columns have the same estimates.

For these columns the Fourier estimate only needs \(v\ge a=\beta^{-b/2}\). For the free Wilson mass in the single-species overlap range, the free overlap symbol has one zero at \(p=0\), is first order there, and is smooth and bounded away from zero on the remaining fixed compact momentum region. On smooth annuli \(|p|\asymp\rho\), \(\rho\ge v\), differentiating the free matrix inverse gives \(O_j(\rho^{-1-j})\); the low block \(|p|\lesssim v\) has derivatives \(O_j(v^{-1-j})\). Each block consequently contributes at most \(C_M\rho^3(1+\rho |z|)^{-M}\) to the infinite-lattice column, by Fourier integration by parts, with \(\rho=v\) for the low block. The torus column is their periodization (with AP phases on images in the time coordinate). Because \(\rho N\ge aN\gg1\), the non-nearest images sum absolutely for \(M>4\) and obey the same bound with the torus distance, up to a dimension-dependent constant. Summing dyadic blocks gives \(C(1+d)^{-3}\). The normalized \(\ell^2\) bound follows by summing shells. Combes–Thomas gives the separate exponential bound used beyond radius \(R\). For a link in the near box, the ordered rooted gauge paths to its endpoints differ by a width-one strip for each later coordinate segment, with a total of \(O(1+r)\) faces; this geometry may be fixed in relative coordinates for every center.

The actual gapped-polar difference \(E_x=A_{U^{\rm ax_x}}-A_F\) has the exact link kernel bound \(C\sum_\ell b_{\ell,x}e^{-c(d(u,\ell)+d(w,\ell))}\) from gapped Wilson endpoint resolvents and finite Wilson link differences. Bounded-density convolution therefore gives
\[
 \|E_x f^\pm_{x,v}\|_2^2
 \le C\sum_\ell b_{\ell,x}^2 [w*|f^\pm_{x,v}|]^2(\ell)
 =:C\,J^\pm_x(v)
\]
with one fixed exponential \(w\) (constants absorb spin/color). For \(0<v\le1\), its spatial average is at most \(C e\log(2+R)+C v^{-2}e^{-cv R}\): within the cube use shell count \(r^3\), the averaged strip factor \(r^2 e\), and the squared free column \(r^{-6}\); outside use the free column \(\ell^2\) tail. For \(v\ge1\) it is \(C v^{-2}(e+e^{-cR})\).

**Color cancellation of the linear term.** Write \(W=W_F+F_x\) for the true finite-range Wilson kernel difference in this local gauge, and \(Q_0(t)=(W_F-it)^{-1},\,Q(t)=(W-it)^{-1}\) at the uniform Wilson gap. The sign integral with the resolvent identity gives exactly
\[
 E_x=\frac1{2\pi}\int_{\mathbb R}
 [-Q_0(t)F_x Q_0(t)+Q_0(t)F_x Q(t)F_x Q_0(t)]\,dt .
\]
The **difference** integral above is absolutely convergent; all these Wilson resolvents have uniform fixed exponential localization with factor \(O((1+|t|)^{-1})\). In the full local color trace of \(\langle f^-_{x,v},E_x f^+_{x,v}\rangle\), every factor other than \(F_x\) in the linear-in-\(F_x\) term is free and identity in color. Each Wilson link insertion therefore retains only \(\operatorname{tr}_{\rm adj}(\operatorname{Ad}U_\ell-I)=-\|\operatorname{Ad}U_\ell-I\|_{\rm HS}^2/2=O(b_{\ell,x}^2)\), exactly for a real orthogonal adjoint matrix (inverse orientation too). Its linear-in-angle color trace vanishes; no probabilistic oddness is needed. Using the Wilson resolvent convolution this term is bounded in absolute value by \(C(J^+_x+J^-_x)\), with an adjusted fixed exponential \(w\). The quadratic term has the same bound using the two localized \(F_x Q_0(t)f^\pm\) factors, \(\|Q(t)\|\lesssim(1+|t|)^{-1}\), and integrability in \(t\). This is an endpoint expansion, not an assumption a straight absolute-field interpolation has a gap.

Expand the actual Hermitian overlap resolvent once more around the free one:
\(R_U-R_F=-R_F E_x R_F+R_F E_x R_U E_x R_F\).
The local trace of the first term just received the color-quadratic bound. The remainder costs \(C(J^+_x+J^-_x)/v\) by \(\|R_U\|\le v^{-1}\). Therefore its average true signed diagonal difference is bounded by \(C (1+1/v)(e\log(2+R)+v^{-2}e^{-cvR})\) for \(v\le1\), with integrable \(C v^{-2}(e+e^{-cR})\) at \(v\ge1\). Scalar spectral calculus gives \(\delta\log(A^2+a^2)=-2\operatorname{Im}\int_a^\infty \delta R_v\,dv\), since the true difference vanishes at infinity. For \(\lambda=a^2=\beta^{-b}\) any fixed \(b>0\), choose \(R=C a^{-1}\log\beta\ll N\) with \(C\) sufficiently large to absorb the tails. The result is the fieldwise signed/absolute trace control
\[
 V^{-1}|\log p_\lambda(U)-\log p_{\lambda,F}|
 \le C_b e(1+\log\beta)^2+\beta^{-B}
\]
for arbitrary fixed large tail exponent \(B\). This is the *actual* regularized Pf trace, not an independent source approximation.

Apply the bare small-\(\beta\) secant to the upper fieldwise exponential with shift \(t=O((1+\log\beta)^2)\ll\beta\). The lower follows directly by Jensen and the same bare \({\bf E}e=O(\beta^{-1})\). Both yield
\[
 \left|\log\mathcal Z(\lambda)-\log[p_{\lambda,F}Z_{\rm bare}]\right|
 \le C_b V(1+\log\beta)^2/\beta.
\]

The bound makes the auxiliary normalization precise even if the unregularized Pfaffian vanishes on sectors of the original law. It gives no lower estimate at the physical \(m\asymp N^{-1}\) floor, no control of the remaining logarithmic spectral tail, and no score or gate change.