# Recovery for separated propagating cubic sources on an explicit massive weak-coupling sequence

Let \(a=1/n\), with physical lengths in one fixed unit. Use the original isotropic Wilson action, one adjoint Wilson–Majorana field, temporal AP and spatial P spin structure, Wilson parameter one, and normalized Haar link measures. Set
\[
 m=aM,\qquad M>0\ \text{fixed},\qquad N=8n^2,\quad V=N^4,\quad
 \ell=Na=8n,\qquad \beta=n^{52}.
 \tag{W1}
\]
Here \(m\) is the dimensionless additive mass in \(D=(4+m)I-K\), with the projectors and covariant shifts defined in [the finite thermal calculation](thermal_obstruction.md). This joint sequence was chosen to prove a quantitative estimate for the actual finite probability law in a regime where the limiting massive cubic propagates. It is different from the interacting massless tuning requested by D06.

For any spinors \(s,t\) of norm one, take the local color-singlet odd cubics \(B_s(x)=\prod_{c=1}^{3}(s^\dagger\chi_x^c)\) and \(\bar B_t(y)=\prod_{c=3}^{1}[(\chi_y^c)^TCt]\), in the indicated orders. Here \(\chi\) is the canonical field coupled to \(D\), denoted \(\lambda\) in the pinned Ward convention (\(\lambda=\sqrt{2\kappa}\,\chi_{\rm hop}\)). Their physical normalization is \(a^{-9/2}\) per insertion, with unit field-strength factor. For a smooth compact scalar test \(F(X,Y)\), supported in \(|X-Y|\ge r>0\) and contained in a fixed physical ball in each variable, define
\[
 W_n(F;s,t)=a^8\sum_{x,y} F(ax,ay)\, a^{-9}
       \langle B_s(x)\bar B_t(y)\rangle_{\mathrm{orig}}.
\]
Take the lattice representatives in the common lifted chart containing the support. The second convention uses the same Majorana field and a dual spinor. Polarized powers span the symmetric third spin tensor, so linear combinations also give componentwise smooth tests on this tensor and its dual.

We prove convergence to a specific separated distribution,
\[
 W_\infty(F;s,t)=
 \int d^4X\,d^4Y\,F(X,Y)\,[s^\dagger S_M(X-Y)t]^3 ,
 \tag{W2}
\]
where \(S_M\) is the continuum inverse of \(M+\gamma\cdot\partial\). The displacement convention is that an inverse kernel acts on a source at \(Y\) and is evaluated at \(X\). For \(R\in SO(4)\) with lift \(S\), write \(F_R(X,Y)=F(R^{-1}X,R^{-1}Y)\). Both (W1) tests use the same torus, Pfaffian and partition function. Uniformly over these rotations,
\[
 |W_n(F_R;Ss,St)-W_n(F;s,t)|=O_{F,M,r}(a^2),
 \tag{W3}
\]
using the free off-diagonal estimate below. No radial symmetry or factorization of \(F\) is required. In particular choose any nonnegative nonzero compact test on two disjoint balls and put \(s=t\) chiral. The scalar projection \(s^\dagger S_M(Z)s=M\Delta_M(Z)\) is strictly positive for \(Z\ne0\): the scalar Green function is \(\int_0^\infty(4\pi u)^{-2}e^{-M^2u-|Z|^2/(4u)}du\). Thus (W2) is nonzero for this separated local pair.

## 1. Original normalized probability of rough plaquettes

The projector splitting gives \(\|K\|\le4\) even across the AP seam. Therefore every singular value of every finite \(D\) belongs to \([m,8+m]\). Gamma-five Hermiticity along \((4+m)I-uK\), \(0\le u\le1\), and the onsite orientation prove that the real Pfaffian quotient \(p(U)=\operatorname{Pf}(CD(U))/\operatorname{Pf}(C_{\rm all})\) is strictly positive for \(m>0\). Its bounds are \(m^{6V}\le p(U)\le(8+m)^{6V}\). These statements concern the original Pfaffian; the positivity argument here uses \(m>0\).

Put \(\delta=n^{-20}\) and let \(E\) say all fundamental plaquette chords \(\|I-U_p\|_{\mathrm{op}}\le\delta\). There are \(P=6V\) plaquettes and \(4V\) forward links. For \(0<h\le1\), Haar gives \(\mathbb P(\|I-U\|\le h)\ge c h^3,\ c=8/(3\pi^3)\). Indeed the chord of a class angle \(\theta\) is \(2\sin(\theta/2)\le\theta\); integrate \(2\sin^2\theta/\pi\) on \([0,h]\), using \(\sin\theta\ge2\theta/\pi\). For every plaquette, \(1-\tfrac12\operatorname{Tr}U_p=\tfrac12\|I-U_p\|^2\). Thus the gauge action on \(E^c\) is at least \(\beta\delta^2/2\). As a *lower bound on the same normalization*, keep all fundamental links within chord \(h=\delta/(8\sqrt P)\) of identity. On that subset all plaquette chords are at most \(4h\), so the gauge action is at most \(8\beta Ph^2=\beta\delta^2/8\). Dividing the estimates gives
\[
 \mathbb P_{\mathrm{orig}}(E^c)\le p_n
 =\min\!\left\{1,\left(\frac{8+m}{m}\right)^{6V}
       (c h^3)^{-4V}e^{-3\beta\delta^2/8}\right\}.
 \tag{W4}
\]
At fixed \(M>0\) the logarithm of the prefactor is \(O_M(n^8\log n)\), whereas \(\beta\delta^2=n^{12}\). Explicitly take \(n\ge256\) and \(n^{-3/2}\le m\le1\), which eventually holds for every fixed \(M>0\). Then \((8+m)/m\le n^5\), \(h^{-1}<1536n^{24}\) and \((ch^3)^{-1}\le n^{109}\). The prefactor logarithm is at most \(466\cdot8^4 n^8\log n\le n^{12}/8\), since \(\log n\le n\) and \(8\cdot466\cdot8^4\le256^3\). Thus \(p_n\le e^{-n^{12}/4}\). The small-link tube bounds the denominator only; the much larger event \(E\) allows arbitrary holonomy, and all other histories enter (W4).

## 2. Interior comparison on \(E\), including thermal winding

Place the connection on the torus in coordinates \([-4n^2,4n^2)^4\). The temporal seam can be chosen at the chart boundary. For sufficiently large \(n\), every insertion point of \(F\) and every rotated copy is in \([-n^2,n^2]^4\). Use the box \(\mathcal B=[-2n^2,2n^2]^4\). Gauge-fix inside it using coordinate-ordered monotone paths from its lower corner. For a forward edge in direction \(\mu\), the path to its tail followed by this edge differs from the ordered path to its head by commuting that step across at most \(3(4n^2)\) later steps. Each interchange introduces one conjugated plaquette or inverse, still in \(\mathcal B\). Telescoping unitary products bounds each gauge-fixed fundamental edge chord by \(12n^2\delta\). The adjoint chord is at most twice the fundamental chord, by adding and subtracting \(UX\) in \(UXU^\dagger-X\) in the invariant Hilbert–Schmidt norm. Local color invariance makes the two cubic insertions independent of the two endpoint frames.

Extend these transformed interior edges to an infinite lattice by putting all other edges equal to identity. Let \(\widetilde D\) denote its Wilson matrix and \(D_{\mathrm f}\) the infinite identity-link Wilson matrix at the same \(m\). The orthogonal spin projectors in each of the four directional hopping terms give
\[
 \|\widetilde D-D_{\mathrm f}\|\le96n^2\delta,\qquad
 \|\widetilde D^{-1}-D_{\mathrm f}^{-1}\|\le96n^2\delta/m^2.
\]
Both inverses have norm at most \(1/m\) by the same Neumann estimate as on the torus. Extend the finite-box gauge change arbitrarily to torus sites outside \(\mathcal B\). For a site \(x\) in the inner box, paths of length \(j<n^2\) starting at \(x\) stay in \(\mathcal B\) and see the same hops as in the infinite extension, with no winding contributions. For \(y\) also in the inner box, the site blocks of the two \(K^j\) coincide in those orders. On both lattices the sum of all higher orders of \(D^{-1}=(4+m)^{-1}\sum_{j\ge0}(K/(4+m))^j\) has norm at most \(q^{n^2}/m\), \(q=4/(4+m)\). Therefore every within- or between-endpoint block in these frames satisfies
\[
 \|(D^{-1})_{xy}-(D_{\mathrm f}^{-1})_{xy}\|\le
 \varepsilon_n=96n^2\delta/m^2+2q^{n^2}/m .
 \tag{W5}
\]
This treats the thermal seam, all distant links and nontrivial torons without gauge-fixing them to identity. In particular \(q^{n^2}\le\exp[-Mn/(4+M/n)]\).

## 3. The physical cubic including its internal Wick contractions

At fixed links with \(m>0\) the normalized Grassmann six-point function is the Pfaffian of its contraction matrix. Multiplying a block by \(C\) or \(C^{-1}\), selecting a color, transposing rows as needed, and compressing it with the two unit spin polarizations leave each entry bounded by \(1/m\). The comparisons (W5) apply to all fifteen pairings, including the internal pairs at coincident sites. A three-factor product changes by at most \(3\varepsilon_n/m^2\); on \(E^c\) the absolute difference of the two complete Pfaffians is at most \(30/m^3\). Since (W4) is for the original law, its physical kernel consequently differs from the infinite free *lattice* cubic kernel by at most
\[
 \mathcal R_n =
 n^9\!\left(\frac{45\varepsilon_n}{m^2}+\frac{30p_n}{m^3}\right)
 =O_M(n^{-5}+n^{12}q^{n^2}+n^{12}p_n).
 \tag{W6}
\]
At identity links the propagator is color diagonal. Every same-site pair in these particular color cubics has two different colors, so all such internal contractions vanish exactly there. The surviving Wick determinant in the stated barred order is \([s^\dagger (D_{\rm f}^{-1})_{xy,\rm spin} t]^3\). At nonflat links internal pairings are included in (W6).

On the annulus containing \(X-Y\) for the support of \(F\), the infinite free off-diagonal kernel obeys \(\sup\|a^{-3}(D_{\rm f}^{-1})_{xy,\rm spin}-S_M(X-Y)\|\le C_{M,r,F}a\) by the [free off-diagonal bound](free_wilson_separated.md). Its uniform boundedness there allows cubing at the same order. Finally \(F(X,Y)[s^\dagger S_M(X-Y)t]^3\) is smooth and compactly supported away from the diagonal. The ordinary lattice quadrature error in eight physical dimensions is \(O_{F,M,r}(a)\), by integrating the first-derivative bound in each cell. In particular
\[
 |W_n(F;s,t)-W_\infty(F;s,t)|
 \le \left(a^8\sum_{x,y}|F(ax,ay)|\right)
           (\mathcal R_n+C_{M,r,F}a)+C'_{F,M,r}a .
\]
A fixed enclosing ball, separation, spin norms and derivative bounds work for the whole rotation orbit. The continuum kernel obeys \(S_M(R Z)=S S_M(Z)S^{-1}\), and the physical cubics transform with the third spin tensor and its dual. This first gives an \(O(a)\) angular estimate. For (W3) apply (W6) once per orientation and use the second-order *rotation* estimate for the infinite free lattice cubic in the [free comparison](free_wilson_separated.md). There the \(O(a)\) correction to the continuum Dirac kernel is itself Spin(4) covariant; its continuum integral cancels from the angular difference. The finite free-lattice remainder and quadrature are \(O_{F,M,r}(a^2)\), and \(\mathcal R_n=O_M(a^5)\).

The chosen bare sequence has mass \(M>0\) in physical units and a gauge stiffness sufficient for a free cubic limit. The projection and its unit normalizations specify the composite scheme in this example. General source mixing, anisotropic kinetic terms, interacting scale setting, collisions, the signed near-critical ensemble and the full common D10 hierarchy are open. The estimate extends the flat cubic benchmark by paying for arbitrary fluctuating gauge histories, local frames and the seam in a specified mass and stiffness regime. [PR 268 flat cubic benchmark](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/continuum/FLAT_CUBIC_PHYSICAL_GAP_BENCHMARK.md)


## 4. A nonzero massless free limit on the same original regulator

Keep \(N,\beta,\delta\) from (W1) and take \(M_n=n^{-1/2}\), so the dimensionless bare mass is \(m=n^{-3/2}>0\). Equations (W4)–(W6) hold verbatim at each cutoff, with
\[
  p_n\le e^{-n^{12}/4}\quad (n\ \text{sufficiently large}),\qquad
  \mathcal R_n=O(n^{-3}+n^{27/2}q^{n^2}+n^{27/2}p_n),\qquad
  q^{n^2}\le e^{-\sqrt n/(4+n^{-3/2})}.
\]
The constant in the \(O(n^{-3})\) term follows from \(n^{11}\delta/m^4=n^{-3}\). The [free bound, equation (1)](free_wilson_separated.md) has explicit mass dependence \(C_r(a/M_n+a^2)=O_r(n^{-1/2})\). To compare its continuum term to \(S_0\), differentiate the heat kernel in space and use \(1-e^{-M^2u}\le M^2u\). For \(Z\ne0\) this gives
\[
 \|S_M(Z)-S_0(Z)\|\le(M+|Z|M^2/2)\Delta_0(Z),\qquad
 \Delta_0(Z)=1/(4\pi^2|Z|^2),\quad S_0(Z)=\Gamma(Z)/(2\pi^2|Z|^4).
\]
Thus the normalized cubic pair converges to (W2) with \(S_0\), with an absolute error \(O_{F,r}(n^{-1/2})\) and an \(O_{F,r}(a^2)\) bound for its angular defect. For the latter apply (W6) and the [mass-uniform separated free comparison](free_wilson_separated.md) with \(0<M_n\le1\). One can take \(s=t\) a unit \(+1\) eigenvector of \(\gamma_1\); on a small cone around \(+e_1\), \(s^\dagger S_0(Z)s>0\). Two nonnegative separated bumps with differences in this cone have strictly positive limiting integral. Equal-chirality scalar contractions used in the massive example would miss this massless witness. This proves a nonzero propagating massless *free* odd-source pair on this one deliberately chosen sequence. It supplies neither an interacting hierarchy nor gauge-coupling or Ward-mass calibration.

## 5. Direct signed angular-generator estimate

Use the [angular generator and centered differences](angular_ward.md), with two arguments and all six spin indices. Write \(T_n\) for the actual normalized physical tensor distribution above and \(F_u\) for the full plane-rotation orbit of a smooth compact test. In particular \(\dot F_u=L F_u\) includes the spin action on both cubic source slots and their polarizations. On both (W1) and the \(M_n=n^{-1/2}\) sequence,
\[
 \sup_u|T_n(LF_u)|\le C_{M,r,H}a^2\|F\|_{C^3},\qquad
 \sup_u|T_n(L_a^{(k)}F_u)|\le
 C_{M,r,H,k}a^2\|F\|_{C^{\max(3,2k+1)}}\quad(k\ge1\ \text{fixed}).
 \tag{W7}
\]
The norms are taken componentwise in a fixed spin basis; fixed finite-dimensional changes of basis change the constants. Here \(H\) bounds the chart coordinates of the orbit, and the separation \(r\) stays positive. This estimates the actual residual in the November angular-path method on this particular sequence.

To prove it, put \(P_a(Z)=(S_M(Z)+aS_1(Z))^{\otimes3}|_{\operatorname{Sym}^3}\), where \(S_1=-\tfrac12\Delta\partial_M S_M\) is the covariant first Wilson correction in the [separated free comparison, equation (2)](free_wilson_separated.md). Let \(P_a[G]=\int\operatorname{tr}(P_a(X-Y)G(X,Y))\,dX\,dY\). The original-law comparisons (W4)–(W6) and the free kernel comparison imply, for every test \(G\) in a common compact envelope separated by at least \(r/2\),
\[
 |T_n(G)-P_a[G]|
 \le C_{M,r,H}(\mathcal R_n+a^2)\|G\|_{C^2}.
 \tag{W8}
\]
Indeed the pointwise sampled kernel error is bounded by \(C(\mathcal R_n+a^2)\) there, by cubing the free estimate and using the finite polarization basis. For the remaining quadrature integrate the Taylor formula for \(\operatorname{tr}(P_aG)\) on every symmetric cube of side \(a\) centered at a lattice point in \(\mathbb R^8\). The linear term integrates to zero, so the sum of errors is at most \(C_H a^2\|\operatorname{tr}(P_aG)\|_{C^2}\). The derivatives of the free kernels are bounded on the support and a fixed collar; extend the product by zero near the diagonal. These constants are uniform on the entire rotation orbit. For \(0<M_n\le1\), the mass-uniform estimates in the final section of the [free comparison](free_wilson_separated.md) bound the separated kernel remainder by \(C_r a^2\) and bound the spatial derivatives up to order two of \(S_{M_n}+aS_{1,M_n}\) on this collar independently of \(n\). Here \(\mathcal R_n=O(a^3)\) by §4, so (W8) pays (W7) also along the massless free limit.

Spin covariance gives \(P_a[F_u]\) independent of \(u\); differentiating this *continuum integral of the explicitly covariant comparison* gives \(P_a[LF_u]=0\). Apply (W8) directly to the test \(LF_u\) and use \(\sup_u\|LF_u\|_{C^2}\le C_H\|F\|_{C^3}\) to prove the first bound. No finite-angle inequality is differentiated. For fixed \(k\) and \(ka<r/4\), all difference-stencil tests stay in the chart and retain separation \(>r/2\). The normalized physical kernel there is uniformly bounded by (W6) and the free kernel comparison. The Taylor bound for the centered differences therefore gives
\[
 |T_n((L_a^{(k)}-L)F_u)|
 \le C_{M,r,H,k}a^{2k}\|F\|_{C^{2k+1}}.
\]
This proves the second bound and pays the actual signed residual as well as the kinematic error in the finite angular Ward estimate. The same integration argument with the simultaneous translation generator, for translations in a fixed bounded set, has zero comparator derivative because \(P_a\) depends only on \(X-Y\).

The [exact arithmetic replay](verify_weak_field.py) checks the explicit entropy threshold, the physical powers in (W6), and the noncommuting plaquette-word identity for all 768 interior forward edges in a four-dimensional box of side three lattice spacings.

The [negative-Ward-mass companion](signed_ward_root.md) uses a different stiffness regime and the previous signed all-row comparison at its own Ward mass to reach physically normalized gluino composites on expanding tori. The polynomial-stiffness argument (W4)–(W6) above has its own positive-bare-mass domain and does not import that stronger signed theorem.
