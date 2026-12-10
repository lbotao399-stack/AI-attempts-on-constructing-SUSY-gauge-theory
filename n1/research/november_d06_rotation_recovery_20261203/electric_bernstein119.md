# R119 supporting electric calculus: true Wilson character kernel as subordinated spherical heat, and exact coupled Casimir ratios

D06 Issue #300 / PR #303, Wilson–Majorana only, owner Renko6626, native Dot root (independent AI review requested), input 178db8a6d76e5f5fb53ecdfc56bf35755655ca13. No Codex. This is a structural fact about the **actual original** single-link Wilson electric kernel, useful for the remaining high-revisit full electric site conjugation. It is not yet a bound on that conjugation, or proof of any D06/E14 supplier.

## 1. Continuous angular parameter DtN in the actual massive ball

Use trace_dtn_kernel115.md, actual single-link character eigenvalue \(k_j(\beta)=2I_{2j+1}(\beta)/\beta\) up to common scalar, with \(j\) half-integral. For an arbitrary real \(\lambda\ge0\) put \(\nu(\lambda)=\sqrt{1+\lambda}\) and
\[
 k(\lambda,b)=2 I_{\sqrt{1+\lambda}}(b)/b,\qquad
 f_\beta(\lambda)=-\log(k(\lambda,\beta)/k(0,\beta)).
\]
For the spherical SU(2) angular Casimir \(R=j(j+1)\), \(\lambda=4R=l(l+2)\), \(l=2j\); this exactly recovers the original eigenvalues and their normalization (no altered heat approximation). On the real massive ball of radius b, consider the radial energy with prescribed outer boundary value 1:
\[
 \mathcal E_{\lambda,b}(u)=\int_0^b [|u'|^2+(1+\lambda/r^2)|u|^2]r^3 dr.
\]
Finite-energy regular solution minimizes this energy. The variational Euler equation is the original radial massive Laplacian with angular coefficient λ, and the unique positive normalized solution is
\(u_{\lambda,b}(r)=b I_{\sqrt{1+\lambda}}(r)/(r I_{\sqrt{1+\lambda}}(b))\).
At zero its power is \(r^{\sqrt{1+\lambda}-1}\) (regular; the other independent solution is excluded by the energy). Integration by parts, or the boundary quadratic form, gives
\(\mathcal E_{\lambda,b}(u_{\lambda,b})=b^3 b_\lambda(b)\), where
\(b_\lambda(b)=\partial_b\log(I_{\sqrt{1+\lambda}}(b)/b)\) is the actual DtN spectral derivative. The origin boundary term vanishes for this regular solution; at λ=0 constant regularity does so as well.

Write \(w=u-u_{0,b}\), zero outer value, and \(Q=r^{-2}\) as multiplication in \(\mathcal H_b=L^2((0,b),r^3dr)\). The λ0 Euler equation removes the cross term in the unperturbed energy \(q_0\). The zero-boundary radial Hardy inequality
\[
     \|Q^{1/2}w\|_{\mathcal H_b}^2=\int_0^b r|w|^2dr
                           \le \int_0^b r^3|w'|^2dr
\]
follows by integrating the derivative of \(r^2|w|^2\), Cauchy–Schwarz, initially smooth regular zero outer value and then completion (for the standard zero boundary radial energy closure; smooth compactly supported away from r=0 dense by the radial zero point capacity, or use the completion of the finite-energy functions with radial cutoff). In detail smooth functions at origin can be cut off on \(r<\epsilon\) with energy cost \(O(\epsilon^2)\); density of such smooth radial functions follows ordinary H¹ radial mollification with zero outer trace. Thus transformation \(\zeta=Q^{1/2}w\) maps the zero outer value form domain continuously into \(\mathcal H_b\).

Define a form on \(\mathcal H_b\) by \(a_b(\zeta)=q_0(r\zeta)\) with domain those \(\zeta\) for which \(w=r\zeta\) belongs to the zero-boundary energy domain. Hardy makes \(a_b\ge\|\zeta\|^2\), and it is closed: if ζ_n Cauchy in the form norm, w_n is Cauchy in the energy norm and converges to w there; Hardy gives convergence \(Q^{1/2}w_n\to Q^{1/2}w\), identifying ζ. It is densely defined (smooth cutoffs away from endpoints after multiplication by r are allowed). Let \(B_b\ge I\) be its positive selfadjoint Friedrichs operator. This is an auxiliary one-dimensional radial operator, not a changed physical transfer.

Let \(v_b=Q^{1/2}u_{0,b}\), with finite \(\mathcal H_b\) norm (regular at zero). Minimizing over ζ in this closed form domain gives exactly
\[
 \begin{split}
 b^3 (b_\lambda(b)-b_0(b))
 &=\inf_\zeta \left(a_b(\zeta)+\lambda\|v_b+\zeta\|^2\right)\\
 &=\lambda\|v_b\|^2-\lambda^2\langle v_b,(B_b+\lambda)^{-1}v_b\rangle\\
 &=\int_{[1,\infty)} \frac{\lambda t}{\lambda+t}\,d\mu_b(t),
 \end{split}                                                    \tag{1}
\]
where \(\mu_b\) is the finite positive spectral measure of \(v_b\) for \(B_b\). The minimizer is \(\zeta=-\lambda(B_b+\lambda)^{-1}v_b\), in the domain; λ=0 equality. No positivity of an interacting thermal Pfaffian was needed for this *actual electric* structural calculation.

## 2. Positive Lévy representation for the original normalized kernel

For every fixed λ≥0, the standard real-order I asymptotic at positive real b gives \(I_{\sqrt{1+\lambda}}(b)/I_1(b)\to1\) as \(b\to\infty\). It follows, for example, from the ordinary real integral representation for \(\nu>-1/2\), substituting \(y=b(1-t)\) in \(I_\nu(b)=(b/2)^\nu/(\sqrt{\pi}\Gamma(\nu+1/2))\int_{-1}^1 e^{bt}(1-t^2)^{\nu-1/2}dt\) and dominated convergence (ν≥1). Since ∂_b log(kλ/k0)=bλ−b0, (1) implies the finite identity
\[
    f_\beta(\lambda)=\int_\beta^\infty b^{-3}
                \left[\int \frac{\lambda t}{\lambda+t}\,d\mu_b(t)\right] db.
                                                               \tag{2}
\]
Each radial integrand is a Bernstein function of λ, with the positive Laplace difference representation
\[
    \frac{\lambda t}{\lambda+t}
           =\int_0^\infty(1-e^{-\lambda s})t^2 e^{-ts}\,ds .
\]
Measurability of the resulting measure in b follows, e.g. by rescaling \(r=b x\) to one fixed Hilbert space, where the closed form of \(B_b\) is a fixed derivative form plus the bounded multiplication \(b^2 x^2\) (with the corresponding scaling of unitary identifications); resolvents vary continuously in b, \(v_b\) varies continuously through explicit Bessel solution. Thus Tonelli gives a true positive measure \(\Lambda_\beta(ds)=\int_\beta^\infty b^{-3}\int t^2e^{-ts}d\mu_b(t) db\,ds\), and
\[
 f_\beta(\lambda)=\int_0^\infty(1-e^{-\lambda s})\,\Lambda_\beta(ds),
 \quad \int\min(1,s)\Lambda_\beta(ds)<\infty.                    \tag{3}
\]
The last bound follows from finite \(f_\beta(1)\) and comparability of \(1-e^{-s}\) to \(\min(1,s)\). This is a Lévy/Bernstein representation for the original Bessel ratio, no approximate Gaussian log character. For completeness construct the associated positive probability \(L_\beta\) on [0,∞): truncate Λ to \([\epsilon,\epsilon^{-1}]\) and take the compound Poisson law with that finite jump measure. Its Laplace transform is the exponential of minus the truncated integral in (3). These probability laws are tight since the missing tail near zero has integrable jump length and the tail >1 has finite number rate: alternatively use \(P(S>A)\le (1-e^{-1})^{-1}(1-E e^{-S/A})\le C(1-e^{-f_\beta(1/A)})\to0\), uniformly. Limit has Laplace transform \(e^{-f_\beta(\lambda)}\) and is unique by Laplace transform uniqueness. Equation (3) directly gives stochastic continuity at λ→0 by dominated convergence. Therefore the normalized actual original electric convolution on SU(2) is
\[
          K_\beta/k_0(\beta)=\int_{[0,\infty)}
                              e^{-4s R}\,d L_\beta(s),          \tag{4}
\]
exactly (integrate positive central heat semigroups and compare every Peter–Weyl eigenvalue). It is a genuine positive subordination structure of the original electric kernel, **not** a claim that the inverse or the physical transfer has a positive heat representation. No quantitative small-radial-spectrum tail in Λ or high-order site conjugation estimate is implied by (3),(4); B_b≥1 only, not order b². Precise concentration of \(v_b\) near r=b may help a future quantitative bound.

## 3. Exact coupled-spin multiplier identity

For one raw link choose a finite unitary representation \(\rho\) with max spin d (e.g. tensor product of adjoint spin-one factors). Let \(\mathcal U\) be the unitary matrix multiplier \((\mathcal U f)(g)=\rho(g)f(g)\) on the **full gauge-link space tensored with the auxiliary finite color representation**. Choose right group derivative \(D_a f(g)=\partial_t f(g e^{t T_a})|_{t=0}\) normalized for Casimir \(R=-\sum_a D_a^2\) as in R115; \(S_a=d\rho(T_a)\). Exact derivative identity
\(\mathcal U^{-1} D_a\mathcal U=D_a+S_a\). Thus \(R_\rho=-\sum_a(D_a+S_a)^2\) commutes strongly with R: on every finite Peter–Weyl spin block they are commuting Hermitian finite matrices because R is scalar there. Its spectrum on spin j coupled to any constituent of ρ is J(J+1) with |J−j|≤d by angular momentum decomposition. Consequently on finite polynomial/finite auxiliary representation core,
\[
 K^{-1}\mathcal U K
   =\mathcal U\,(k(4R_\rho,\beta)^{-1}k(4R,\beta))
   =\mathcal U\,\exp[f_\beta(4R_\rho)-f_\beta(4R)] .              \tag{5}
\]
All common spin-zero scalar factors cancel. The inverse direction is analogous. The nonmagnetic J acting on the actual Fock space and gauge function commutes with \(\mathcal U\) acting on *independent auxiliary representation labels*, so the J-dressed exact ratio problem can equivalently be formulated as a conjugation of a function of two commuting Casimirs. This is not an estimate on the J-dressed operator, and the physical color-contracted source must still be restored. For repeated adjoint visits the inverse adjoint transporter on real links is its transpose, so the same tensor representation can encode reversed occurrences via swapped contracted indices; however external contractions must preserve their norm, and (5) by itself does not prove absence of exponential tensor-dimensional costs in a path norm.

The new identity may give a different way to price repeated-edge high visit terms, avoiding uncontrolled polynomial monomial recursion. The analytic Δ–heat difference, \(e^{-4sR}-e^{-4sR_\rho}=\int_0^{4s} e^{-(4s-t)R_\rho}(R_\rho-R)e^{-tR}\,dt\), with \(R_\rho-R\) first-order plus spin Casimir, suggests use of new original real-shift and derivative forms. But estimating that difference and exponentiating in the interacting J-weighted site state remain unpaid. Never apply a positive subordination claim to the inverse; no full hard, H3, Ward or D06 closure.



Native author checks: strict Lean 4.36/mathlib lake env lean -t0 -DwarningAsError=true ElectricBernstein119.lean (absolute path) exited 0, 7 finite declarations, standard propext/Classical.choice/Quot.sound or fewer, no sorryAx. python3 -I -B verify_electric_bernstein119.py exited 0: 712 exact positive spectral variational/Bernstein finite-difference controls, 49 finite coupled SU(2) Casimir spectra, 14 actual rational real-link representation/right derivative checks. The radial continuum and Lévy representation are analytic, not mechanized by these fixtures. Independent proof review required.

## 4. Actual first two heat-time moments (weak-coupling concentration, not a hard comparison)

One can quantitatively extract the leading mean and variance of the positive law in (4). The real-order Bessel asymptotic used above for \(\nu=1\) also gives constants \(c,C>0\) with
\[
 c\, e^r(1+r)^{-3/2}\le I_1(r)/r\le C\,e^r(1+r)^{-3/2}
 \quad(r>0)
\]
by the large-r limit and the small-r power series (continuous positive ratio on the remaining compact interval). Thus for large b and r≥b/2, \(u_{0,b}(r)\le C e^{-(b-r)}\); for r<b/2 it is ≤\(C b^{3/2} e^{-(b-r)}\). Therefore \(\int_0^b r u_{0,b}^2dr=O(b)\). For fixed \(s=b-r\) the asymptotic gives \(u_{0,b}(b-s)\to e^{-s}\). Dominated convergence on the r≥b/2 part and its exponentially small complement yield
\[
 b^{-1}\|v_b\|^2_{\mathcal H_b}=b^{-1}\int r u_{0,b}^2dr
                                      \longrightarrow 1/2 .
\]
Differentiate (2) monotonically at λ=0: \(\partial_\lambda(\lambda t/(\lambda+t))|_0=1\), dominated by 1 for λ≥0. The integrable \(b^{-3}\|v_b\|^2\) bound proves
\[
       f'_\beta(0)=\int_\beta^\infty b^{-3}\|v_b\|^2 db
                                    =(1/2+o(1))/\beta.         \tag{6}
\]
For the second derivative use the stronger form order \(B_b\ge I+r^2\): the Hardy gradient gives the identity part and its positive bare mass energy is exactly \(\int r^5|\zeta|^2 dr\). Hence positive inverse order \(B_b^{-1}\le (I+r^2)^{-1}\). It follows that
\[
 \langle v_b,B_b^{-1}v_b\rangle\le
       \int_0^b \frac{r u_{0,b}(r)^2}{1+r^2}\,dr=O(b^{-1}),
\]
by the same boundary-layer estimate; the r<b/2 region has exponentially small \(O(b^5e^{-b})\) bound. Since \(-f_b''(0)\) of the spectral fraction is \(2/t\), differentiation under (2) is dominated by this integrable bound. Thus
\[
          -f_\beta''(0)=2\int_\beta^\infty b^{-3}
                   \langle v_b,B_b^{-1}v_b\rangle db=O(\beta^{-3}).  \tag{7}
\]
These derivatives of the logarithm of the Laplace transform in (4) equal the mean and variance of its heat time \(S\sim L_\beta\): moments finite follows by positive monotone differentiation of the Laplace transform at zero (or the Lévy integrals of s and s²). This is the actual normalized electric kernel, not a distribution of physical flow times in the interacting system. In particular \(\beta S\to 1/2\) in L², and the concavity from (3) gives
\[
 |f_\beta(\lambda')-f_\beta(\lambda)|\le f_\beta'(0)|\lambda'-\lambda|
 \quad(\lambda,\lambda'\ge0),
\]
a uniform actual spectral log-Lipschitz estimate at large β. Neither polynomial concentration nor the new coupled-Casimir identity estimates the **inverse** subordinate convolution in the physical J-weighted thermal norm; quantitative small-eigenvalue radial spectral weights or analytic pseudodifferential control remain real tasks.



## 5. Quantitative low radial-rate cut at a physical power, and high-rate heat law

The following sharper result concerns the **auxiliary radial spectral measure** in (1), not low j of the physical transfer. It lets us cut the rare slow-rate part of the actual electric log eigenvalues uniformly over all physical spins, with actual polynomial-N accuracy.

Use the unitary logarithmic radial coordinate \(x=\log r\), \(\phi(x)=r^2\zeta(r)\), mapping \(\mathcal H_b\) to \(L^2((-\infty,\log b),dx)\). The zero outer trace of \(w=r\zeta\) becomes \(\phi(\log b)=0\). The transformed form is
\[
       a_b=\int_{-\infty}^{\log b} (|\phi'|^2+(1+e^{2x})|\phi|^2)\,dx .
\]
Indeed \(w=r^{-1}\phi\), the gradient cost is \(\int|\phi'-\phi|^2dx\); the cross term integrates to zero on the zero-boundary H¹ closure. This also independently identifies the Hardy/form closedness in §1. Thus \(B_b=-\partial_x^2+1+e^{2x}\) with Dirichlet at \(\log b\). The vector \(v_b\) becomes \(\varphi_b(x)=r\,u_{0,b}(r)\).

Let \(S_b(t,x)=(e^{-tB_b}{\bf1})(x)\) be the heat-survival row integral of this genuine nonnegative Dirichlet semigroup (the constant can be obtained monotonically from bounded compact supported cutoffs on the left). It obeys \(0\le S_b\le1\) by the maximum principle, since the potential is nonnegative. Fix \(r_0=b/20,\ a_0=19/20,\ t_b=40/b\). On \(\log r_0\le x\le\log b\), explicit supersolutions are
\[
 w(t,r)=e^{-a(t)r},\qquad a(t)=\tanh(r_0 t),
 \qquad v(r)=e^{-a_0(r-r_0)} .
\]
Indeed, since \(\partial_x r=r\),
\[
 (\partial_t-\partial_x^2+1+r^2) w
  =[(1-a(t)^2)r(r-r_0)+a(t)r+1]w\ge0,
 \qquad
 (-\partial_x^2+1+r^2)v=[(1-a_0^2)r^2+a_0 r+1]v\ge0.
\]
The time-dependent term at t=0 equals 1; the stationary term at r=r0 equals 1. At r=b the heat-survival Dirichlet value is zero; at the artificial lower endpoint it is at most 1. Apply the elementary parabolic maximum principle on this finite interval, initially with compact support input ≤1 as above and then monotone limit. It gives \(S_b(t,r)\le w(t,r)+v(r)\) for r≥r0. At \(t=t_b\), \(\tanh 2>.95\), so
\[
    S_b(t_b,r)\le2e^{-.95(r-r_0)}\quad(r\ge r_0),
    \qquad S_b(t_b,r)\le1\quad(r<r_0).
\]
No offdiagonal derivative estimate of the heat kernel or equality of a spectral subspace to a single eigenfunction has been assumed. Positivity and symmetric kernel Cauchy–Schwarz give
\(\|e^{-tB_b}\varphi_b\|_2^2\le\int|\varphi_b(x)|^2 S_b(t,x)dx\):
pointwise \(|e^{-tB_b}\varphi_b|^2\le S_b(t,x)e^{-tB_b}|\varphi_b|^2(x)\), use \(S_b\le1\) then symmetry to integrate. With the actual Bessel estimates in §4, \(|\varphi_b|^2dx=r u_{0,b}^2 dr\le C b^3 r(1+r)^{-3}e^{-2(b-r)}dr\) for b≥1. In r≥r0 use
\[
  2(b-r)+.95(r-r_0)\ \ge\ .95(1-1/20)b=.9025b;
\]
r<r0 has \(2(b-r)>1.9 b\). Since \(\int_0^\infty r(1+r)^{-3}dr<\infty\), this proves
\(\|e^{-t_b B_b} v_b\|^2\le C b^3 e^{-.9025b}\).

For \(L_b=b^2/2000\) use the **spectral theorem for the vector**:
\[
 \mu_b([1,L_b])\le e^{2t_b L_b}\|e^{-t_b B_b}v_b\|^2
                  \le C b^3 e^{-.8625b}.                       \tag{8}
\]
If L_b<1 the left is zero. In (3) split the positive measure according to \(t\le L_b\) or \(t>L_b\) inside each radial slice. The slow-rate measure has total jump intensity
\[
 \begin{split}
 \Lambda_{\beta,\rm lo}((0,\infty))
 &=\int_\beta^\infty b^{-3}\int_{t\le b^2/2000} t\,d\mu_b(t)\,db\\
 &\le C(1+\beta)^2 e^{-.86\beta}=O(\operatorname{poly}\beta\,N^{-3.44})
                 \quad(\beta=4\log N).
 \end{split}                                                   \tag{9}
\]
All constants in the exponential are genuine from (8); e.g. integrate \(b^2 e^{-.8625b}\). The high-rate measure retains all other rates. Form \(f_{\beta,\rm lo},f_{\beta,\rm hi}\) by their positive Lévy integrals. Uniformly **every** \(\lambda\ge0\), \(0\le f_\beta(\lambda)-f_{\beta,\rm hi}(\lambda)\le\Lambda_{\beta,\rm lo}((0,\infty))\). In particular the scalar eigenvalue ratios of normalized original K to the normalized high-rate subordinate kernel \(K_{\rm hi}\) lie in \([e^{-\Lambda_{\rm lo}((0,\infty))},1]\) on *every* Peter–Weyl block, even for arbitrarily high spin. This is stronger than a small additive absolute eigenvalue error; it is only a statement about the raw scalar electric kernel. The associated heat-time laws satisfy \(L_\beta=L_{\beta,\rm hi}*L_{\beta,\rm lo}\) by multiplication of Laplace transforms, the low law is finite compound Poisson with probability of any jump ≤(9), so their (ordinary probability) total variation difference is bounded by (9).

Every retained spectral rate in the high Lévy integral is \(t>b^2/2000\ge\beta^2/2000=:T_\beta\). For \(0<z<T_\beta\), its heat-time exponential moment exists and
\[
 \log{\mathbb E}e^{z S_{\rm hi}}
 =\int (e^{zs}-1)\Lambda_{\beta,\rm hi}(ds)
 \le \frac{z}{1-z/T_\beta}\,f_\beta'(0).
\]
This follows by integrating \(t^2(e^{zs}-1)e^{-ts}\) on s≥0 (exactly \(zt/(t-z)\)), Tonelli and the positive Poisson approximation. In particular at \(z=T_\beta/2\) the upper tail \(P(S_{\rm hi}>A/\beta)\le e^{-zA/\beta+2z f'_\beta(0)}\) has arbitrarily prescribed exp(-Kβ) cost by choosing finite constant A large. This does not claim the original low-rate law lacks its rare long tail; (9) pays precisely that part.

Equations (8),(9) give a new physically small radial-rate decomposition of the ACTUAL electric log-spectrum, useful because one may try to remove slow rates at the finite midpoint polynomial conjugation stage with a uniform bounded central relative multiplier error. Even that application needs the actual R118 multi-leg weighted midpoint proof: difference of multiplier orders and J-site relative commutators have not been bounded here. It is not an inverse positive convolution, nor a bound on long-real shifts of the high-rate inverse.


Independent review notes a simpler sharpening using the positive symmetric heat kernel: \(\langle v_b,e^{-t_bB_b} v_b\rangle\le\int|\varphi_b|^2 S_b(t_b,x)dx\) by \(2|ab|\le a^2+b^2\) and symmetry. Then (8) needs only \(e^{t_b L_b}\) instead of its square-time weight; hence \(\mu_b([1,L_b])\le C b^3 e^{-.8825b}\) and the slow-rate intensity is \(O(\operatorname{poly}\beta e^{-.88\beta})=O(\operatorname{poly}\beta N^{-3.52})\). The weaker (8),(9) remain valid. The high law exponential-moment identity can be justified by uniform integrability of the truncated compound-Poisson approximants: use the already proved bound at some \(z'\in(z,T_\beta)\) and pass to their limit at z. This strengthens the physical scalar spectrum approximation only, not the site inverse-electric estimate.



## 6. A physical-rate midpoint replacement, with the original X unchanged

There is one immediate actual application of (9) to the retained finite-band polynomial problem. It does **not** purport to replace the physical measure or transfer. Let \(D_\beta\) be the central multiplier \(\exp[-f_{\beta,\rm lo}(4R)]\), so the normalized actual K on touched links factors \(K=K_{\rm hi}D\); spin-zero constants can be inserted in both K and \(K_{\rm hi}\) and cancel in conjugations. On m touched raw links \(D\) is the tensor product, \(e^{-m\epsilon_\beta}I\le D\le I,\ \epsilon_\beta=O(\operatorname{poly}\beta e^{-.88\beta})\). All objects commute raw spin blocks and k. For finite raw word coefficient a (with other coefficient b), define just the alternative local relative operator
\[
 C'_{\rm hi}= K_{\rm hi}^{-1}a K_{\rm hi} b,\quad
 P_{\rm hi}=k C'_{\rm hi} k^{-1},
 \quad P=(k^{-1}ak)(kbk^{-1}).
\]
Factor K only on the raw support of a (other factors cancel), so exact on that finite-band core,
\[
 P-P_{\rm hi}
   =(k^{-1}(a-D a D^{-1})k)(k b k^{-1}).
\]
The bounded raw difference has the **same** linkwise spin bandwidth as a (D is spin diagonal), unchanged localized support (central convolution on the same links), and sup operator norm ≤\(C m\epsilon_\beta\|a\|\) for retained m=O(β), including adjoints. It need not itself be a multiplication operator, but the R117/R118 interval Abel proof handles any bounded finite-band operator, without requiring multiplication. Apply the actual R118 combined mixed-half weighted spin MGF/shape cutoff to each path tuple with \(S=.27l+3.9M\le .60\beta\); charge a factor \(m\) to the strict exponential length slack. The true normalized midpoint thermal L² norms of the sum and its adjoint are therefore \(O(\operatorname{poly}\beta\,\epsilon_\beta)\), uniform per anchor, with unchanged exponential support shells. Norm estimates use original X and same joint spin MGF, not the approximate electric K_hi as a new Gibbs law. For invariant full contracted truncations D commutes gauge and preserves adjoint orientation.

After transverse Parseval the squared error is \(O(\operatorname{poly}\beta\,N^{-7.04})\) (far smaller than the physical lattice hard-plane window at \(W\ge c/N\)); the R118 Hermitian-component commutator method could use this surrogate **provided** its site \(J^{-1}C'_{\rm hi}J\) hard row is proved. No assertion of physical source map for the surrogate, no inverse K on the exact untruncated rational symbol. This supplies a real physical-rate option to attack **only** the high-rate electric calculus at the site, preserving the original transfer X, literal sources, contacts and compatible residual estimates.


Final native replay after §§4–6: strict Lean 4.36/mathlib exit 0, now twelve finite declarations (standard axioms only, no sorryAx). Exact Python -I -B exit 0, earlier 712+49+14 controls plus 2,331 radial supersolution/high-rate price exact checks. Independent AI review includes the sharper .88β slow-rate intensity, and the original-X finite-band midpoint substitution. No continuum theorem is mechanized by these finite checks.
