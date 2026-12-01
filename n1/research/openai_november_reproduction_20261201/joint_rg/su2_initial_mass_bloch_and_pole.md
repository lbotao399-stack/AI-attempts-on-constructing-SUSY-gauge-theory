# Exact Bloch coefficient and pole-scale obstruction for the ratio-three tagged shell

The shell is the literal #253 one at 9b1710adfe114f536021ab803ba76a927d679cf0, startup note lines 48–68, with the #157 fermion contact at dcca26f87e9dd50114da3be53f0aa06591ec14cc. It is not Calendar admission. The datum \(\lambda=S.\mathrm{kernel.penalty}\) is not assigned a number by #253. In pinned October RG/Patch.lean, KernelChoices requires exactly \(\lambda>0\) as regards this field. The three Branches clauses use frame_cut, predictor_cut and axial_factor; none depends on penalty. Thus from any witnessed ratio-three Patch/Branches one may vary \(\lambda\in(0,\infty)\), holding all other fields fixed, and still satisfy these **same startup hypotheses**. Calendar and later uniform estimates need not survive this variation.

Use Pauli coordinates in which a bond adjoint derivative is \(2 e_a\times\), and the original Gaussian quadratic form is \(\frac12\|d_f u\|^2+\frac{\lambda}{2}\|Pu\|^2\) per color. Here \(P\) is the actual derivative of the tagged predictor, i.e. it includes the anchored frame derivatives and all convolution shifts. The tagged probabilities sum to one on the common smooth branch, hence the actual normalization supplies precisely this covariance. They do not give an extra between-tag variance. The auxiliary Pfaffian factor enters the normalized law, but gives no extra leading contravariant correction to the degree-two quadratic mark at \(m=0\), as its order-zero contribution cancels and the mark has no linear color-traced jet.

## A finite matrix integral with the exact contact

Use the coarse-momentum cell matrices with \(L^4\) fine sites. Let \(d_f^0,d_f^1,d_c^0\) be the fine vertex-to-link, fine link-to-face, and coarse vertex-to-link differentials in that cell. All include the literal period phases. At \(q\ne0\), \(T_q=\ker(d_f^0)^*\) is the fine Coulomb slice, and \(E\) is any lift of the coarse vertex scalar to fine sites with its assigned value at the root. Put \(\dagger=((d_c^0)^*d_c^0)^{-1}(d_c^0)^*\), \(\Pi_T=I-d_c^0\dagger\). Gauge covariance of the actual predictor gives \(Pd_f^0=d_c^0\,\mathrm{ev}_{root}\). A fixed-volume Gaussian change of variables through the quotient by nonroot gradients is linear with constant Jacobian. In that quotient write \(u=t+d_f^0E\sigma\), \(t\in T_q\). Completing the square gives two independent variables:
\[
 t\sim H_T^{-1},\quad
 H_T=\left[(d_f^1)^*d_f^1+\lambda P^*\Pi_T P\right]_{T_q},
 \qquad
 \zeta=\sigma+\dagger Pt\sim(\lambda|\hat q|^2)^{-1}.
\]
Here the notation denotes Gaussian covariance; \(u=St+d_f^0E\zeta\), \(S=I-d_f^0E\dagger P\); \(|\hat q|^2=4\sum_\mu\sin^2(q_\mu/2)\). The split is valid before any angular averaging in momentum. No Faddeev-Popov factor depending on one of these Gaussian coordinates appears: the tree quotient uses product Haar, and the displayed second change at the identity is linear.

Here is an explicit full-contact prescription for the transverse integrand, fixing any Pauli generator \(a\) and any unit spin-color basis vector \(v\) in the constant retained field. For a cell link perturbation \(u\), set \(\psi_0=L^{-3/2}v\) at all fine sites. In the variation \(\psi_1\), the derivative of \(B^*\) cancels by \(B_0\psi_0=v\). Define the linear operator
\[
 \begin{split}
 \psi_1(u)&=-M_0(q)^{-1}\bigl[D_1(u)\psi_0+
                          B_0^*c^{-1}B_1(u)\psi_0\bigr],\\
 F_{v,a}(q)u&=\left(2^{-1/2}\left[d_f^0\psi_1(u)
           +(2e_a\times\psi_0)u\right],
                 \ c^{-1/2}\left[B_0\psi_1(u)+B_1(u)\psi_0\right]\right).
 \end{split}
\]
\(D_1(u)\) differentiates *both* Wilson hops on each marked link and \(B_1\) differentiates every oriented path in the actual #157 cell contact average. \(B=L^{-1/2}Q_L,\ c=(1-1/L)/2,\ M_0=D_W+B_0^*c^{-1}B_0\); no effective Wilson kernel is substituted. The brackets are vectors of fine links and coarse sites, respectively. This is the quadratic coefficient of the oriented Schur scalar via the exact real accretivity square, not a determinant-only proxy.

The infinite-volume coefficient in **bare** mass units is therefore
\[
 b_{\rm cond}(L,J,\lambda)=\frac1L\int_{[-\pi,\pi]^4}
   \left[\frac1{12}\sum_{v,a}
       {\rm Tr}\bigl((F_{v,a}S)H_T^{-1}(F_{v,a}S)^*\bigr)
           + \frac8{\lambda}\frac{A_L(q)}{|\hat q|^2}\right]
              \frac{d^4q}{(2\pi)^4},
 \qquad A_L(q)=\frac14\Re{\rm Tr}_{spin}D'_L(1;0)(q).
\]
The factor \(1/L\) is the inverse bare-to-retained free mass slope at zero momentum. The longitudinal term follows separately from exact gauge covariance: a pure gradient affects the retained coefficient as conjugation by the root gauge, so the free scalar against a constant \(v\) acquires \(A_L(q)\sum_a|(2e_a\times)v|^2\), without second derivatives of the gauge map since \(D'_L(1;0)(0)v=0\). The sum over Pauli colors is 8. Cross terms with the conditional transverse sector vanish by independence, and the transverse term is a trace of squares. The \(q=0\) term on any finite torus is handled in the original rooted variables; it has no longitudinal root-gradient mode. All terms together are the periodic-cell trace of uniformly elliptic rooted finite-stencil covariance against the exponentially local original mark. It is smooth in the original forest representation, so periodic Riemann sums converge; the split for \(q\ne0\) may look singular but has bounded sum by its exact equality to that rooted formula. The Gaussian correction for the physical AP probes converges to this same integral by the separately checked lifted-moment comparison. In conjunction with the normalized weak-coupling mark comparison this yields \(-\beta m_{\rm cond}\to b_{\rm cond}\) at \(\beta=4\log(Ln)\) with fixed geometry.

## An explicit threshold comparison with no invented numerical penalty

For any elastic response \(\psi\) with Bloch phase \(q\), the fine half-Laplacian contributes at least \(t\|\psi\|^2\), \(t=|\hat q|^2/(2L^2)\) from \(\sin(x/L)\ge\sin(x)/L\) on the relevant arcs. \(\|B_0\|^2=1/L\) because the \(Q_L\) rows have unit norm and disjoint support. Minimizing that lower quadratic plus \(c^{-1}\|v-B_0\psi\|^2\) yields
\[
 \frac{A_L(q)}{|\hat q|^2}\ \ge\ \frac{1}{2L+c|\hat q|^2}
     \ \ge\ \frac{1}{2L+16c}.
\]
Use this in the longitudinal part; at \(L=3,c=1/3\) it gives the exact certified inequality
\[
 b_{\rm cond}(3,J,\lambda)\ \ge\ \frac{4}{17\lambda}.
\]
The independent #53 threshold (Eq. (1), pin e06f7e5fc21501a25af30fe8ba3a90ac63f25271) is \(b_{\rm pole}=8\int[(2W)^{-1}+2/D]\), with normalized Brillouin measure, \(W=\sum(1-\cos k_i)\), \(D=W^2+\sum\sin^2 k_i\). \(D\ge2W\), and \(W\ge2|k|^2/\pi^2\). Enclosing the cube in the four-ball of radius \(2\pi\) gives \(b_{\rm pole}\le3\pi^2/2<15\). Thus for every ratio-three StepData of the same Branches family with \(0<\lambda\le4/255\), **the true conditional coefficient exceeds the #53 physical pole threshold**. This refutes universal subpole inclusion of this conditional tuning; it proves neither crossing at some larger \(\lambda\) nor side-of-pole for an unspecified fixed numerical penalty.

A gauge-independent wave rescaling cancels from the relevant coordinate \(A/W\), and its Berezin scalar cannot remove the longitudinal term. Even a \(\beta\)-dependent scalar only rescales the full Polyakov-independent two-leg coefficient and the wave together. Removing this term by changing the coarse external probe using the field-dependent root gauge would change the retained-coordinate observable; if done only as an internal covariant change of variables, the original source insertions must pull back as well, including their gauge factors. No physical Ward mass, full signed source, or #53 count is changed by an exact coordinate change.

### Certified numerical margin

The accompanying `verify_b_pole_brillouin.py` gives \(2.361<b_{\rm pole}<2.935\) using exact rational enclosures, rather than mesh convergence as evidence. In one positive octant both \(W=\sum y_i\) and \(D=2W+2\sum_{i<j}y_i y_j\), \(y_i=1-\cos k_i\), are coordinatewise increasing. Lower and upper corners of a \(24^4\) grid thus give upper and lower Riemann sums, respectively. The sole singular corner cube is upper bounded by the original \(W\) radial bound in a ball of radius \(2\pi/24\); its normalized contribution is at most \(3\pi^2/(2\cdot 24^2)\). Every cosine and term is enclosed by outward fixed-point rounding of exact Taylor/Machin rationals. Together with the exact shell bound this gives the improved threshold:
\[
 0<\lambda\le 2/25
 \quad\Longrightarrow\quad
 b_{\rm cond}(3,J,\lambda)\ge 50/17>2.935>b_{\rm pole}.
\]
No evaluated numerical transverse trace or conclusion on the other side of the threshold is needed for this obstruction.
