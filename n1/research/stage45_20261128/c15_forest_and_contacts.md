# Spectral gap of the corner-rooted Wilson pin and a connected-source test

Wilson–Majorana route, first physical block at [main 1393f147][base], within C15 and the conditional-source question of [Issue 119][issue]. The proof uses the original corner-rooted, increasing-coordinate forest of the [physical fine block][block], with all 81 paths and their coefficient \(1/9\). The centered path-average in the separate [W5 bare covariance supplier][w5] has a different gap estimate. The work is by an OpenAI Codex research agent on the user's request.

We improve the all-compact mass domain of the corner-rooted inverse and calculate a quartic logarithmic source obstruction on two explicit periodic Wilson backgrounds. The new example realizes the common-tag mechanism at the level of the actual Wilson–Dirac matrix and complete source contact, with pointwise plaquette defects of order \(g\).

## 1. The exact tree lower bound

In each \(3^4\) cell, the parent of a nonroot site is obtained by subtracting one from its last nonzero coordinate. The 80 parent links form the union of the prescribed root paths. Let \(T_d\) be the corresponding \(d\)-axis tree with side three and let \(\mathscr L_d\) be its graph Laplacian, with energy \(\sum_{\langle xy\rangle}|v(x)-v(y)|^2\). In the root transport frame, each forest bond has identity transport. The actual pin is the orthogonal projection \(P_{\rm const}\) onto cell constants in that frame.

The real part of the original finite \(D_W(m)\) is the bare mass plus one half the sum of all squared covariant link differences. Retain the tree edges and drop the other nonnegative energies. This gives
\[
\operatorname{Re}(D_W(m)+aQ^\dagger Q)
 \succeq m I+\bigoplus_{\rm cells}
 \left[\tfrac12\mathscr L_4+aP_{\rm const}\right]\otimes I_{12},\qquad a>0 .
\tag{1}
\]
The thermal seam is among the dropped bonds. This lower bound holds also on the cover and on a Dirichlet restriction to any union of whole cells, by zero extension.

For the three-vertex line Laplacian \(\mathscr P\), whose eigenvalues are \(0,1,3\), use the first coordinate to split \(T_d\) into three copies of \(T_{d-1}\) joined by their roots. Then
\[
\mathscr L_d=I_3\otimes\mathscr L_{d-1}+\mathscr P\otimes E_r .
\]
For \(d=4\) the first positive eigenvalue is exactly \(\lambda_{\min}(\mathscr L_3+E_r)\). Indeed the two positive first-coordinate sectors give \(\mathscr L_3+E_r\) and \(\mathscr L_3+3E_r\), and a positive rank-one update interlaces with \(\mathscr L_3\). To check the interlacing inequality needed here, any two-dimensional space spanned by the constant vector and a first excited eigenvector contains a nonzero vector orthogonal to the root vector \(r\). Its Rayleigh quotient for \(\mathscr L_3+E_r\) is at most the first excited eigenvalue of \(\mathscr L_3\).

Exact rational elimination gives
\[
  0.019073 < \lambda_1(\mathscr L_4) < 0.019074 .
\tag{2}
\]
Indeed, for \(\mathscr L_3+E_r-sI\), eliminate leaves to the root. At each nonroot vertex the pivot is \(\deg(v)-s-\sum_{\text{children }w}p_w^{-1}\), and at the root the same formula adds one. At \(s=19073/10^6\) all 27 pivots are positive. At \(s=19074/10^6\) the first 26 pivots are positive and the root pivot is negative. The script checks these signs over the rationals.

In particular \(a=1\) gives
\[
\operatorname{Re}(D_W(m)+Q^\dagger Q)\succeq(m+19/2000)I .
\tag{3}
\]
For \(|m|\le1/200\) this yields the inverse norm \(2000/9\). On the original \(|m|\le1/2592\) domain it yields the bound \((19/2000-1/2592)^{-1}<110\). Positivity of the oriented fine Pfaffian for real \(m\) in this domain follows by increasing \(m\) to a large positive value without a zero. The physical unpinned operator is not inverted in (1)–(3).

## 2. A family of actual Wilson fields with small curvature

Use a torus with \(N\in3\mathbb N\) sites per side and assign all links identity, except the axis-zero link from \(b+(0,1,0,0)\) to \(b+(1,1,0,0)\) in each cell rooted at \(b\). There use
\[
 U_0(b+(0,1,0,0))=\exp(-i\theta\sigma_3/2).
\]
Write this field as \(U_\theta\). It changes no tree link and leaves \(Q=Q_0\) exactly. A plaquette contains at most one changed link, so every adjoint plaquette defect is at most \(2|\sin(\theta/2)|\le|\theta|\). The time seam remains antiperiodic in \(D_W\). No changed link crosses that seam.

Let \(L_\theta(m)=D_W(U_\theta,m)+Q_0^\dagger Q_0\) and let \(G_\theta=L_\theta^{-1}\). At cell \(b\) define
\[
 F_b(U,m)=\sum_{x\in b}\operatorname{tr}_{\rm spin,color}G_U(x,x).
\tag{4}
\]
It is gauge invariant and real for real \(m\), by covariance and \(\gamma_5\)-Hermiticity. On either of the fields \(U_\theta,U_0\), its value is independent of \(b\). Cell translations across the time seam are implemented with an additional site sign, constant on each affected cell. This sign preserves the pin and does not change a diagonal trace.

There is a volume-independent, holomorphic large-volume limit \(F_\infty(\theta,m)\) for the per-cell trace, locally in \(\operatorname{Re}m>-19/2000\) and real \(\theta\). To see the analytic and convergence statements, on any compact mass strip in that half-plane, let \(\gamma>0\) be the lower gap from (3). The change in \(L_\theta\) when \(\theta\) is extended into a small complex disk is \(O(|\operatorname{Im}\theta|)\) uniformly in volume by the finite supports of the edited hops. The same real-mass gap proof with the real part of \(m\), followed by this norm perturbation, gives a common inverse bound on the strip and a thin complex angular neighborhood. On the cover, apply the estimate to finite-support spinors. The same bound for the adjoint gives surjectivity. An exponential spatial conjugation costs at most \(9(e^{8s}-1)\) on the real compact backgrounds. Taking \(s\) smaller and the complex neighborhood thinner gives uniform exponentially decaying site blocks for the inverse in both geometries. The torus inverse is the signed periodization of the cover inverse, by direct multiplication by the finite-range operator. The nonzero windings in a diagonal block are \(O(e^{-cN})\), uniformly on the same smaller complex neighborhood. Cauchy's formula gives this estimate for any fixed angular derivatives on a still smaller neighborhood.

## 3. The angular coefficient is nonzero at generic small mass

For large positive \(m\) write \(L_\theta=mI+A_\theta\), where \(A_\theta\) is uniformly bounded. In the per-cell diagonal trace the first three terms of the convergent inverse series are
\[
\frac{972}{m}-\frac{\operatorname{Tr}_{\rm cell}A_\theta}{m^2}
+\frac{\operatorname{Tr}_{\rm cell}A_\theta^2}{m^3}.
\]
The first two are independent of the angle. In \(A_\theta^2\), a product of two bare hops can return to its start only by backtracking. Its spin projectors are complementary, so the trace of \(D_W(U_\theta,0)^2\) is unchanged. The pin square is also unchanged. The two mixed terms equal one another after the per-cell trace, either by finite-volume cyclicity and passage to the limit or direct summation. On the changed link, each directed spin projector has trace two, the pin block is \(I/81\), and the adjoint rotation has trace \(1+2\cos\theta\). Counting the two directions and the two mixed terms gives the exact identity
\[
 \operatorname{Tr}_{\rm cell}(A_\theta^2-A_0^2)
 =\frac{16}{81}(1-\cos\theta).
\tag{5}
\]

The global color rotation sending \(\sigma_3\) to \(-\sigma_3\) proves evenness in \(\theta\). Put \(a(m)=\tfrac12\partial_\theta^2 F_\infty(0,m)\). Equation (5) and differentiation of the convergent large-mass expansion imply \(a(m)=8/(81m^3)+O(m^{-4})\). Thus \(a\) is holomorphic and not identically zero. Its zeros on the real interval \(|m|<19/2000\) are isolated. In particular there is a positive \(m_0\) for which \(a(m)\ne0\) for every \(0<|m|<m_0\), without having to assume a particular value of \(a(0)\).

## 4. A nondecaying quartic coefficient

At fixed \(m\) with \(a(m)\ne0\), take \(\theta=g>0\) sufficiently small. Give \(U_0,U_\theta\) equal probabilities and average this two-component law over independent Haar site gauge transformations. The averaging changes neither any plaquette defect nor any of the \(F_b\). The resulting gauge-invariant law is invariant under cell translations, and each plaquette defect is at most \(g\) pointwise. At all distinct cells \(b,b'\),
\[
\operatorname{Cov}(F_b,F_{b'})
 =\tfrac14\bigl(F_b(U_\theta,m)-F_b(U_0,m)\bigr)^2 .
\tag{6}
\]
For any fixed sufficiently small \(g\) this tends, as \(N\) grows, to a strictly positive quantity of order \(g^4\).

In the fine source convention of the original block, the exponent with the retained field set to zero is \(\eta^T K(U)\eta/2\), with \(K=-G_U C^{-1}\) and \(C\) the on-site skew unitary charge matrix. Each \(F_b\) is the charge contraction \(2\sum_{x\in b}\sum_{i<j} C_{ij}K_{xi,xj}\). Form the exact logarithm of the normalized source polynomial \(\mathbb E\exp(\eta^TK(U)\eta/2)\) in the ordered exterior algebra. For four ordered source indices its degree-four coefficient is the sum over the three signed pairings of covariances of the corresponding \(K\) entries. This follows by subtracting one half the square of the degree-two part from the degree-four expectation. Contract two local indices at \(b\) and two at \(b'\) with the charge tensors in (4). The pairing within the two cells is (6). In each other pairing both \(K\) entries join the two cells. The pointwise inverse decay therefore bounds the sum of these remaining pairings by \(C'e^{-2s\,d(b,b')}\). It follows that the contracted degree-four coefficient is bounded below in absolute value by a positive constant of order \(g^4\) on cells whose separation grows. All normalization factors common to the conditional quadratic exponential cancel before taking the logarithm.

This also gives a test on a coupling-size negative mass path instead of fixed \(m\). If \(m=-c g^2\) for fixed \(c>0\), let \(r\) be the finite order of vanishing of \(a\) at zero, with \(r=0\) if it is nonzero. Take an integer \(p>r\) and set \(\theta=g^p\). The term \(a(m)\theta^2\) is of order \(g^{2r+2p}\) with nonzero coefficient and dominates the uniform angular remainder \(O(g^{4p})\). On \(g^2=K/\log N\), the winding and intercell pairing errors at separation of order \(N\) are smaller than every fixed power of \(g\). The resulting contracted coefficient again fails any spatial exponential estimate, even with an arbitrary fixed power of \(1/g\) in its prefactor.

The two-component law in this test is auxiliary. It is a law on genuine compact Wilson fields and it keeps the actual lifted quadratic source kernel. It is not the conditional Wilson law with its physical gauge action and its actual scalar fermion weight. The earlier global-tag obstruction in the [W5 continuation][w5] already gives an auxiliary mixing failure. The additional content here is the explicit SU(2) realization with all plaquette moments small, fixed forest average, and the actual quartic logarithmic source coefficient. This establishes no failure or closure of C15 for the physical conditional law. Its full covariance and higher connected estimates still require the actual local gauge-law input.

## Replay

From this directory run `python3 -I -B verify_c15_forest.py` with NumPy. Its exact graph checks certify (2) and the cell path incidence; its floating-point checks evaluate the angle coefficient on the full thermal Wilson Bloch matrices via an exact rank-four pin formula. These checks do not replace the analytic nonvanishing argument or its volume and mass scope.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[base]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1393f147044ca7e3357b55e805cbdd4beca172c6
[block]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md
[w5]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/october_route_20261125/w5_soul_step/CONTINUE.md
