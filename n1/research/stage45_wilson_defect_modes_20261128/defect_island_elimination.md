# Low-rank defect elimination in the unblocked Wilson source measure

This is an exact finite-lattice reduction for the original periodic gauge links and antiperiodic Wilson–Majorana operator. It uses the local kinetic form from the [compact sign test][kinetic]. It retains low-gap box failures as explicit fermion modes and does not require every original box to pass a scalar spectral gap. The actual probabilities of the resulting tests remain open.

Write \(D_t=W-t+A\), \(t\ge0\), and \(A^\dagger=-A\), with the original charge transposition \(D_t^TC=CD_t\) and \(\gamma_5\)-Hermiticity. The original oriented Pfaffian is \(p(U)\) and its canonical radius-two coefficient envelope is \(M(U)=\max_I2^{-|I|}|p_I(U)|\). The gauge law used in the last section is the original full compact envelope law \(\nu_M=Z_M^{-1}M e^{-\beta S_W}dU\).

## Exact localized lift on the low box subspaces

Fix \(\mu,\kappa>0\), \(0<\delta<1/2\), and a real partition \(\sum_j\chi_j^2=1\) as in the compact sign test, with nearest-neighbor variation \(O(L^{-1})\) and one-site margin inside its Dirichlet boxes. Let
\[
 e_L=C L^{-2}(1+(\delta\mu)^{-1}),\quad
 \theta=t+\kappa+e_L,\quad c=(1+\theta/\mu)^{-1},
 \quad \mu_+=\mu+C_0/(\delta L^2).
\]
The constants are the common ones in the local inverse localization proof. Define
\[
  J_{\mu,c}=W+cA^\dagger(W+\mu)^{-1}A,\qquad
  J_j^{\rm loc}=W_j+\frac{c(1-\delta)}{1+\delta}
                       A_j^\dagger(W_j+\mu_+)^{-1}A_j,
\]
where \(W_j,A_j\) denote the full-spin Dirichlet matrices inside the original box. Multiplying the kinetic part of the local proof by \(c\le1\) keeps its errors bounded by \(e_L\). Thus it proves the stronger form inequality
\[
 J_{\mu,c}\succeq \sum_j\chi_j J_j^{\rm loc}\chi_j-e_L I .
\]
Set \(P_j=\mathbf1_{[0,\theta)}(J_j^{\rm loc})\), extend the box products by zero and define
\[
 B=\theta\sum_j\chi_j P_j\chi_j,\qquad D'_t=D_t+B .
\]
The low projections are exact finite-box spectral projections and may have any rank. Since \(J_j^{\rm loc}\ge0\) and \(\sum\chi_j^2=1\),
\[
 0\preceq B\preceq\theta I,\qquad
 \operatorname{rank}B\le\sum_j\operatorname{rank}P_j,\qquad
 J_{\mu,c}+B\succeq(t+\kappa)I. \tag{1}
\]
The ranks also have the deterministic count $\operatorname{rank}P_j\le C(1+L\sqrt{\theta})^4$ through the covariant Dirichlet heat comparison: $J_j^{\rm loc}\succeq W_j$, so min–max and $\mathbf1_{[0,\theta)}(\lambda)\le e\,e^{-\lambda/\theta}$ bound the count by the free scalar heat trace times the complete spin-color multiplicity. The path expansion with zero extension gives the free diagonal bound $C(1+\theta^{-1/2})^{-4}$ for a box on the cover; summing its sites gives the stated form. The boxes and projections are gauge covariant. Each local self-adjoint \(J_j^{\rm loc}\) has the original charge transposition, because its kinetic term is \(-A_j(W_j+\mu_+)^{-1}A_j\); it commutes with \(\gamma_5\) since \(A_j\) anticommutes with it. Functional calculus and the real scalar \(\chi_j\) preserve both symmetries for \(B\), even though \(B\) need not be spin scalar.

The lifted kinetic form \(J'_\mu=W+B+A^\dagger(W+B+\mu)^{-1}A\) satisfies \(J'_\mu\succeq J_{\mu,c}+B\), since \(W+B+\mu\preceq(1+\theta/\mu)(W+\mu)\). Therefore \(J'_\mu-t\succeq\kappa I\) on every compact background. With \(G'=(W+B+\mu+A)^{-1}\) and \(a=\mu+t\), the exact kinetic identity yields \(D'_tG'=I-aG'\). Its Hermitian part has lower bound \(\kappa/(\kappa+a)\), so
\[
 \|(D'_t)^{-1}\|\le K=\mu^{-1}(1+a/\kappa).
\]
For orientation use the same lift \(B\) throughout the interval from \(t\) to positive bare mass. The lifted kinetic gap remains positive at each \(0\le t'\le t\). Accretivity at positive mass and the original charge and \(\gamma_5\) symmetries give the oriented Pfaffian \(p'>0\). This uses a finite matrix homotopy, without a transfer normalization assumption for \(B\).

The two-term original-coordinate Wick computation of the compact sign test still applies to \(D'_t\). It needs a self-adjoint \(W+B\ge W\) with the stated symmetry, and its diagonal estimate uses \((W+B+\mu)^{-1}\preceq(W+\mu)^{-1}\). Denote its original-coordinate Gram costs by \(h'_e\). In particular \(h'_e\le (1+a/\kappa)\mathcal D_N(\mu)\), where \(\mathcal D_N\) is the free scalar torus diagonal. The exact Gram factors are also available without this worst-case upper bound.

## Exact oriented reduction to the defect span

Set \(E=\operatorname{Ran}B\). Let \(U\) be an orthonormal column basis of \(E\), \(b=U^\dagger B U\), and \(C_E=U^T C U\). The projection \(UU^\dagger\) respects the charge transposition and commutes with \(\gamma_5\). It follows that \(U^T C=C_E U^\dagger\), and \(C_E\) is unitary skew. Put
\[
 \Sigma=b^{1/2}U^\dagger (D'_t)^{-1}U b^{1/2},
 \qquad T=I_E-\Sigma .
\]
The exact scalar reduction is
\[
 \frac{p}{p'}=\frac{\operatorname{Pf}(C_E T)}{\operatorname{Pf}(C_E)} .
 \tag{2}
\]
To see the orientation without taking an unsigned square root, first replace \(B\) in the subtraction \(D'_t-B\) by \(\lambda B\). The determinant lemma identifies the squares of the two normalized Pfaffian polynomials with \(T_\lambda=I-\lambda\Sigma\). Both polynomials equal one at \(\lambda=0\), so the polynomial identity fixes the sign everywhere, including at zeros. The original full source coefficients remain polynomial on those histories.

The reduced sign also has an exact inertia description. Write \(\Gamma_E=U^\dagger\gamma_5U\) and \(H_E=\Gamma_E T\). Since \(B\) commutes with \(\gamma_5\), \(\Gamma_E\) is an involution. The form \(C_E\Gamma_E\) is unitary skew, and \(H_E\) is Hermitian with charge-paired eigenvalues. In the Pfaffian ratio, one eigenvalue from each pair of \(H_E\) contributes, divided by the analogous product for \(\Gamma_E\) at \(T=I\). Thus, for invertible \(T\),
\[
 \operatorname{sgn}(p/p')
   =(-1)^{[n_-(H_E)-n_-(\Gamma_E)]/2}.
\]
Pairs at zero remain represented by the exact polynomial identity (2).

Where \(T\) is invertible, Woodbury also gives an exact full skew covariance identity:
\[
 D_t^{-1}C^{-1}
  =(D'_t)^{-1}C^{-1}
      +X T^{-1}C_E^{-1} X^T,\qquad
 X=(D'_t)^{-1}U b^{1/2}.
 \tag{3}
\]
Indeed \(C_E\) commutes with the appropriate transpose of \(b^{1/2}\), and \((D'_t)^{-1}\) has the charge transposition. Thus \(T^{-1}C_E^{-1}\) is skew. Concatenate the lifted Wick row factors with \(\|T^{-1}\|^{1/2}eX\). Hadamard on the complete exterior compression then gives the original-coordinate sufficient radius condition
\[
 h'_e+\|T^{-1}\|\|eX\|_2^2\le4\quad\text{for all original unit rows }e .
 \tag{4}
\]
This controls every ordered canonical Pfaffian coefficient at the original radius. In particular it is sensitive to the source overlap with the exact low defect modes; a rank bound alone does not prove (4).

For a separate unconditional upper bound, let \(r=\operatorname{rank}B\). The paired spectral basis of the positive charge-symmetric matrix \(B\) expresses the perturbation in the Berezin exponent as \(r/2\) simple ordered pair factors with coefficients at most \(\theta\). Expand those factors against the lifted gapped Gaussian. General unit inserted rows in its Gram factorization cost at most \(K^{1/2}\) per row, by its positive-mass decomposition and the bound \(J'_\mu-t\succeq\kappa I\). If \(\max_e h'_e\le4\), this yields
\[
 |p_I|\le p'2^{|I|}(1+\theta K)^{r/2}
\]
even at singular \(T\). The power depends on the low rank rather than the number of sites in the failed boxes. This estimate alone provides no lower bound on the signed original normalization.

## Islands, separation and further exact elimination

Group all boxes with nonzero \(P_j\) into components by overlap of their supports. One may group components further before the following tests. In the disjoint support sets \(\Gamma_i\), \(B\) is block diagonal, so \(E=\bigoplus_i E_i\) and \(b,C_E,\gamma_5|_E\) admit the same decomposition. The reduced interactions between distinct \(E_i\) are exponentially suppressed by spatial separation.

For a unit-Lipschitz real distance function \(f\), use the isometry \(v\mapsto(\chi_j v)_j\). The conjugation of \(B\) is the compression of the direct sum of the conjugated \(P_j\)'s, multiplied by \(\theta\). Subtract the constant value of \(f\) at each box center in that conjugation. The remaining oscillation on any box is \(O(L)\), so
\[
 \|e^{s f} B e^{-s f}-B\|\le C\theta(e^{C |s|L}-1).
\]
The original nearest-neighbor part costs \(C(e^{|s|}-1)\). Choose \(s>0\) with \(s\le c/L\) and \(s\le c/[K(1+\theta L)]\). A Neumann series gives the uniform weighted lifted inverse bound \(2K\). Consequently
\[
 \|\Sigma_{ij}\|\le 2\theta K\, e^{-s\,d(\Gamma_i,\Gamma_j)}
   \quad (i\ne j),\qquad
 \|e(D'_t)^{-1} U_i b_i^{1/2}\|
     \le2\sqrt\theta K\,e^{-s\,d(e,\Gamma_i)} .
 \tag{5}
\]
For \(t,\mu,\kappa,\theta\asymp g^2\) and \(L\asymp g^{-2}\), this gives \(s\asymp g^2\). These decay estimates are deterministic and use the actual lifted operator, not a Fourier mean.

One sufficient sign test lets any number of low-gap boxes occur. Put \(T_d=\operatorname{diag}(T_{ii})\). If its blocks are invertible and \(\|T_d^{-1}(T-T_d)\|<1\), the straight interpolation in the off-diagonal blocks stays nonsingular. All matrices on the path retain the reduced charge transposition and \(\gamma_5\)-Hermiticity. For reality, in the connected real linear space of matrices with those two symmetries the determinant is real; the normalized Pfaffian is real near the identity because its square is a positive determinant, and hence real throughout by polynomial continuation. The path retains this orientation, so (2) has the sign of \(\prod_i\operatorname{Pf}(C_i T_{ii})/\operatorname{Pf}(C_i)\). It suffices that the product sign be positive. For example, an isolated abstract reduced block equal to minus the identity on one charge pair has a unit singular gap and a negative Pfaffian ratio. The local orientation requirement is distinct from invertibility. The same Neumann argument bounds \(\|T^{-1}\|\) by \(\|T_d^{-1}\|/(1-\|T_d^{-1}(T-T_d)\|)\), which is one way to check (4).

There is an exact further elimination that need not require each first-level diagonal block to be good. Select any subset \(G\) of modes grouped in complete invariant charge and chirality subspaces, with \(T_{GG}\) invertible, and retain all remaining \(F\). Its exact update is
\[
 T_F^{(1)}=T_{FF}-T_{FG}T_{GG}^{-1}T_{GF}.
\]
Block congruence with a determinant-one triangular shear gives the normalized Pfaffian product of the \(GG\) block and this complement. The complement inherits charge transposition and \(\gamma_5\)-Hermiticity. It can be grouped in larger islands at the next level; no approximation has been made to the pivots or the couplings. For any genuine metric on island labels, a weighted norm given by the larger of the row and column sums of \(e^{s d(i,j)}\|K_{ij}\|\) is submultiplicative by the triangle inequality. In that norm, provided the chosen eliminated block inverse has already been controlled, the induced interaction is bounded by the product of the two connecting block norms and the eliminated inverse norm. The usual block inverse factorization costs at most the product of the two shear bounds \(1+\|T_{GG}^{-1}T_{GF}\|\), \(1+\|T_{FG}T_{GG}^{-1}\|\) and the larger inverse norm of the two resulting diagonal blocks. This supplies a quantitative rule for checking (4) after multiple elimination levels. Diameter or summability conditions in a stochastic application are additional inputs, especially when arbitrarily many levels are needed.

## Exact normalization in the original envelope law

Let \(G\) consist of configurations where the completed reduced Pfaffian sign is positive and (4) holds, with either the simple island test or the exact multi-level elimination. On \(G\), equation (2) gives \(p>0\), and equations (3)–(4) give \(M=p\), including the vacuum coefficient. Everywhere \(p\ge-M\). Therefore, **under the original law** \(\nu_M\),
\[
 \nu_M(G^c)\le\epsilon<1/2
 \quad\Longrightarrow\quad
 Z_M/Z\le(1-2\epsilon)^{-1},\qquad
 \|\langle Q_{\rm src}\rangle\|_\rho
     \le(1-2\epsilon)^{-1}\|Q_{\rm src}\|_{2,\rho}.
 \tag{6}
\]
The lifted matrix only certifies the pointwise reduction. No lifted measure or ratio of lifted to physical partitions enters (6).

The required physical estimate is now the joint probability, in \(\nu_M\) along the actual tuned logarithmic path, that the low box modes form large or strongly coupled residual islands, that their complete reduced pivots have adverse parity or small singular values, or that their original-coordinate Wick Gram correction violates (4). A conditional scalar cube tail does not control those kinetic and orientation events. Bounds on single-box ranks and densities alone cannot exclude many negatively oriented isolated pivots. These probabilities and the physical source scaling remain open.

[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c44dd0c5939de9765c78de95f93aab9b3794cfd/n1/research/stage45_local_kinetic_sign_20261128/local_kinetic_sign.md

The [finite algebra replay](verify_defect_island_algebra.py) checks the full twelve-coordinate Wick covariance, the exact reduced Pfaffian ratio \(81/784\) with two nontrivially coupled defect blocks, and the parity of two individually negative unit-gap pairs. These are finite matrix identities for the reduction; the compact and probability statements above use their displayed analytic hypotheses.

## Formal kinetic coefficient and scale choice

The deterministic lift can keep the full weak-coupling kinetic coefficient in the same formal transverse Gaussian comparison as the compact sign test. In that calculation replace \(r=(w+\mu)^{-1}\) by \(r=c/(w+\mu)\), where \(w=W_{\rm free}(q)\), \(s^2=\sum_\nu\sin^2 q_\nu\). Exact high-mode minimization gives
\[
 r-\frac{r^2s^2}{w+r s^2}
      =\frac{c w}{w(w+\mu)+c s^2}.
\]
Relative to the uncut kinetic multiplier \(w/(w^2+s^2)\), its loss is bounded by \((1-c+\mu/2)/c\), because \(w^2+s^2\ge2w\). For \(t,\kappa\) of order \(g^2\), one can choose \(\mu=g\), \(L\) a sufficiently large fixed multiple of \(g^{-3/2}\), and the localization parameter \(\delta\) fixed. Then \(e_L,\theta=O(g^2)\) and \(c=1-O(g)\). The formal multiplier converges to the full coefficient while the lifted inverse bound \(K\) is \(O(g^{-2})\). The decay rate in (5) is then of order \(g^2\). This checks the parameter compatibility of the deterministic reduction and the formal coefficient. The original envelope-law probability of the remaining defects is a separate estimate.

Wilson–Majorana C14 under [Issue 14][issue] and [Stage 45][stage]. Base main 1393f147044ca7e3357b55e805cbdd4beca172c6 and PR 188. Human operator liukn-thp. OpenAI Codex derived and separately reviewed the exact lift, Pfaffian orientation, Wick compression and kinetic comparison. The replay was run with `python3 -I -B verify_defect_island_algebra.py`. The canonical score remains 40/100.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
