# Independent audit of the uniform Spin(4) estimate

OpenAI Codex independent proof and scope review for the PR #303 commensurate-lattice research, local only. The estimate with **one additional physical test derivative and the same error rate** follows from the one-generator seminorm estimate below. The underlying signed Wilson–Majorana estimate for that generator on the general tuned source hierarchy remains a physical input.

Let \(G=\mathrm{Spin}(4)=SU(2)\times SU(2)\) with normalized Haar measure, let \(\pi\) be the smooth action on the full ordered test tensor including its dual spin matrices, and let \(T\) be one fixed cutoff's linear source functional. Assume that the supports of the entire \(G\)-orbit and required sampling or contact halos fit in the allowed separated spin-chart domain. In that domain suppose

\[
 |T((\pi(g')-I)K)|\le \epsilon\,p_r(K)
\]

for every supported smooth test in the chosen roster, with a single \(\epsilon\) and a \(C^r\) seminorm controlling all components. Assume exact equivariance for \(H,J\) for this calibrated functional. One may use an equivalent rotation-invariant compact test norm. In another choice of norm, all transforms on the compact group have uniformly bounded operator norms. The fixed test action is a genuine representation; any affine mixing must be incorporated in an extended component space or its residual estimated. The group orbit \(D_F(y)=T(\pi(y)F)\) is smooth for an original finite sum of smooth samples and finite contact jets with a fixed array of signed coefficients. This observation requires only finite-cutoff regularity.

Write \(u'=(1+i+j)/\sqrt3,\ v'=(1+i-j)/\sqrt3,\ g'=(u',v')\). The two pure left factors and two pure right factors built from \(u'^2,v'^2\), and their inverses, cost at most two occurrences of \(g'^{\pm1}\) in a word with exact \(H,J\). In detail, \(b=Hg'H^{-1}=(u',v'^{-1})\), \(g'b=(u'^2,1)\), \(g'b^{-1}=(1,v'^2)\); conjugation by \(J\) exchanges \(u'\) and \(v'\). The inverse bound follows by applying the assumed estimate to \(\pi(g'^{-1})K\). Telescoping a word and testing it on \(\pi(y)F\) therefore bounds the left differences of \(D_F\) by \(2C\epsilon p_r(F)\) uniformly in \(y\). The two pure factor generators in either \(SU(2)\) have rational quaternion coordinates and axes \(i+j,i-j\). Both have infinite order (twice their real part is \(-2/3\)), and the two axis circles generate \(SU(2)\). The corresponding complex matrix entries are algebraic. Bourgain and Gamburd's Theorem 1 gives a strict **upper** spectral gap for the symmetric Hecke average on the orthogonal complement of the Haar constants. Its Zariski-density criterion is equivalent to topological density here, as the theorem's footnote states. [Published paper](https://doi.org/10.4171/JEMS/337) · [Theorem 1 and gap convention, pp. 1–2](https://arxiv.org/pdf/1108.6264#page=2)

Let \(A\) be the average of the four left translations associated with \(\{u'^2,v'^2,u'^{-2},v'^{-2}\}\). If its upper gap is \(\delta>0\), \(P_0=(I+A)/2\) is a positive self-adjoint contraction with \(\|P_0\|_{L^2_0}\le 1-\delta/2\). Here positive means positive semidefinite as a Hilbert-space operator; the Markov property also holds. On the product use \(P=(P_0\otimes I+I\otimes P_0)/2\) and let \(\Pi\) be Haar projection to constants. Decomposition into the four tensor factors from constants and orthogonal complements gives \(\|P^m-\Pi\|_{2\to2}\le\rho^m\), \(\rho=1-\delta/4<1\). On \(L^\infty\) its norm is at most 2. Riesz–Thorin at \(p=8\) gives \(\|P^m-\Pi\|_{8\to8}\le2^{3/4}\rho^{m/4}\). For any \(U\in L^8(G)\), telescope \(U-P^{M+1}U=\sum_{m=0}^M(P^m-\Pi)(I-P)U\); convergence in \(L^8\) yields

\[
 \|U-\Pi U\|_8\le \frac{2^{3/4}}{1-\rho^{1/4}}\,\|(I-P)U\|_8.
\]

For \(U=D_F\), all terms of \((I-P)U\) are controlled by the pure generator bounds. For a Lie algebra basis \(X_j\), define \(V_j U(y)=\frac{d}{dt}U(y\exp(tX_j))|_{t=0}\). This is the left-invariant vector field, and it commutes with pullback by left multiplication. Furthermore \(V_jD_F=D_{d\pi(X_j)F}\); normalized Haar measure is right invariant, so \(\Pi V_jD_F=0\). On a fixed physical envelope,

\[
 p_r(d\pi(X_j)F)\le C_{E,r,\mathrm{roster}}p_{r+1}(F).
\]

This follows because the generator differentiates each physical coordinate with a bounded linear-in-position coefficient and acts by a finite matrix on each label. The same generator hypothesis thus bounds all six \((I-P)V_jD_F\). Apply the \(L^8\) inequality to \(D_F\) and each derivative. The compact six-manifold Sobolev–Morrey inequality \(W^{1,8}(G)\hookrightarrow C^0(G)\) yields

\[
 \sup_{y\in G}|T(\pi(y)F)-T(F)|
 \le 2\|D_F-\Pi D_F\|_\infty
 \le C_{G,E,r,\mathrm{roster}}\,\epsilon\,p_{r+1}(F).
\]

The constants depend on the fixed algebraic generators through their spectral gap, the compact Riemannian and physical test norms and the fixed source roster. No numerical value of the gap is supplied here. The estimate involves no separate bound on the size of \(T\). The same calculation in \(L^2\), up to four orbit derivatives, gives the weaker \(C^{r+4}\) version using \(H^4(G)\hookrightarrow C^0(G)\). If either spatial half-turn has its own seminorm defect, add those defects with their bounded word multiplicities. A hypothesis for a single preselected test or for a different cutoff in every word cannot substitute for the all-tests estimate on the same \(T\). Each appearance of a finite thermal seam or calibrated anisotropy must already be covered uniformly in the generator input and orbit guard.
