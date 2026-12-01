# Exponentially local long gauge factors in the uniform compact reference step

Use the prescribed compact gauge reference \({\cal R}_j\), its actual tagged October kernel, and uniform stationary estimate of [the reference-step proof](october_history_uniform_nonlinear_reference_step.md). This note proves a one-copy connected estimate for the exact scalar gauge activity in this reference step, even though its analytic path tails in the action are multiplied by \(g^{-2}\). It also allows the fixed-range bare Wilson–Majorana and canonical-source factors of the complete one-step history result. Uniformity is over all reference indices \(j\) and real retained bases in a fixed intrinsic-curvature rectangle. The input remains the prescribed \({\cal R}_j\), so this is not membership of the actual generated density.

## A Gaussian-majorized Mayer factor lemma

Use the exact short bad-center decomposition of the [one-copy proof][onecopy] on cells of fixed dimension \(d\). Write the independent cell fluctuations as \(\phi_x\). In each bad collar \(\Gamma_B\), let its entire decorated measure \(\nu_B\) satisfy, for a fixed \(\lambda>0\),
\[
 \int \exp\!\left(\lambda\sum_{x\in\Gamma_B}|\phi_x|^2\right)
                         |d\nu_B|\le A_B .                       \tag{1}
\]
Its absolute norm may include external Grassmann and commuting mark coefficients and unintegrated internal canonical Grassmann variables. Normalize the good-cell measures by their complete Gaussian good-ball probability, as usual. Let the ordinary weak factors be bounded in coefficient sup norm by \(w_X\). Add a family of labeled scalar factors \(e^{-\Phi_Y(\phi)}\) with connected declared supports, and suppose on the entire real compact integration domain, including at every bad collar,
\[
 |\Phi_Y|\le\epsilon_Y\sum_{x\in Y}|\phi_x|^2,\qquad
 \sup_x\sum_{Y\ni x}(\epsilon_Y+\sqrt{\epsilon_Y})\le\lambda .
                                                                  \tag{2}
\]
They remain outside the bad decorations, and each has its own label. Their scalar support can intersect several collars. Here the long factors do not depend on external marks.

Expand each of these factors by its Mayer increment \(v_Y=e^{-\Phi_Y}-1\). For any selected set of elementary objects with one connected union \(P\), its integral norm is bounded by
\[
  e^{C_d\lambda |P|}
       \prod_B A_B \prod_X w_X \prod_Y\sqrt{\epsilon_Y}.          \tag{3}
\]
To prove this, take the coefficient of \(\prod_Y t_Y\) in the exact same component integral with \(\prod_Y(1+t_Y v_Y)\). On each circle \(|t_Y|=\epsilon_Y^{-1/2}\), the elementary numerical inequality
\[
 1+|t|\lvert e^{-\Phi}-1\rvert
   \le 1+|t|\,|\Phi|e^{|\Phi|}
   \le e^{(1+|t|)|\Phi|}
\]
bounds the integrand by a product of local factors costing at most \(\exp(\lambda\sum_{x\in P}|\phi_x|^2)\), by (2). Equation (1) pays the bad variables. For each good cell the normalized truncated Gaussian has \(\mathbb E e^{\lambda|\phi|^2}\le(1-2\lambda)^{-d/2}\le e^{C_d\lambda}\) for \(\lambda\le1/4\); conditioning on a ball decreases the expectation of increasing radial functions. For internal Grassmann variables take complete coefficient norms before the onsite evaluation, which is contracting and independent on disjoint supports as in the [Majorana reference proof][history]. Cauchy extraction on the distinct circles gives (3). There is no growth from the number of repeated factors at a Gaussian site.

Choose \(C_d\lambda\le b\). Charge \(e^{b|P|}\) from (3) as the product of \(e^{b|Y|}\) for its elementary supports, including the bad collars and bounded factors. The two tree estimates in the one-copy grouping then apply verbatim, with long elementary norm \(\sqrt{\epsilon_Y}\) and one additional \(b\) in the rooted support weight. Thus a small rooted sum with weight \(e^{4b|Y|}\) gives the usual connected logarithm at weight \(e^{b|P|}\). The connected regrouping is exact before the norm estimate and uses only support factorization in the reference variables.

## Application to the actual compact reference tails

Freeze the real stationary base \(v=v_j(V_0)\) and its Hessian \(H\). The uniform compact relative exponent is at least \(\alpha_0\|u-v\|^2/g^2\), with \(\alpha_0>0\) independent of \(j,V_0\). Symmetrically truncate the actual exponentially local \(H\) at a large radius \(n\) in one-step cell units. Its fixed spectral interval persists, and its truncation error has exponentially small weighted rows uniformly. Use a finite positive degree-\(n\) polynomial of that truncated matrix to implement the exact change \(u=v+gT_n\phi\). Its least eigenvalue stays uniformly positive and its weighted row and column sums are uniformly bounded, by the positive finite-range contraction series or the uniform weighted matrix functional calculus. Its range is \(O(n^2)\). Thus the exact relative exponent before separating perturbations dominates \(\alpha\sum|\phi_x|^2\) for a uniform \(\alpha>0\).

Write the input scalar \({\cal R}_j\) as its exact path-pair atoms in the square (3) of the [curvature reference][curvature], plus the local stabilizer. These are individual smooth real compact functions with coefficients exponentially decaying in the sum of their two path lengths. For a given length the number of labels and placement incidences are polynomial, including roots on paths and cover multiplicities. Subtract their ordinary Taylor terms through degree two at the stationary base, for **every** compact configuration, and put those linear and quadratic terms back in the full scalar gradient and Hessian. The complete linear term is zero. The quadratic residual splits into the finite-range degree-\(n\) whitening residual of the truncated Hessian and the conjugated exact Hessian tail.

Call a reference atom long if its total path length exceeds \(n\). Keep the entire Hessian tail with long factors, assigning each entry its fixed shortest path and the finite whitening neighborhoods. For each long atom after its Taylor subtraction and division by \(g^2\), a uniform real second-derivative estimate gives
\[
  |\Phi_Y|\le \epsilon_Y\sum_{x\in Y}|\phi_x|^2 .
\]
In fact before whitening the value minus its constant and linear terms is bounded by its original exponentially decaying coefficient times \(C(\sum_{e\ {\rm along\ its\ paths}}|u_e-v_e|)^2\), and its subtracted quadratic has the same bound. The uniform row budgets of \(T_n\) and Cauchy–Schwarz in the enlarged connected support replace this by the displayed estimate, with only polynomial factors in the path length and \(n\). For a Hessian tail entry the estimate follows directly from its exponentially decaying kernel and the same finite whitening. Labels are the whole path-pair functions and matrix entries, not their separate Taylor monomials, so their number at each unwrapped length is polynomial. The square-root summed coefficients of all long labels are exponentially small in \(n\) after every polynomial incidence count. With \(b\) a sufficiently small constant times \((1+n)^{-8}\), the same is true at weight \(e^{4b|Y|}\): enlargement by the whitening box multiplies anchor support cardinality by at most a polynomial \(O((1+n)^8)\).

Use a bad-center radius \(O(n^2)\) including every short support and every original tag branch variable. Keep the exact short factors touching a bad center in its collar. In bounding that block, extend by zero outside its collar. Omitted long scalar costs are at most \(\lambda\sum_{\Gamma_B}|\phi_x|^2\), by (2), so they spend only a fixed small part of the relative exponent. Omitted short factors are on good supports and can be paid as in the exact one-copy proof, including all Haar constraints and possible zero site likelihoods. Reserve a further \(\lambda\) for (1), and the fixed fraction in the terminal Pauli tilt estimate if it is present. The original Gaussian collar lower bound gives (1) with a bad-center penalty \(\exp[-c r^2|B|]\) times a fixed collar entropy cost. Choose the good threshold \(r\) polynomial in \(n\) large enough that the resulting bad rooted sum is small. Then the truncated quadratic residual, with its \(r^2\) good norm factor, is exponentially small in \(n\). The remaining short smooth Taylor remainders are \(O(g r^3)\) on good supports. Choose \(n,r,b\) first, independently of \(j,V_0,g\), and then take \(g\) small. All weak and bad rooted checks can be made below the one-copy thresholds. For \(\zeta\)-radius \(c_\zeta g\), use the exact stationary link tilt and the posterior tagged residual ratios of [the original chart proof][onecopy], with the same additional Gaussian reserve.

Thus the exact compact reference gauge-only scalar activity has a uniform summable connected logarithm after its exact stationary and Haar constants, finite whitening Jacobian, and stationary terminal tilt. All constants are uniform over the reference family and small-curvature real bases. The same argument allows the actual one-step **bare** Wilson–Majorana precision and canonical Grassmann marks at its signed pinned interval: the [finite polynomial whitening][history] treats those bounded finite-range Grassmann terms without changing the long scalar estimates, and preserves the exact singular histories and all terminal degrees. This is a prescribed-input theorem; it does not bound the exact opposite scalar compensation on the full compact output domain or the next interacting Majorana precision. Those remain necessary for the physical repeated step.

## Local output body after the exact reference compensation

Let \(Z_j(V)\) be the exact scalar partition of the stated input, with terminal fermion generators zero if present. At a real admissible \(V_0\), the exact stationary link tilt \(\mathcal T_{v_0}(\zeta)\) is the difference in the last gauge penalties induced by \(V^\zeta=V_0e^{i\zeta\cdot\sigma/2}\) at fixed \(U_*=E(V_0)e^{iv_0}\). The original normalizers and all fixed real Jacobians cancel in the scalar quotient. The connected logarithm above gives the exact local identity
\[
 \log\frac{Z_j(V^\zeta)}{Z_j(V_0)}
   =-\frac{\mathcal T_{v_0}(\zeta)}{g^2}
                        +\log\Xi(\zeta)-\log\Xi(0) .
\]
The tilt consists of one link term each: its baseline gauge defect is \(O(\delta)\), so its norm at mark radius \(s\) is \(O(\delta s+s^2)\) by the analytic price expansion on the compact circle. The variation \({\cal R}_{j+1}(V^\zeta)-{\cal R}_{j+1}(V_0)\) has the same bound with uniform connected weights. In the covariant square its unmarked curvature norm per anchor is \(O(\delta)\), the marked increments are \(O(s)\), and the exponential paths pay their marked transport changes. The price-squared term obeys the bound by its fourth-order local expansion. Finally \(\log\Xi(\zeta)-\log\Xi(0)\) has only positive mark degrees. Its rooted bound at \(s=cg\le c_0g\) is therefore at most \(C c/c_0\) by reduction from the given radius \(c_0g\).

Consequently for \(\delta(V_0)\le A g\) the exact locally compensated scalar output
\[
  \log\frac{Z_j(V^\zeta)}{Z_j(V_0)}
   +\frac{{\cal R}_{j+1}(V^\zeta)-{\cal R}_{j+1}(V_0)}{g^2}
\]
has uniformly small connected norm \(C(Ac+c^2+c/c_0)\) by taking the fixed \(c>0\) small. This removes only the marked chart's constant by a quotient with the actual scalar at \(V_0\). It does not supply a global envelope for that constant as a function of \(V_0\), nor a relative stationary energy estimate for the full generated body. In particular a sequence of such estimates for prescribed inputs is not a proof that the actual scalar output can be used as the next input.

[onecopy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/186
[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[curvature]: october_history_positive_curvature_reference.md
