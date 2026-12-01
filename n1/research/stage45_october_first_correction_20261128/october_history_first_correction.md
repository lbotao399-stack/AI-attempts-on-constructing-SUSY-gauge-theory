# The first small-coupling correction at fixed October depth

Use the original tagged gauge history and the signed mass interval of [the fixed-depth composition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b6280b6573905014680c3f9149aee7f08199d6c7/n1/research/stage45_october_signed_history_20261128/README.md). Fix a real admitted terminal \(V\) and set the original sources to zero, keeping every terminal Majorana coordinate \(\chi\). Write \(G=G_{\rm sm}\) near its stationary field \(v\), \(J\) for the principal product Haar density, \(w=u-v\), \(H=G''(v)\) and \(K=H^{-1}\). Use \(\mathbb E_{\rm g}\) for the exact **gauge-only** conditional probability with all tags, before introducing any fermion. All estimates below are uniform in volume and holonomy at fixed depth.

## Exact gauge moments

Use \(w=gT_n^{\rm g}\phi\) and the gauge-only one-copy proof. Insert \(\exp(t|\phi_x|^2)\) at a specified cell. Its good increment is at most \(e^{|t|r^2}-1\); in a bad collar it costs at most \(\exp(|t|\sum_{\Gamma_B}|\phi|^2)\). Reserve a fixed fraction of the quadratic collar bound when choosing the threshold and then choose \(|t|\le t_0\) small. Every positive mark-degree atom of the new log contains \(x\), so its rooted sum proves \(\mathbb E_{\rm g}\exp(t_0|\phi_x|^2)\le C\). Jensen with the absolute row weights of \(T_n^{\rm g}\) gives \(\mathbb E_{\rm g}\exp(c|w_i/g|^2)\le C\) for each angle coordinate. Any fixed local set has \(p\)-th moments \(O(g^p)\) and chance \(O(e^{-c/g^2})\) of leaving a fixed neighborhood of zero.

Two fixed-range observables \(F_l(\phi)\) with supports \(X_l\) and \(|F_l|\le C(1+\sum_{x\in X_l}|\phi_x|^2)\) admit independent factors \(1+t_lF_l\). Pad their supports by fixed connecting paths and include their radii in the collar radius. Their good increments are small at a fixed positive mark radius. On bad supports the absolute norm is bounded by \(\exp(C|t_l|(1+\sum_{X_l}|\phi|^2))\), which the same reserve absorbs. This uses at most two additional factors. The coefficient of \(t_1t_2\) of the exact log is their covariance, and all its connected atoms meet both declared supports. The rooted bound gives
\[
 \big|\operatorname{Cov}_{\rm g}(F_1,F_2)\big|
       \le C e^{-c d(X_1,X_2)}.                                  \tag{8}
\]
The estimates allow bounded measurable local functions, including fixed small-chart cutoffs, without any smoothness requirement when applying the mark.

For an angle coordinate \(i\), let \(\theta_i(w)\) be a local smooth bump, equal to one on a fixed small ball and supported within the good branch for every affected factor. Its support includes the union of all angle and branch-test coordinates of every gauge, site-tag and bond factor depending on \(u_i\), as well as the \(i\)-th Haar factor. Where the bump is nonzero, every affected site likelihood is the constant one relative to the uniform reference, and every affected bond has a common smooth predictor across its tags. Its summed bond weight is the common exponential. All other factors may stay on their exact rough branches and are independent of \(u_i\). Since the cutoff vanishes at the principal boundary for \(u_i\), the exact angle integration by parts is
\[
 \mathbb E_{\rm g}[\theta_i F\,\partial_iG]
    =g^2\mathbb E_{\rm g}[\theta_i\,\partial_iF+F B_i],\qquad
 B_i=\partial_i\theta_i+\theta_i\partial_i\log J.                 \tag{9}
\]
This is computed before any site-tag division; zero weights are included.

The local expression \(R_i=\theta_i\partial_iG-\sum_jH_{ij}w_j\) is bounded by \(C\|w\|_{\rm loc}^2\). On the inner ball this is Taylor's theorem. Outside the inner ball the smooth term on cutoff support and the compact linear term are bounded, and the norm exceeds a fixed threshold. Thus \(R_i/g^2,\ w_l/g\), and the bounded \(B_i\) satisfy the polynomial-growth condition of (8) after the finite-range change of variables. First take \(F=1\) in (9). The local second moment and the absolute row bound for \(K\) give \(\mathbb E_{\rm g} w_i=O(g^2)\) uniformly. Next take \(F=w_l-\mathbb E_{\rm g}w_l\). Now
\[
 \sum_jH_{ij}\operatorname{Cov}_{\rm g}(w_j,w_l)
   =g^2\delta_{il}\mathbb E_{\rm g}\theta_i
        +g^2\operatorname{Cov}_{\rm g}(B_i,w_l)
        -\operatorname{Cov}_{\rm g}(R_i,w_l).
\]
The two covariance bounds in (8) give \(O(g^3e^{-c d(i,l)})\), and the first term has an exponentially small cutoff error. The positive finite-range \(H\) has an inverse with uniformly exponentially weighted row and column bounds. Convolving gives
\[
 \operatorname{Cov}_{\rm g}(w_i,w_l)
        =g^2K_{il}+O(g^3e^{-c' d(i,l)}).                         \tag{10}
\]
For the mean coefficient, use the second-order Taylor polynomial of \(\partial_iG\) in (9) with \(F=1\). The third moment and cutoff tail give \(O(g^3)\) in the left side. The cutoff derivative is on the exponentially small tail. The smooth Haar derivative differs from its base value in expectation by \(O(g)\). Since the product of means is \(O(g^4)\), (10) also gives the required raw local second moments. This proves
\[
 \mathbb E_{\rm g} w_i=g^2\mu_i+O(g^3),\qquad
 \mu_i=\sum_jK_{ij}\left[
  \partial_j\log J(v)-\tfrac12\sum_{p,q}G'''_{jpq}(v)K_{pq}\right].
                                                                  \tag{11}
\]

At identity terminal links, the coherent stationary history is exactly identity, and the law of the Pauli coordinates is invariant under common adjoint color rotations. Each individual angle vector consequently has exactly zero mean. In this case \(\mu_i=0\) and only the Hessian and two-insertion terms enter the leading correction below.

## Complete fermion correction at order \(g^2\)

Use \(M_*=M(U_*)\), \(\xi_*=\xi_\chi(U_*)\), and
\[
 {\cal A}(u,\psi,\chi)=-\tfrac12\psi^TC[M(U)-M_*]\psi
                         +\psi^T[\xi_\chi(U)-\xi_*].
\]
Let \(\langle\cdot\rangle_{*,\chi}\) be the normalized deterministic Berezin functional at the accretive reference with the actual terminal source. Its covariance is \(M_*^{-1}C^{-1}\) and its shift is \(M_*^{-1}C^{-1}\xi_*\). With \(h\) multiplying \({\cal A}\), the exact relative log is
\[
 L(h,\chi)=\log\mathbb E_{\rm g}\langle e^{h{\cal A}}\rangle_{*,\chi},
 \qquad L(0,\chi)=0 .
\]
Here the common direct terminal quadratic and all kernel prefactors cancel. In particular \(L(1,0)\) compares the actual signed gauge-plus-fermion scalar with the positive gauge-only scalar times the stationary scalar.

After the finite polynomial Berezin change of the fixed-depth proof, each transformed short label of \({\cal A}\) has coefficient norm at most \(C_{k,n}g\sum_{x\in X}|\phi_x|\), including on compact rough histories. This follows from bounded derivatives of the finite Wilson hopping and block products throughout the principal compact angle domains. It uses no inverse at a rough history. At absolute \(h\)-radius \(c/g\), good Mayer increments are \(O(c r)\) with the declared support counts. The marked rough factors cost at most \(\exp(C_{k,n}c\sum_{\Gamma_B}|\phi_x|)\), which Young's inequality absorbs into a reserved fraction of the Gaussian exponent plus \(|\Gamma_B|\) after choosing \(c\) small. The deterministic polynomial reference errors do not have the mark. As in the fixed-depth proof, reserve the fraction first, freeze the finite degree and threshold, and finally decrease \(g,c\). The one-copy argument gives a rooted absolute \(h\)-coefficient bound at radius \(c/g\). Subtract the \(h^0\) coefficients of the history logarithm. This gives the bound for \(L\) and, at \(h=1\), an \(O(g^3)\) rooted bound on the sum of all degrees at least three.

Write \(A_i=\partial_i{\cal A}(v)\), \(A_{ij}=\partial_i\partial_j{\cal A}(v)\). Local Taylor expansion, (10)–(11), and the third moment give
\[
 [h]L=g^2\left[\sum_i\mu_i\langle A_i\rangle_{*,\chi}
                  +\tfrac12\sum_{i,j}K_{ij}\langle A_{ij}\rangle_{*,\chi}\right]
              +O(g^3).
\]
For a local coefficient, the order-three Taylor bound on the inner ball extends to a uniform multiple of \(\|w\|_{\rm loc}^3\) on its compact complement by the nonzero threshold. To compute the second coefficient, write \({\cal A}=\sum_a d_a(u)P_a\) as original local quadratic labels, with \(d_a(v)=0\). The exact cumulant is
\[
 2[h^2]L=\sum_{a,b}\operatorname{Cov}_{\rm g}(d_a,d_b)
                                   \langle P_aP_b\rangle_{*,\chi}
        +\sum_{a,b}(\mathbb E_{\rm g}d_a)(\mathbb E_{\rm g}d_b)
                                   \langle P_a;P_b\rangle^T_{*,\chi}.
\]
Expand each \(d_a\) to first order in \(w\); its remainder divided by \(g^2\) satisfies (8). Hence (8) and (10) yield a leading covariance obtained by pairing the linear parts with \(g^2 K\), and an error \(O(g^3e^{-c d(a,b)})\). The means in the second sum are \(O(g^2)\), and its fermionic cumulant requires a crossed deterministic contraction. Thus
\[
 [h^2]L=\tfrac{g^2}{2}\sum_{i,j}K_{ij}\langle A_i A_j\rangle_{*,\chi}+O(g^3).
\]

These errors are in a connected rooted norm at retained radius two. Use the support of each local original label and shortest terminal-cell paths for the deterministic covariance and shift, both exponentially decaying by the finite-range reference expansion. For two labels add the connecting path paid by the gauge covariance in the first sum and its error, or by the crossed reference contraction in the second. Each term uses at most four deterministic contraction or shift factors. For a prescribed root in the connected union, an initial label is within the total length of the paths plus the fixed original support radius. Counts of initial labels and endpoints at that length are polynomial on the four-dimensional cover, of fixed degree. The union cardinality is bounded by total length plus a fixed constant. Decreasing the rooted exponent leaves a summable bound and pays roots on the paths and periodic quotients. The same support construction handles the one-label Taylor errors.

Consequently
\[
 \begin{split}
 L(1,\chi)&=g^2{\cal C}_2(\chi)+O(g^3),\\
 {\cal C}_2(\chi)&=\sum_i\mu_i\langle A_i\rangle_{*,\chi}
   +\tfrac12\sum_{i,j}K_{ij}
      [\langle A_{ij}\rangle_{*,\chi}+\langle A_i A_j\rangle_{*,\chi}].
 \end{split}                                                     \tag{12}
\]
The leading correction has degree at most four. The complete normalized retained-source log differs from its exact stationary Gaussian by \(g^2[{\cal C}_2(\chi)-{\cal C}_2(0)]+O(g^3)\). For the scalar, write \(R_*=M_*^{-1}\), \(M_i=\partial_iM(v)\), and \(M_{ij}=\partial_i\partial_jM(v)\). The oriented reference Pfaffian gives
\[
 {\cal C}_2(0)=\tfrac12\operatorname{Tr}
   \left(R_*\left[\sum_i\mu_i M_i+\tfrac12\sum_{i,j}K_{ij}M_{ij}\right]\right)
 +\tfrac18\sum_{i,j}K_{ij}
   [\operatorname{Tr}(R_*M_i)\operatorname{Tr}(R_*M_j)
                     -2\operatorname{Tr}(R_*M_iR_*M_j)] .
\]
The linear expectation is \(\operatorname{Tr}(R_*M_i)/2\) and the two-insertion cumulant is \(-\operatorname{Tr}(R_*M_iR_*M_j)/2\), by differentiating the positive local Pfaffian branch. The \(K\) path makes the product of traces connected in this coefficient representation. The scalar bound is rooted and therefore extensive. All estimates are at fixed depth and real retained field; the conclusion gives neither a fixed positive coarse Taylor radius as \(g\) tends to zero nor physical critical source normalization.

The same correction admits any fixed number of mass derivatives, on a uniform smaller mass neighborhood of the stated real interval. The gauge center, \(G,J,H,\mu\), and the law \(\mathbb E_{\rm g}\) are mass independent. In the internal matrix, \(m\) adds only the fixed fine-slot identity projection, so \(M(U,m)-M(U_*,m)\) is also mass independent. The common accretivity gap at the real reference gives a common complex mass disk about every admitted real \(m\), on which \(M_*^{-1}\), the finite whitening and its errors, and the shift have the same uniform estimates. Their supports can be chosen independently of the new complex coordinate. The marked proof, Wick contractions and error bounds therefore apply holomorphically throughout these disks. Cauchy's coefficient formula on a smaller disk gives the same \(O(g^3)\) rooted remainder after each fixed mass derivative. Equivalently it gives the absolute complex mass Taylor coefficient norm at a fixed smaller radius. No derivative of a rough inverse is involved.


## Evaluation and scope

Run `python3 -I -B verify_history_first_correction.py`. The exact rational replay integrates a correlated two-coordinate Gaussian and all four internal Grassmann generators independently of formula (12). It checks every one of the 16 external coefficients, with scalar \(-2879/1656\) and nonzero complete quartic \(8892772/9641025\). The replay checks the Berezin and Gaussian arithmetic. Its finite fixture does not substitute for the actual Wilson history or for the uniform estimates.

This is Wilson–Majorana C15 analysis under [Issue 119][issue] and [Stage 45][stage]. Human operator liukn-thp. An OpenAI Codex research agent derived and checked the first correction. A separate OpenAI Codex agent reviewed the local tag cutoff, weighted covariance, scalar trace, auxiliary-mark radius and exact finite replay. The input is main 1393f147044ca7e3357b55e805cbdd4beca172c6 with PR 189 at b6280b6573905014680c3f9149aee7f08199d6c7. The fixed-depth coefficient theorem leaves the physical critical and repeated-scale requirements open. The canonical score is 40/100.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
