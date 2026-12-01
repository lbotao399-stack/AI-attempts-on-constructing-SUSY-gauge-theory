# Analytic one-loop scalar of the exact compact reference step

Use the exact centered tagged October step, prescribed compact input \({\cal R}_j\), fixed real intrinsic-curvature base \(V_0\) and notation of [the pressure proof](october_actual_gauge_pressure_matching.md). Write \(u_\star(\zeta)=v+w_\star(\zeta)\) for the analytic stationary fine coordinate with retained field \(V^\zeta\), \(S_{\rm cl}(\zeta)\) for its value, and \(H_\star(\zeta)\) for its fine Hessian in the *frozen real-base* coordinate chart. The local analytic extensions of the Haar ratios at this point define \(J(u_\star(\zeta))\). The analytic logarithm of \(\det H_\star\) is based at the positive real Hessian \(H=H_\star(0)\).

There are \(a,c,g_0,C>0\), uniform in the reference index, volume and admissible real center, such that at \(s=cg\), \(0<g\le g_0\), the exact original gauge scalar obeys
\[
 \log Z_j^{\rm g}(V^\zeta)=
 -\frac{S_{\rm cl}(\zeta)}{g^2}
 +\log C_{\rm ker}(g)
 +d|\Lambda_c|\log(g\sqrt{2\pi})
 +\log J(u_\star(\zeta))
 -\frac12\log\det H_\star(\zeta)
 +{\cal E}_2(\zeta),
 \qquad \|{\cal E}_2\|_{a,s}\le Cg^2.                      \tag{1}
\]
The norm is the absolute Pauli Taylor coefficient norm with exponentially weighted connected supports. The assertion includes the degree-zero pressure per root. A second term \(+\log f(U_\star(\zeta))\) is valid if the positive bare pinned Majorana scalar \(f\) meets the optional assumptions in the pressure proof. This is a fixed-input one-step statement. It applies to real curved terminal bases with arbitrary holonomies.

## Uniform second derivative of the compact interpolation

Use exactly the globally stable real interpolation of the pressure proof, including the extension of principal coordinates, original normalized bond probability sums, interpolated Haar indicators and site likelihoods, and the analytic static and common linear terminal terms. Keep the same Gaussian reserve. In a \(\theta\)-dependent factor use the polynomial
\[
 F+\frac{t_*}{g}\partial_\theta F
        +\frac{t_*^2}{2g^2}\partial_\theta^2F
\]
in place of the linear mark. These are derivatives of the factor itself. Haar indicators and site weights remain valid even when one of those factors is zero. For a real long gauge exponential the marker is multiplication by
\(1-t_*\Phi_Y/g+t_*^2\Phi_Y^2/(2g^2)\). With the same auxiliary circle \(|z_Y|=\epsilon_Y^{-1/2}\), its Mayer increment has the elementary majorant
\[
 e^{(1+|z_Y|)|\Phi_Y|}
 \left(1+|z_Yt_*|\,|\Phi_Y|/g
          +|z_Yt_*^2|\,|\Phi_Y|^2/(2g^2)\right).
\]
Put \(P_Y=\sum_{x\in Y}|\phi_x|^3\). For arbitrary \(a',b'\ge0\),
\[
 \log(1+a'P_Y+b'P_Y^2)
 \le C((a')^{2/3}+(b')^{1/3})\,P_Y^{2/3}
 \le C((a')^{2/3}+(b')^{1/3})\sum_{x\in Y}|\phi_x|^2 .
\]
This follows by bounding by \((1+a'P_Y)(1+b'P_Y^2)\) and using the scalar bound on \(\log(1+t)\) for each power. The circle therefore costs a row tail bounded by
\[
 C\big(\epsilon_Y+\sqrt{\epsilon_Y}
          +|t_*|^{2/3}(\epsilon_Y^{1/3}+\sqrt{\epsilon_Y})\big),
\]
and still pays \(\sqrt{\epsilon_Y}\) on extraction. A short quadratic-mark bond factor is bounded by taking its exact positive normalized probability sum on the real unmarked weights and bounding each individual tagged polynomial on the same local support. Formula (4) of the pressure proof adds degree two to the cubic mark. The corresponding squared mark has degrees at most six. Each such factor has the same Gaussian reserve bound with a fixed local constant and a coefficient tending to zero with the \(|t_*|\) radius. The optional positive Pfaffian fluctuation marks have degree one, or degree two after squaring, and fit the same bound. Haar and site factors have identically zero second derivatives. No positivity of the marked polynomial is needed. The positive gauge exponent used in the bad collar estimate is that of the undeformed interpolation at \(t_*=\zeta=0\). Each polynomial multiplier is bounded in absolute coefficient norm before it spends the indicated Gaussian reserve.

The fixed truncation, bad threshold, Pauli radius \(c g\) and uniform scalar radius \(\tau>0\) can therefore be chosen in the same order as in the pressure proof. With the quadratic marks the connected logarithm remains uniformly bounded in the complete \((s,\tau)\) norm for all real \(\theta\in[0,1]\). The second marked coefficient of this logarithm is \(\partial_\theta^2\log I_\theta(\zeta)/(2g^2)\) by exact coefficient extraction, including coincident derivatives on the same factor. The absolute Gaussian bound gives differentiation of the integrals, and the rooted coefficient bound gives uniform integrated estimates. In particular
\[
 \log I_1(\zeta)=\log I_0(\zeta)
              +\partial_\theta\log I_\theta(\zeta)|_{\theta=0}
              +O_{a,s}(g^2).                              \tag{2}
\]

## Termwise Gaussian expectation at the analytic source

Let \(\ell(\zeta)\) be the exact common fine-linear force after extracting the static terminal penalty difference, and put \(m(\zeta)=-H^{-1}\ell(\zeta)\). At \(\theta=0\) the normalized Gaussian moments in \(w\) have mean \(m\) and covariance \(g^2H^{-1}\). They are understood by normalized insertion of the analytic linear source in the real Gaussian, including when the inserted function is only measurable. For polynomial insertions the usual finite Wick moments follow by differentiating the entire Gaussian exponential. For the measurable local remainders the following connected-support bound gives justification at the full Pauli radius.

Use the scaled real coordinates \(\phi\) of the pressure proof. Their covariance \(C_\phi=(T^THT)^{-1}\) has a uniform positive spectral interval and uniform exponential rows, and their analytic mean is \(\mu=T^{-1} m/g\). The coefficients of \(\mu_i\) have connected supports rooted at \(i\), with total exponentially weighted anchor rows and incidence at every cell at most \(C c\). Indeed the original force is a sum of bounded local marked bonds. Expand \(H^{-1}\) by its supported inverse construction, and \(T^{-1}\) by the uniformly gapped finite-range matrix construction. Multiplication joins supports at one shared index. Alternatively for these frozen real matrices one may join the index pairs by shortest paths. Their uniform exponential rows and columns and polynomial placement incidence pay the intermediate path cells.

For a function \(F_Y(\phi_Y)\) on a finite declared support \(Y\), the normalized Gaussian expectation with the linear source is exactly
\[
 \int F_Y(x)\exp\!\left(b_Y^T x
             -\tfrac12 b_Y^T C_Y b_Y\right)\,d\gamma_{C_Y}(x),
 \qquad C_Y=(C_\phi)_{YY},\qquad b_Y=C_Y^{-1}\mu_Y .          \tag{3}
\]
For real linear sources this is the marginal formula for a tilted Gaussian. Both sides have converging entire Gaussian integrals for any finite-volume complex source and bounded-polynomial insertion, and hence agree by analytic continuation. No continuation or contour deformation is taken inside \(F_Y\). Every principal covariance \(C_Y\) has the same gap and uniform exponential rows. The inverse inherits uniform absolute rows by diagonal distance conjugation and the uniform spectral gap, followed by polynomial lattice volume counting, irrespective of the shape of \(Y\). It follows that the exponent in (3) has weighted coefficient norm bounded by
\(C c\sum_{x\in Y}|x_x|+C c^2|Y|\), after taking all new supports and joining them to \(Y\) at the row anchors of \(\mu\).

Suppose \(\|F_Y(x)\|_s\le g^2 \epsilon_Y(1+\sum_{x\in Y}|x_x|^k)\) for a fixed \(k\) and a family with an exponential margin in its rooted weights. This covers the remainders below. Gaussian integration with the just stated exponent gives a bound by \(C g^2\epsilon_Y\,\operatorname{poly}(|Y|)e^{C(c+c^2)|Y|}\) in the weighted coefficient norm rooted at \(Y\). One proof is Cauchy–Schwarz for the polynomial and \(\exp[\widetilde C c\sum_{x\in Y}|x_x|]\le \exp[\widetilde C c(|Y|+\sum_{x\in Y}|x_x|^2)]\). The spectral upper bound for every \(C_Y\) gives the integrated exponential moment. To include a prescribed root outside \(Y\), charge one attached mean atom containing that root. Taking the complete coefficient norm of the exponential with such a tagged factor costs at most its ordinary exponential majorant times the sum of the exponent terms containing that root in an attached mean atom. In its linear term that extra sum is at most
\[
 \sum_{i,j\in Y}|(C_Y^{-1})_{ij}|\,|x_i|\,u_{j,x_0},
\]
where \(u_{j,x_0}\) is the weighted coefficient sum of the mean atoms at \(j\) containing the root \(x_0\). The analogous quadratic contribution has \(|x_i|\) replaced by a uniform \(O(c)\) after summing the other mean atom. The sum of \(u_{j,x_0}\) over \(j\) is uniform, and the inserted \(|x_i|\) only raises the finite Gaussian moment degree. For every fixed \(j\), the sum of the rooted \(\epsilon_Y\) over \(Y\ni j\) is uniformly finite, including the polynomial in \(|Y|\) and the small exponential \(e^{C(c+c^2)|Y|}\) just used. An attachment inside \(Y\) has already been counted. Thus (3) maps such remainder families into rooted \(O_{a,s}(g^2)\) families. The same proof permits the field and \(\zeta\) dependencies of the local \(F_Y\) to share supports.

## Evaluating the first interpolation derivative

Set \(G_3=D_u^3G_{\rm sm}(v;V_0)\), a symmetric trilinear form, and
\[
 B_\zeta=D_u^2\big(G_{\rm sm}(u;V^\zeta)
                         -G_{\rm sm}(u;V_0)\big)|_{u=v}.
\]
Both have literal exponentially summable supports, and \(B_\zeta\) has marked norm \(O(s)\). At \(\theta=0\), the contribution of all gauge \(\Phi_Y\) and marked bond \(R_{e,t}\) to \(\partial_\theta\log I_\theta\) is
\[
 -g^{-2}\left\langle
        \frac16G_3[w,w,w]+\frac12B_\zeta[w,w]
                   \right\rangle_{\ell}+O_{a,s}(g^2).      \tag{4}
\]
For a smooth compact path atom the third-order Taylor residual is bounded by its exponential coefficient times a polynomial in the support length times \((\sum|w_e|)^4\). The clipped extension and subtracted terms have the same fourth-power bound outside the fixed chart, by multiplying their lower powers by a constant when some variation exceeds the fixed margin. On a rough bond the compact expression and its polynomial also obey that bound by the fixed threshold. For the marked bond use the full analytic Hessian of the exact terminal price difference and its absolute marked remainder \(C s(\sum|w_e|)^3\), with the same threshold extension. At the unscaled level the common subtracted derivative and polynomial are independent of the tags. Thus normalized summation of the tags leaves the polynomials in (4) exactly. The division by \(g^2\) and \(s=cg\) give the remainders of (3) after whitening. The derivative of the added quadratic extension cost is supported only outside the fixed margin and consequently has the same fourth-order bound.

The normalized site-tag derivative averages to zero at \(\theta=0\) since its factor \(P_x-1\) has zero mean under the independent uniform tag. The hard Haar derivative \(h_e-1\) has linear part \(D\log J_e(v_e)[w_e]\) with a uniform global second-power error. Inside the margin this is ordinary Taylor expansion, and outside it follows from bounded \(h_e\), bounded derivative and the fixed threshold. Its Gaussian contribution is consequently \(D\log J(v)[m]+O_{a,s}(g^2)\). In the optional Pfaffian case the same reasoning with its exact compact first-derivative atoms gives \(D\log f(U(v))[m]+O_{a,s}(g^2)\) after its extracted baseline. Formula (3) bounds the corresponding measurable remainders.

Tracing the covariance in (4) yields
\[
 -\frac{G_3[m,m,m]}{6g^2}
 -\frac{B_\zeta[m,m]}{2g^2}
 -\frac12\operatorname{Tr}\bigl[H^{-1}
          (G_3[m,\cdot,\cdot]+B_\zeta)\bigr].
\]
The trace terms are supported closed products with terms joined at matrix indices. Their local sums are absolute in the rooted norm. Quadratic completion for \(\log I_0\) contributes \(\ell^TH^{-1}\ell/(2g^2)\), together with its exact real Gaussian normalization.

## Matching the analytic stationary determinants

In the same frozen coordinates the supported inverse and analytic contraction of the actual classical proof give \(w_\star=m+O_{a,s}(s^2)\). Expanding the classical value at \(v\) and using \(\ell+Hm=0\) gives
\[
 \begin{aligned}
 S_{\rm cl}(\zeta)
 &=G_*+\mathcal T(\zeta)-\tfrac12\ell^TH^{-1}\ell
      +\tfrac16G_3[m,m,m]+\tfrac12B_\zeta[m,m]
      +O_{a,s}(s^4),\\
 H_\star(\zeta)
 &=H+G_3[m,\cdot,\cdot]+B_\zeta+O_{a,s}(s^2).
 \end{aligned}
\]
For the value, the quadratic expression changes by \(O(s^4)\) when replacing \(m\) by \(w_\star\) because \(m\) is its stationary point. The additional cubic and marked quadratic expressions have the same error. Quartic and higher analytic remainders are summable by the curved support calculus. The trace-log series of \(I+H^{-1}(H_\star-H)\) gives
\[
 \log\det H_\star-\log\det H
 =\operatorname{Tr}\bigl[H^{-1}
          (G_3[m,\cdot,\cdot]+B_\zeta)\bigr]+O_{a,s}(s^2).
\]
The product support and trace rooting are the same as for (4). The real Jacobian \(\log J(v)\) and its marked first derivative combine to \(\log J(u_\star(\zeta))\) with rooted \(O(s^2)\) error. The identical calculation holds for the optional scalar \(\log f\).

Restore the original Haar factors, the finite whitening Jacobian, the exact static marked tilt and the original bond normalizers to (2). All deterministic terms match (1). The remaining errors are \(O_{a,s}(g^2+s^2+s^4/g^2)=O_{a,s}(g^2)\) at \(s=cg\). In particular the complete partition with zero marks has a volume-uniform rooted \(O(g^2)\) error after the exact stationary Gaussian scalar. On the \(O(g)\)-curvature cone the earlier cubic classical compensation still gives only \(O(g)\) for the quotient using \({\cal R}_{j+1}\) alone. Equation (1) isolates the analytic one-loop contribution and the sharper error after retaining the actual classical value.
