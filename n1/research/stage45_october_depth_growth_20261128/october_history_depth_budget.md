# Explicit depth bounds for the joint October history

Use the actual compact tagged ratio-three October kernels, the original thermal Wilson–Majorana input, and all exact normalized Majorana pins of [the joint-composition proof][history]. Assume that the coefficients of the fine Wilson gauge action and each October penalty, after taking a common factor \(g^{-2}\), lie in a prescribed compact subinterval of \((0,\infty)\). Also assume each Majorana penalty \(a_j\) lies in a prescribed compact subinterval of \((0,\infty)\). These intervals are uniform in the depth. The conclusions below track the deterioration of the joint-history proof, with no change to the physical polynomial or any compact field domain.

There is an absolute \(C>0\) depending on those intervals and on the fixed ratio-three kernels, such that the fixed-depth composition estimate can be applied at every integer depth \(k\ge2\) with
\[
 0<g\le e^{-Ck},\qquad |m|\le e^{-Ck},\qquad
 \delta=\sup_p d(V_p,I)\le e^{-Ck}.                            \tag{1}
\]
The connected exponent, original-source radius and coefficient of the terminal Pauli radius \(g\) can all be chosen at least \(e^{-Ck}\) after increasing \(C\). The bound on the normalized complete connected source logarithm is at most \(e^{Ck}\), at retained Grassmann radius two. The scalar nonvanishing and real positivity argument in [the joint proof][history] is unchanged. In particular the theorem can be used for a growing number \(k\le C^{-1}\log(1/g)\) of exact blocks, with decreasing norm parameters. This is not a depth-uniform RG input class.

## 1. Gauge history stability with explicit constants

Let \(U_j^0=E_j(V)\exp(iv_j)\), \(w_j=\|u_j-v_j\|_2\), \(D=\delta+\|v\|_\infty\), \(s_j=\|\Delta F_j\|_2\), and \(x_j=\|\Delta X_j\|_2\), in the notation of the [relative gauge proof][gauge]. The \(2\)-norms are over the links or plaquettes on their own lattice scale. The two one-step bounds have a common constant \(A\ge2\) independent of \(j,k\):
\[
  s_{j+1}\le A(s_j+x_j+D(w_j+w_{j+1})),\qquad
  w_j\le A(s_j+x_j+w_{j+1}+D w_j),\qquad w_k=0 .
\]
Indeed the thin fill, predictions, and centered root-to-root word comparisons occur on fixed ratio-three supports. Each link or face on either of two adjacent scales participates in a uniformly bounded number of such supports. When flattening a support of fixed diameter at level \(j\), it meets a bounded box of terminal cells even as \(k-j\) grows, and the coarse word fill uses a uniform number of terminal plaquettes. All derivative neighborhoods and compact complementary-branch bounds in that one-step proof are therefore uniform across levels. The stationary baseline defect bound is \(O(D)\) with the same property.

If \(AD\le1/2\), the second inequality can be iterated backwards with factor \(2A\) at each step. The first can be iterated forwards with factor \(A\). Let \(W_1=\sum_{j<k}w_j\) and \(X_2=(\sum_{j<k}x_j^2)^{1/2}\). Summing the forwards bounds costs at most
\[
 k A^k(s_0+\sqrt{k}\,X_2+2D W_1).
\]
Summing the backwards bounds costs at most \(k(2A)^k\) times the resulting sum plus the corresponding \(x_j\) sum. Thus a fixed \(B>1\) gives
\[
 W_1\le B^k(s_0+X_2+D W_1).
\]
Enlarging \(B\) absorbs all polynomial factors of \(k\). For \(D\le B^{-k}/2\) it follows that
\[
 s_0^2+\sum_{j<k}x_j^2\ge c B^{-2k}\sum_{j<k}w_j^2.             \tag{2}
\]

At the coherent point \(v=0\) use the linearized form of (2). The squared terms in the gauge Hessian cost at least \(cB^{-2k}\). Terms with a second derivative of a defect cost \(C\delta\) in the Hessian quadratic form because each defect is \(O(\delta)\) and each angle lies in only a bounded number of actual supports. All the gauge coefficients are bounded by assumption. Thus for \(\delta\le c'B^{-2k}\) the Hessian \(H_0=G''_{\rm sm}(0)\) has lower spectral bound \(c''B^{-2k}\). Its upper spectral bound is uniform in \(k\), since every row has bounded absolute sums at its own and adjacent scales. On the common small smooth chart, the Lipschitz bound for the Hessian in absolute row norm is also uniform by bounded incidence and the uniform finite-patch third derivatives.

When the angles are grouped in terminal cells, \(H_0\) has fixed cell range independent of \(k\). The number \(d_k\) of real angle coordinates in one terminal cell is at most \(C\,3^{4k}\), counting the geometric sum over all nested levels. If \(\lambda\) is a fixed upper spectral bound, \(X_0=I-H_0/\lambda\) has operator norm \(q_0\le1-cB^{-2k}\). For one of its rows, the number of possible endpoints of \(X_0^n\) is at most \(C d_k (1+n)^4\), including periodic identifications. By Cauchy–Schwarz in that row, its absolute sum is at most \(C\sqrt{d_k}(1+n)^2q_0^n\). Summing the Neumann series gives
\[
 \|H_0^{-1}\|_{\infty\to\infty}
       \le C\sqrt{d_k}(1-q_0)^{-3}\le e^{C_1 k}.                \tag{3}
\]
The initial gradient satisfies \(\|\nabla G_{\rm sm}(0)\|_\infty\le C\delta\) at uniform incidence. With \(A_k=e^{C_1 k}\), the usual fixed-Hessian contraction on the ball of radius \(2C A_k\delta\) solves \(\nabla G_{\rm sm}(v)=0\) provided \(\delta\le c A_k^{-2}\) and the radius stays inside the small smooth chart. Then \(\|v\|_\infty\le C A_k\delta\). Increase the exponent in (1) to guarantee \(D=\delta+\|v\|_\infty\le c B^{-2k}\). The exact tagwise relative quadratic argument now uses (2); its total nonlinear correction costs \(C D\sum w_j^2\) by the same uniform incidences. This proves on the entire original compact principal domain
\[
 e^{-C_2k}\sum_{j<k}w_j^2
      \ \le\ G_{\rm tag}(v+w)-G_{\rm sm}(v)\
      \le C_2\sum_{j<k}w_j^2 .                                \tag{4}
\]
Both endpoints apply before averaging the bond tags, and the lower bound after summing the bond tags holds for every site tag. The stationary Hessian has the same spectral bounds by restriction to its smooth chart.

## 2. Quantitative stationary Majorana gap

At the coherent staircase, put \(L=3^k\), \(\psi_k=0\), and \(d_j=\psi_{j+1}-Q_j\psi_j\). The fine within-cell Wilson energy and the normalized terminal average give
\[
 \|\psi_0\|^2\le C L^2\langle\psi_0,W(E_0)\psi_0\rangle
                  +\|Q_{k-1}\cdots Q_0\psi_0\|^2 .
\]
This is the free-boundary cube Poincaré inequality with side \(L\). The spin seam can be placed on the common terminal boundary, where it does not enter this within-cell inequality. Since each \(Q_j\) is contractive, the last squared term is at most \(k\sum_j\|d_j\|^2\) by the telescoping recurrence leading to \(\psi_k=0\). Also
\(\sum_{j<k}\|\psi_j\|^2\le2k\|\psi_0\|^2+2k^2\sum_j\|d_j\|^2\).
The Hermitian part of the original joint Majorana precision at mass zero therefore has a gap at least \(c/(kL^2+k^2)\). A change of fine Wilson links, block paths and pin variables by \(\|v\|_\infty\) changes the full operator in norm by at most \(C\|v\|_\infty\), because its row and column absolute differences have bounded sum at fixed scale and between adjacent scales. The signed mass contributes at most \(|m|\). Increasing the exponent in (1) leaves an accretivity gap at the actual stationary reference of at least \(e^{-C_3k}\). Its operator norm is uniformly bounded by the same incidence, with each \(a_j\) bounded.

## 3. Parameter accounting in the all-degree expansion

Here are the quantitative choices in the [joint composition][history], using only the preceding scales. Call \(e^{Ck}\) an exponential bound, always allowing \(C\) to increase by a fixed amount depending on the kernel intervals. This convention is used only for the estimates in this section.

The gauge polynomial is built with a fixed spectral upper endpoint and a scalar contraction \(q_{\rm g}\le1-e^{-Ck}\). Its least eigenvalue is uniformly positive, since \(I-H/\lambda\) is nonnegative and the finite inverse square root has positive coefficients including its constant term. Its upper spectral norm has an exponential bound. The fermionic contraction uses \(\lambda_{\rm f}\) of order the squared uniform family norm divided by the accretivity gap. Its contraction is \(q_{\rm f}\le1-e^{-Ck}\) because \(\|I-M_*/\lambda_{\rm f}\|^2\le1-2\gamma_k/\lambda_{\rm f}+\|M_*\|^2/\lambda_{\rm f}^2\). Its scale \(\lambda_{\rm f}\), finite square-root polynomial, finite inverse polynomial and error factors all have at most exponential prefactors.

Both contractions have fixed range in terminal-cell units. The row/column endpoint estimate in (3) applies to either, with no Hermitian condition needed for the fermionic bound. The complete finite polynomial row budgets are exponential. For the tails one can use half the contraction exponent to sum the polynomial endpoint factors and half for the length cutoff. Thus the residual quadratic and source-shift row bounds of the exact substitution are at most
\[
             e^{C_4k}\exp(-n e^{-C_4k})
\]
at degree \(n\), before the polynomial support-placement costs. The inverse and whitening errors are obtained by finite products of bounded row sums and these tails. The same estimates hold for the gauge residual. No inverse on any rough history is used.

Choose \(n=\lceil n_0 B_1^k\rceil\) with \(B_1>e^{C_4}\), and a fixed sufficiently large \(n_0\). All declared labels lie in a \(D_n\le C(1+n)\) ball in terminal cells. There are at most an exponential number of coordinates and original factor types per terminal cell. After support enlargements, the number of placements and overlap incidences are therefore bounded by \(C d_k(1+n)^P\) or a fixed polynomial in those quantities. Each finite-degree transformed short fermion factor has coefficient budget from the fixed local source/quadratic degree and finitely many row budgets, hence at most exponential. Each compact Haar or relative site tag factor has a uniform upper cost per original gauge or site label, and the number of such labels per cell is exponential. The bad overlap degree and size of each radius-\(D_n\) ball are at most \(C(1+n)^4\). In particular every bad exponent prefactor called \(H_n,K_n\) in the joint proof is at most exponential, before the factor \(|B|\) counting its bad centers. The complete bosonic dimension of a cell is at most \(C\,3^{4k}\).

By (4) and the uniformly positive least gauge whitening eigenvalue the collar has a Gaussian lower exponent \(\alpha_k\ge e^{-Ck}\). Select \(b=c(1+n)^{-4}\) uniformly in cell geometry. The threshold squared \(r^2\) sufficient for the connected bad-set sum in the proof is bounded by a fixed constant times
\[
 \alpha_k^{-1}\!\left[1+H_n+K_n+(1+n)^4
             (1+d_k|\log\alpha_k|)+
                \log(2(1+n)^8+C(1+n)^4/b)\right]+2d_k .
\]
The last summand ensures the normalized good probability is at least \(1/2\). The bound reserves the same fixed fraction of the collar exponent for the terminal tilt. Therefore \(r\le e^{Ck}\). With this threshold, all good residual factors, including the additional \(r^2\) cost of the gauge residual, have total rooted norm below \(b/32\) by choosing \(B_1,n_0\) sufficiently large. For clarity, the residual exponential factor is \(\exp[-n_0 (B_1e^{-C_4})^k]\); it dominates every fixed polynomial in \(d_k,n,\alpha_k^{-1}\), including the displayed threshold, uniformly over \(k\ge2\) after adding one fixed prefactor \(n_0\).

The remaining good increments are bounded by \(g(r^3+r)\) times exponential placement and row factors. Thus \(g\le e^{-Ck}\) both puts their supports in the common small smooth chart and bounds their total by \(b/32\). The original-source radius can be set to \(e^{-Ck}\) because the transformed original-source labels include at least one such generator and their complete rooted budget before that radius is exponential. For the terminal Pauli tilt at radius \(c_\zeta g\), the local bound after subtracting the exact stationary tilt is \(C_kc_\zeta\sum_{x\in X_e}|\phi_x|\), with \(C_k\) exponential from the row and incidence bounds. Taking \(c_\zeta=e^{-Ck}\) pays both the good factors and the fixed Young reserve for its bad collar sum. None of these choices affects the prior degree or threshold. The connected theorem then gives the same small relative logarithm as in the joint proof. The extracted deterministic retained Gaussian has a rooted bound at most exponential using its finite degree and the same row/support counts, and the exact scalar prefactors cancel upon division by the output body. This proves the announced quantitative source bounds.

## 4. Why the original coordinates cannot have uniform gaps

The gauge loss is genuine in the unweighted Euclidean coordinates. Fix actual terminal \(V=I\). Consider an auxiliary flat terminal field \(\widetilde V(t)\) with all links in one direction equal to \(\exp(it\sigma_a/2)\) and all others identity. At levels \(j<k\) use the coherent staircase \(E_j(\widetilde V(t))\), while keeping the actual retained field \(I\). Every fine Wilson gauge face and every earlier prediction penalty vanishes: the staircase is flat and each exact smooth prediction is its thin transport on a flat patch. The only cost is the last penalty \(c_{k-1}V_k \operatorname{price}(\exp(it\sigma_a/2))\), where \(V_k\) is the number of terminal cells. Each varied terminal link has \(3^{3(k-j)}\) crossing copies at level \(j\), all outside the nested forests. Thus the squared coordinate norm of the tangent is \(V_k\sum_{r=1}^k3^{3r}\). Since \(\operatorname{price}(\exp(it\sigma_a/2))=t^2/8+O(t^4)\), the Rayleigh quotient gives
\[
      \lambda_{\min}(H_k)
       \le \frac{c_{k-1}}{4\sum_{r=1}^k3^{3r}}
       \le C3^{-3k}.
\]
The calculation uses the actual predictor branch in an arbitrarily small interval about the identity. The top scalar coefficient \(c_{k-1}\) is one of the actual bounded penalty constants. This also forces the degree of the raw binomial whitening. The upper spectral scale \(\lambda\) is bounded below uniformly by the Rayleigh test of a single nonforest fine angle that enters a fine plaquette. If \(\mu_k=\lambda_{\min}(H_k)\), on that spectral value the degree-\(n\) positive binomial whitening has
\[
 T_n^{\rm g}(\mu_k)
   =\lambda^{-1/2}\sum_{\ell=0}^n
           \frac{\binom{2\ell}{\ell}}{4^\ell}(1-\mu_k/\lambda)^\ell
   \le C\sqrt{n+1}.
\]
The inequality follows, for example, from the central binomial bound \(4^{-\ell}\binom{2\ell}{\ell}\le C/\sqrt{\ell+1}\). A whitening residual norm at most \(1/2\) therefore requires
\(\tfrac12\le \mu_k T_n^{\rm g}(\mu_k)^2\le C\mu_k(n+1)\), hence \(n+1\ge c3^{3k}\). This is a quantitative limitation of that raw-coordinate binomial method.

Likewise at identity terminal field and \(m=0\), take a unit fine plane wave with momentum \(p_1=2\pi/L\), \(p_4=\pi/N\), and other components zero, with the original thermal temporal convention. Its normalized \(L\)-cell average vanishes in the first direction. Define \(\psi_{j+1}=Q_j\psi_j\) for every internal level, with \(\psi_k=0\). Then every pin residual is zero. The Hermitian Rayleigh quotient of the joint operator is at most \(C L^{-2}\), since the Wilson shift energy of the plane wave is at most \(C L^{-2}\) and the full internal norm is at least its fine norm. Further, \(M_*\psi=(D_W\psi_0,0,\ldots,0)\), so the smallest singular value is at most \(C L^{-1}\). These are exact low modes of the reference comparison, with their original block and seam placements.

For \(g^2=K_0/\log N\) and admissible divisible periods, (1) permits \(k\) growing as a positive multiple of \(\log\log N\). The estimates concern the exact conditional density and exponentially deteriorating support and source parameters. They do not justify iteration to physical terminal resolution \(3^k\asymp N\), or a depth-uniform bound in the original unweighted coordinates. The physical source normalization, Ward condition, and complete quantitative output-to-input admission remain separate conditions.

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[gauge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189/files
