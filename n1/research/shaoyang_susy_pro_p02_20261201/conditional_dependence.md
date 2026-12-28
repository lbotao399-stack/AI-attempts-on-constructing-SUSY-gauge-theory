# Actual positive-mass conditional dependence after full Majorana integration

Author: `/root/conditional_cancellation`, OpenAI ChatGPT, GPT-6 Astra Pro.
Human operator: Guo Shaoyang. Bounded P02 supplier; original B08 owner unchanged.
Inputs: main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; PR #247 `6cdea086509eac8902e4d9802f6fa7638901c949`; PR #223 `c9db87beb60f435f279905616445aeb4fd897132`.
This result does not give a sign of the original B08 numerator.

## 1. Actual law, locality and conventions

Retain all original periodic SU(2) links, all four spinor and three adjoint-color components, and the temporal antiperiodic seam. Write

\[
D_m=(4+m)I-H,\qquad H=\sum_{\mu=0}^3 H_\mu,
\quad H_\mu=P_\mu^-T_\mu+P_\mu^+T_\mu^\dagger,
\quad P_\mu^\pm=(I\pm\gamma_\mu)/2.
\]

Here each adjoint covariant shift is unitary and commutes with the spin projections. Thus each \(H_\mu\) is unitary and \(\|H\|\le4\). For every strictly positive original bare mass, every original gauge history has \(D_m\) invertible. The original normalized Majorana integral is \(\pi_m(U)=\operatorname{Pf}(CD_m(U))/\operatorname{Pf}(C)\). Its positive-mass theorem gives the actual gauge probability

\[
 d\mu_m(U)=Z_m^{-1}e^{-\beta\sum_p(1-\operatorname{tr}_{\bf2}U_p/2)}\pi_m(U)\,dH(U),\qquad m>0.
\]

The ratio \(\pi_m\) is real and positive in the original orientation by the positive-mass theorem; no absolute value is substituted. The constant \(\operatorname{Pf}(C)\) is retained, including at odd admitted N. The original cap remains \(0<m\le1/2592\) for B08 applications. Its positive normalizer on a larger signed mass interval would not suffice for this argument.

For site sets A,B, let d(A,B) be their periodic nearest-neighbor graph distance, with all spin/color modes in the corresponding projections. The exact finite-propagation Neumann estimate is

\[
\boxed{\|P_A D_m^{-1}P_B\|\le m^{-1}r_m^{d(A,B)},\qquad r_m=\frac4{4+m}.}\tag{1}
\]

Indeed \(P_AH^nP_B=0\) for \(n<d\), so the sum of the remaining operator norms is \((4+m)^{-1}\sum_{n\ge d}r_m^n=m^{-1}r_m^d\). This is uniform in all links, volume and the seam.

For source regions separated in time there is a stronger directional estimate. Define \(A_m=(4+m)I-\sum_{j=1}^3H_j\). It is block diagonal in time, with \(\|A_m^{-1}\|\le(1+m)^{-1}\), while H0 is unitary. In
\(D_m^{-1}=\sum_{n\ge0}(A_m^{-1}H_0)^nA_m^{-1}\), every H0 changes time by one and every inverse A_m preserves it. Thus, with periodic temporal support distance d0,

\[
\boxed{\|P_A D_m^{-1}P_B\|\le m^{-1}q_m^{d_0},\qquad q_m=(1+m)^{-1}.}\tag{1a}
\]

This is the geometric tail \(\sum_{n\ge d_0}q_m^{n+1}=q_m^{d_0}/m\). No commutation of A_m with a spin projector is used; all spatial gauge dependence remains in its exact inverse. The antiperiodic seam does not change H0's unitarity.

For an independently oriented link e, take a unit-color left Haar derivative in the normalization \(T_a=-i\sigma_a/2\). Its adjoint generator has rank two and norm one. The forward and backward Wilson derivatives are spin-projected site blocks, each rank at most four. Hence

\[
D_e=P_eD_eP_e,\qquad \operatorname{rank}D_e\le8,\qquad \|D_e\|\le1,\qquad\|D_e\|_1\le8.\tag{2}
\]

Here P_e projects onto the two endpoint sites, and the reverse hopping orientation is part of the same original link variable. Both hopping blocks are retained.

A finite change of one link obeys the corresponding rank-eight bound \(\operatorname{rank}\Delta D\le8\), \(\|\Delta D\|\le2\): the difference of two SO(3) rotations has rank at most two, for each of the two original projected hopping blocks. The determinant identity and its reverse therefore give the volume-independent ratio

\[
\boxed{(1+2/m)^{-4}\le\pi_m(U')/\pi_m(U)\le(1+2/m)^4}\tag{2a}
\]

when U and U' differ at only that link. Indeed \(\det D'/\det D=\det(I+D^{-1}\Delta D)\), at most eight eigenvalues differ from one, each has modulus at most \(1+2/m\), and the positive Pfaffian ratio is the positive square root. Reverse the pair to get the lower bound. This controls a conditional vacuum weight; it does not compare source-inserted ratios.

## 2. Two traversals in the vacuum conditional score

Let \(\Phi_m(U)=\log\pi_m(U)\). At distinct links e,f the Wilson matrix has no mixed derivative. Thus

\[
\partial_e\partial_f\Phi_m
=-\tfrac12\operatorname{Tr}(D_m^{-1}D_eD_m^{-1}D_f).
\]

The trace localizes to the endpoint supports. Applying (1) twice and (2) once gives

\[
\boxed{|\partial_e\partial_f\Phi_m|\le\frac4{m^2}r_m^{2d(e,f)}.}\tag{3}
\]

The trace bound is a rank-eight bound, not a trace over \(12N^4\) arbitrary coordinates. The result uses no gauge-action expansion. Equation (1a) gives the stronger right side \(4m^{-2}q_m^{2d_0(e,f)}\) when temporal separation is available.

Let E and F be disjoint finite sets of independently oriented links. Assume no Wilson plaquette contains a link from both E and F, and put \(d=\min_{e\in E,f\in F}d(e,f)\). Condition on every other original link, denoted \(\omega\), without integrating or modifying it. The actual strictly positive conditional density \(w_\omega(u,v)\) of \((U_E,U_F)\) satisfies

\[
\left|\log\frac{w_\omega(u,v)w_\omega(u',v')}{w_\omega(u,v')w_\omega(u',v)}\right|
\le\epsilon_{E,F}(m),\qquad
\boxed{\epsilon_{E,F}(m)=\frac{4\pi^2|E||F|}{m^2}r_m^{2d}.}\tag{4}
\]

Proof. The Wilson action has the exact decomposition \(S_E(u;\omega)+S_F(v;\omega)+S_{\rm ext}(\omega)\), so all its terms cancel in this four-point ratio. The conditional normalizer cancels too. Only the Pfaffian mixed increment remains. The Pfaffian is invariant under the center sign of each original link independently, since it depends only on the adjoint links. Its four arguments may therefore use representatives whose SO(3) rotation distances are at most pi. Integrate (3) over the two simultaneous paths, summing the \(|E||F|\) pairs of tangent derivatives. The path is applied only to the Pfaffian after the Wilson factor has canceled. All physical center lifts remain in the conditional law; none is deleted or reweighted. For temporally separated blocks, the same proof gives the smaller bound \(\epsilon_{E,F}=4\pi^2|E||F|m^{-2}q_m^{2d_0}\). Either proved bound may be used below.

## 3. Sharp integrated covariance consequence

Set \(\tau=\tanh(\epsilon_{E,F}/4)\). At fixed exterior \(\omega\), the following bound concerns real observables exclusive to their stated link sets:

\[
\boxed{|\operatorname{Cov}_{\mu_m(\cdot\mid\omega)}(f(U_E),g(U_F))|
\le\tau\sqrt{\operatorname{Var}_{\omega}f\;\operatorname{Var}_{\omega}g}.}\tag{5}
\]

It holds for all square-integrable f,g. There is no unsewn source square in the denominator.

An elementary proof of the sharp coefficient proceeds in two steps. First, (4) bounds the likelihood-ratio range of either conditional kernel at two inputs by a factor \(e^\epsilon\). If a normalized ratio R lies in [a,b], its total variation distance obeys

\[
\tfrac12\mathbb E|R-1|\le\frac{(b-1)(1-a)}{b-a}
\le\frac{\sqrt{b/a}-1}{\sqrt{b/a}+1}\le\tanh(\epsilon/4).
\]

Thus both forward and reverse conditional kernels contract oscillation by tau. Second, write \(K:L^2(U_F)\to L^2(U_E)\) for conditional expectation and K* for its reverse. On the mean-zero subspace \(T=KK^*\) is positive selfadjoint. For bounded mean-zero h,

\[
\|T^n h\|_2\le\|T^n h\|_\infty\le\operatorname{osc}(T^nh)
\le\tau^{2n}\operatorname{osc}(h).
\]

The spectral theorem forces the spectral support of every such h to lie in [0,tau^2]. Bounded functions are dense in L2, hence \(\|K\|_{1^\perp}\le\tau\). Cauchy-Schwarz then gives (5). If epsilon=0, the conditional law is exactly a product and the same statement follows directly. A two-state kernel with positive weights \(\left(\begin{smallmatrix}k&1\\1&k\end{smallmatrix}\right)\) saturates (5): its cross-ratio diameter is \(2\log k\), and its maximal correlation is \((k-1)/(k+1)=\tanh(\epsilon/4)\). This fixture checks the constant, not the physical gauge integral.

The simpler bounded-observable version also follows directly:

\[
|\operatorname{Cov}_\omega(f,g)|\le\tfrac14\operatorname{osc}(f)\operatorname{osc}(g)\tanh(\epsilon/4).
\]

## 4. Quantified positive endpoint domain

At the original endpoint \(m_+=1/2592\), \(q_{m_+}=2592/2593\). For two single links with temporal support distance \(d_0\ge N/3-4\), every admitted \(N\ge116652\) satisfies

\[
\tau<10^{-5}.\tag{6}
\]

A larger actual choice contains the full gauge-coefficient support of the original c, s and tau readouts near both source slices, including temporal clover leaves of the shifted currents. Let E contain all original links with both endpoints in the five-slice slab t-2 through t+2, and F those with both endpoints in the slab -2 through 2; keep the periodic interpretation. Each contains exactly \(19N^3\) links: \(15N^3\) spatial links and \(4N^3\) temporal links. Their endpoint supports have distance \(d=t-4=N/3-4\). They share no plaquette at \(N\ge36\). For every admitted \(N\ge466572\),

\[
\tau<10^{-7}.\tag{7}
\]

These are quantitative conditional-dependence bounds at an actual positive B08 mass and original coupling \(\beta=4\log N\). They do not evaluate the B08 endpoint numerator. The proof is independent of beta because the relevant conditional gauge cross term cancels exactly; every plaquette involving the exterior stays in its proper one-block factor.

The exact verifier uses \(\pi<22/7\) and the first five binomial terms of \((1+1/2592)^{2592}\), whose rational sum exceeds \(100/37\). Thus \((2592/2593)^{2592}<37/100\). For (6), \(2d_0\ge30\cdot2592\); for (7), \(2d_0\ge120\cdot2592\). It checks the stated rational inequalities without floating-point arithmetic or huge integer powers. The bound \(N^6q^{2(N/3-4)}\) decreases for \(N>9\cdot2593\), since \(\log q\le-1/2593\); hence the second threshold holds for all larger admitted periods, not just its initial value. The verifier also retains the weaker graph-distance thresholds as checks of the original bound; these are not additional independent physical calculations.

## 5. Source dependence and outer covariance are not removed

The complete physical readouts after Berezin integration contain normalized complementary Pfaffians; for a two-gluino term these are entries of \(D_m^{-1}\) times the original source rows. Such a payload depends on both link blocks and on their common exterior. It is not a product \(f(U_E)g(U_F)\) of exclusive functions. Four-gluino terms retain their complete Pfaffian pairings. Consequently (5) cannot be applied to delete their conditional dependence.

Even for exclusive f,g, the exact full-law relation is

\[
\operatorname{Cov}_{\mu_m}(f,g)
=\mathbb E_{\mu_m}\operatorname{Cov}_\omega(f,g)
+\operatorname{Cov}_{\mu_m}(\mathbb E[f\mid\omega],\mathbb E[g\mid\omega]).\tag{8}
\]

The second term remains. The verifier includes an exact positive finite law with conditional independence (epsilon=0) but full covariance 1/4, entirely from this exterior term. It is a negative control for an invalid inference, not a counterexample to the physical endpoint.

The same-mass numerator of #247 remains \(p=P/Z_m^2=-Gz\), with two independent original histories, and its determinant remains \(D=W(1-a/G)-c_1z\). Neither p nor z is assigned a sign by (1)-(8). In particular one cannot insert a one-history conditional covariance where the numerator has a product of two full integrals. A source-specific signed estimate, with its exterior covariance and original normalization, is still required. No negative-mass extension, score change, tuned root or cross-scale theorem is claimed.

## 6. Source and validation scope

Exact source conventions: main `n1/research/stage30_20261124/wilson/ward/current_and_ward.md` section 1; #247 `n1/research/shaoyang_b08_endpoints_20261201/inputs/original_condition.md` and `signed_projection.md`; #223 `n1/research/cliff40_20261126/15/b08_canonical_current_20261130/full_force_current_inventory.md`. Existing gauge-only conditional centering and normalization-response identities were read in #223's inherited `b08_joint_haar_block_20261129/conditional/joint_conditional_haar_identity.md`; equations (3)-(7) above concern the positive full-Pfaffian law and a new uniform separated-block bound.

`verify_conditional_dependence.py` checks the exact 24-dimensional link derivative rank/norm and the unitary hopping identity, the normalized conditional mixed-response identity on an explicitly finite Gaussian fixture, the sharp two-state covariance constant, the exterior-covariance negative control, and the rational cutoff inequalities. These checks supplement the analytic arbitrary-volume proof; they do not run the physical N=36 or large-N Haar integral.
