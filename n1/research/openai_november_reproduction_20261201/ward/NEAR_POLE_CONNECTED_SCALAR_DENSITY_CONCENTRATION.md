# Connected scalar-mass insertions lose their leading volume at the physical compact-band current scale

Use the original Wilson--Majorana AP transfer \(X_m=K^{1/2}vF_mK^{1/2}\), \(Z_m=\operatorname{Tr}_{\rm phys}X_m^N>0\), \(t=N/3\), \(\beta_N=4\log N\), and real base mass \(-B/\beta_N\le m\le0\) in the cap for fixed B. No strict-subpole inverse is assumed at the base mass. Keep original Gauss projection, both independent histories in the final determinant and both thermal arcs. This controls the unmarked bulk of the true normalized mass derivative with complete source readouts, on a compact band of transfer **energy differences**. It does not identify the sign of the Ward mass slope.

## 1. One-slice mass-density Chernoff bound in the true signed normalization

Put \(V_s=N^3\), \(V=NV_s\). In the native triangular frame \(L_m=\sqrt v\,e^R M_b^{1/2}\), \(\partial_m b=I\), \(R'=0\). At fixed base m let the one-slice scalar insertion \(H\) be the common kinetic polar conjugate of
\[
 H_0=\operatorname{Tr}_{1p} b^{-1}-d\Gamma(b^{-1}),
 \qquad X_m'=X_m^{1/2}H X_m^{1/2}.
\]
This is the actual derivative of the signed Grassmann integral (the minus sign on the Euclidean scalar action is already in the canonical map). The eigenvalues of \(b\) lie in a uniform positive interval. Vary by a small real bare \(u\) within the cap, keeping the gauge action, original second time direction and Gauss projection. In the **same base** kinetic polar, the positive relative operator bringing \(X_m\) to \(X_{m+u}\) acts in the triangular frame on each occupancy as
\[
 R_u(\mathcal I)=\prod_{j\notin\mathcal I}(1+u/b_j),
 \qquad \log R_u(\mathcal I)\ge u H_0(\mathcal I)-C u^2 V_s.
\]
The same conjugation applies to every segment in this proof; no differentiation of a polar is needed. It follows for the exact vacuum kinetic thermal state \(\omega_m(Y)=Z_m^{-1}\operatorname{Tr}(X_m^N Y)\) that
\[
 \omega_m(e^{uH})
 \le e^{Cu^2V_s} \frac{\operatorname{Tr}(X_m^{N-1}X_{m+u})}{Z_m}
 \le e^{Cu^2V_s}(Z_{m+u}/Z_m)^{1/N}.
\]
The last inequality is ordinary Schatten Hölder for two positive operators, not a Loewner comparison of their powers and not a product of two unrelated conditionals. It works for either sign of u.

For precision on the centered free derivative, let \(Q_N(m)\) denote the **free** massless-nearby original AP Pfaffian, \(f_N(m)=V^{-1}\log Q_N(m)\). In the AP Fourier sea the free singular values are
\(\sqrt{(m+W(k))^2+\sum_\mu\sin^2 k_\mu}\). Uniformly on a fixed small real mass interval they are bounded below by \(c\min(|k|,1)\) on the original thermal grid: near the origin the sine terms alone give this, and away from it every other sine-zero corner has Wilson term bounded below. Consequently \(\sup_m|f_N''(m)|\le C\) by four-dimensional summation of \(|k|^{-2}\). Keep the exact finite-cutoff \(f_N'(m)\) as center; no numerical continuum value or rate for the interacting derivative is inserted.

At the base \(|m|=O(\beta^{-1})\), the quantitative pressure lower in quantified_dirac_maxwell_subpole_exclusion.md, §3, gives \(Z_m\ge Z_g Q_N(m)e^{-CV\beta^{-1/6}}\). Its lower uses the **mass-zero** good event and positive canonical mass comparison, not a gap at the actual signed near-pole m. The same clipped **upper** comparison works uniformly at \(m+u\) in a fixed small interval, not just mixtures of size \(O(\beta^{-1})\): compare the actual and flat matrices at the **same** \(m+u\). On the pinned low-action coordinate-tree event the trace-norm difference is \(O(V\beta^{-1/4})\) independent of this uniform mass. Clip at \(r=\beta^{-1/12}\), use the same Lipschitz singular-log comparison, and remove the clip at the flat AP reference by its above free Fourier lower bound (cost per site at most \(C(r^2+V^{-1}\log N)\)). The high-action contribution is controlled with the uniform Wilson norm and a fixed large pure stiffness tail, as in the donor. Taking absolute modulus for this **upper** estimate never changes the true positive denominator:
\[
 Z_{m+u}\le Z_g Q_N(m+u)e^{CV\beta^{-1/6}}.
\]
The weaker independently audited clipped pressure error \(\epsilon_N=O(\beta^{-1/40}\log\beta)\) also works in place of \(\beta^{-1/6}\); then the concentration scale below is of order \(\sqrt{\epsilon_N}\).

Combining with the exact finite free first derivative gives
\[
 V_s^{-1}\log\omega_m(e^{u(H-V_s f_N'(m))})
       \le C u^2+C\beta^{-1/6}.
\]
The pressure error is not silently divided by u. Choosing \(|u|\asymp\beta^{-1/12}\) with fixed sufficiently large prefactor, still in the mass cap for large N, gives
\[
 \omega_m(1_{|H-V_s f_N'(m)|>C_0 V_s\beta^{-1/12}})
       \le 2e^{-c V_s\beta^{-1/6}}.
\]
This is a spectral probability of an operator in a positive physical thermal state. It need not be a positive Grassmann path measure. As \(0\le H\le CV_s\), the true same-mass vacuum subtraction \(\bar H=\omega_m(H)\) also satisfies \(|\bar H-V_s f_N'(m)|\le C V_s\beta^{-1/12}\). Decompose exactly
\[
 H-\bar H=H_c+H_{\rm tail},\qquad
 \|H_c\|\le C V_s\beta^{-1/12},\quad
 \omega_m(|H_{\rm tail}|)\le C V_s e^{-cV_s\beta^{-1/6}}
\]
using the spectral cut just established.

## 2. Complete compact-band relative marks are polynomially bounded

Fix L independent of N and a smooth cutoff \(\varphi_N(\xi)=f(N\xi/L)\) supported in \(|\xi|\le2L/N\) and equal to one for \(|\xi|\le L/N\). Its use is at the fixed base m in the **external transition labels** of each original complete two-step mark. Here \(\xi=\log(\lambda_i/\lambda_j)\) refers to two exact thermal eigenvalues of \(X_m\). No estimate assumes either many-body energy is low. What is controlled is solely the effect of a **relative** conjugation by \(X_m^a\) across such a mark. For any bounded Y and \(|a|\le N+2\), the spectral matrix multiplier by \(e^{a\xi} \varphi_N(\xi)\) has operator norm at most \(C_L\|Y\|\): use the exact Fourier representation by unitary conjugations \(X_m^{is}Y X_m^{-is}\) and the normalized L1 Fourier bound for the smooth compactly supported function \(e^{a L y/N} f(y)\). This bound uses only scaled ratios and no inverse of \(X_m\) acting on an unfiltered vector. Multipliers with one extra \(\sinh\xi\) obtain another factor \(C_L/N\).

The complete spatial sum estimate in near_pole_spatial_sum_and_marked_mass_response.md supplies the exact grouped leaves. Relative to the two-step mark \(A=X_m Y X_m\) *in spectral matrix elements*, each bounded force/magnetic term has a bounded Y (even uniformly at the bare scale, using the pointwise \(O(\beta)\) spatial force norm and its actual \(1/\beta\) prefactor). A derivative-on-state electric term has Y equal to its spatially normalized \(B_e\)-sum, conjugated by a half power across this same matrix element; the latter is precisely an extra \(e^{\pm \xi/2}\) covered by the fixed smooth filter. This is a spectral matrix description, not a definition of an unbounded operator \(X_m^{-1} A X_m^{-1}\) on the full space.

For the spatially summed derivative \(B\), let \(\mathcal C=V_s^{-1}\sum_e C_e\). The exact CAR sum gives \(B^\dagger B,BB^\dagger\preceq C(1+\mathcal C)\), and B and its adjoint commute with \(\mathcal C\): each left or right derivative commutes with the Casimir of its link and all spectator links; constant linear CAR factors are in a different tensor component. Replace it here by \(B1_{\mathcal C\le N^J}\). This operator has norm \(O(N^{J/2})\). Its omitted thermal square at any admitted lag is bounded by \(C\omega_m((1+\mathcal C)1_{\mathcal C>N^J})\) by the positive termwise thermal bound. The already exact polynomial local Casimir estimates at negative m (physical_local_casimir_moments.md) give \(\omega_m((1+\mathcal C)^2)\le N^{C}\) for some fixed constant: use commuting convex averaging of the Casimirs, then the one-link estimate. Thus by choosing J for each desired inverse power, the omitted mark is superpolynomially small in the admitted thermal Hilbert--Schmidt bounds. The replacement commutes with Gauss projection. The scalar insertion itself has norm at most \(CV_s\); multiplying a tail by it and summing N bulk slots is still superpolynomial. The replacement is used only to bound the vacuum tail below. The comparison of the core keeps the *actual* original complete low mark, not its charge-truncated version. All choices are estimates of one fixed original expression, not different regulated trajectories.

## 3. Move powers across the marks, not across the scalar

Any single actual unmarked bulk insertion in either thermal arc of a paired filtered current, after stripping the original fixed outer sandwich factors and cyclically rotating the trace, is of the form
\[
 Z_m^{-1}\operatorname{Tr}
  \big[(H-\bar H) X_m^a Y_A X_m^b Y_B^\dagger X_m^c\big],
 \qquad a+b+c=N .
\]
The exact half powers of \(X_m^{1/2}H X_m^{1/2}\) are included in a,c. The physical time lengths b and a+c are the two original complementary separations. Every rank and source plane is still included. For the H-tail use the charge approximants from §2 and the exact equality
\[
 X_m^a Y_A X_m^b Y_B^\dagger X_m^c
   = X_m^{N/2}
      \big(X_m^{a-N/2}Y_A X_m^{N/2-a}\big)
      \big(X_m^{N/2-c}Y_B^\dagger X_m^{c-N/2}\big)
     X_m^{N/2}.
\]
Each parenthesis is a *bounded smooth modularly filtered mark* of polynomial norm by §2. No inverse ever passes through \(H\), and this factorization is valid for the short or long arc, including its near-endpoint unmarked slots. The H-tail trace is at most this polynomial times \(\omega_m(|H_{\rm tail}|)\); use the positive/negative parts of H-tail and cyclic trace norm. This is negligible faster than any prescribed inverse power.

For the H-core choose \(a'=c'=(a+c)/2\) and move powers across the two marks to balance them:
\[
 X_m^{a'}Y'_A X_m^b(Y'_B)^\dagger X_m^{a'},
 \quad Y'_A=X_m^{a-a'}Y_A X_m^{a'-a},\qquad
 (Y'_B)^\dagger=X_m^{a'-c}Y_B^\dagger X_m^{c-a'}.
\]
The two Hilbert--Schmidt factors now have the exact powers \(a'+b/2=N/2\). Their original squared thermal norms change by at most \(e^{C L}\) under the modular factors, since they involve the same filtered transition labels and \(|a-a'|,|c-a'|\le N/2\). In this argument retain separately the norm for the correct source orientation in each arc; one may use the maximum of the actual reflected norms at t and N-t, but no equality of those norms is presumed. Denote them by \(G_{A,L},G_{B,L}\), always with the original \(Z_m\) and spatial normalization. Apply Cauchy--Schwarz along the H-core at the original mass. Thus **each** unmarked slot in either arc has connected scalar insertion bound
\[
 C_L V_s\beta^{-1/12}\sqrt{G_{A,L}G_{B,L}}
      +O_{L,k}(N^{-k})
\]
for every fixed k. This is an actual comparison to the selected reflected source norms. It does not require a polynomial lower on them to bound the unnormalized amplitude, though a division by a physically meaningful current norm must separately pay the superpolynomial error. All spin readers cost a fixed constant; there is no positivity assumption for the signed mixed row. The exact vacuum contribution cancels in each normalized derivative because \(\partial_m\log Z_m=N\bar H\) at the uniform base. The number of omitted marked slots' shares of this cancellation should be retained with their own explicit derivative terms.

## 4. What this pays for the actual bulk of the centered numerator slope

For every scalar slot that is unmarked for both shifts \(t\pm1\) and stays on its same arc, the original centered time difference multiplies the external labels at the moved mark by \(\sinh\xi\) with its indicated orientation. Indeed moving the whole source one step increases the adjacent unmarked power on one side by one and decreases the other by one, leaving the actual intervening scalar slot fixed. This accounts for all but a fixed number of slots near the shifted marks. The same balanced trace proof gives an extra \(C_L/N\) from that compact-band multiplier on the actual reflected norms. Thus for the paired unmarked bulk alone,
\[
 |\dot d_{\rm conn,bulk,L}|\le C_L V\beta^{-1/12}N^{-1}G_{X,L}+O(N^{-k}),\quad
 |\dot\tau_{\rm conn,bulk,L}|\le C_L V\beta^{-1/12}N^{-1}
                         \sqrt{G_{X,L}G_{E,L}}+O(N^{-k}).
\]
The dot applies to the original mass insertion at the fixed base after the fixed transition-label filter. It does not differentiate a moving spectral projector. The original low centered \(d,\tau\) are themselves at most \(C_L G_{X,L}/N\) and \(C_L\sqrt{G_{X,L}G_{E,L}}/N\). Therefore differentiating the two original independently integrated products in the numerator costs at most
\[
 |\dot p_{\rm conn,bulk,L}|
  \le C_L \frac{V\beta^{-1/12}}{N^2}
       G_{X,L}\sqrt{G_{X,L} G_{E,L}}+O(N^{-k}).
\]
The compact filter is **not** a statement about the complementary interacting band; a logarithmically growing cutoff makes the relative modular factor polynomial rather than uniformly bounded. The omitted overlapping marked slots, gauge-dependent current/source contacts and high band must be kept in any full derivative. This estimate genuinely removes a leading extensive density from the connected response at the original physical source scale, but \(V\beta^{-1/12}\) is still extensive on the scale needed to prove a sign in the Ward fit. Neither a Wronskian lower nor a signed cancellation of that remaining sum follows; no score change.
