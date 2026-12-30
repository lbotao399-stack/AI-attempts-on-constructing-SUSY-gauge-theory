# Actual compensated joint bond rows, gauge left inverse and bond-penalty Hessian: uniform absolute metric source

Research contribution (b7_group). Primary November exact PDF blob693327be07b624cd7c98344da10f6c6bab533fbb, SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24, §9.2 pp77–79 (9.5)–(9.9), §9.3 pp82–83 (9.15)–(9.16), §9.6 pp94–95 (9.31). Uses actual complete centered-frame coefficient kernels b3830917 and efd1b64d, B1 d030207c. This extends the actual frame+predictor source to the literal joint bond penalty including its nonzero-discrepancy Hessian, in original positive counting metrics; it is not an assertion on full curved local gauge action, whole occupied inverse, or admissibility of every measured history. No score.

## 1. Keep the original joint compensator, not a new physical noise

Original fixed coarse V defines S_joint(U,Phi;V)=S_loc(U)+kappa sum_b s(V_b Z_b^-1), Z_b=Phi_y Q_b Phi_z^-1. The rooted frame and actual sample outcome are those of §7.1. The primary EXACT coordinate change is hhat_yx=c_y(U)h_yx, Phihat_y=Phi_y c_y(U)^−1, Qhat_b=c_y Q_b c_z^−1. Hence

    Z_b = Phihat_y Qhat_b Phihat_z^−1,    h_x = Phihat_y hhat_yx

where Ly is its true central projection. At fixed U the compensating change is a coarse right translation preserving Haar, not changing the trajectory or the original noise. The exact primary same-branch covariance gives both identities at real weak data and on the analytic germ. In the following, chi is the actual independent tangent of Phihat in this compensated coordinate chart. A tangent in the ROOTED chart must first be transformed; no claim that the original rooted partial Q derivative has the centered L^-3 column.

Use actual scaled logs z=L A on the fine links, coarse log c of Phihat and v of V at identity with a uniform absolute Taylor radius r from the local chart, shrinking it once to accommodate the literal finite-dimensional exp/log at each coarse site/bond. The global fine and coarse variable roster is finite but not size bounded. For a local row keep only its actual queried arguments. The coefficient majorants are entrywise as in b383, all block component norms fixed, and the actual shared variables across patches stay identical. For unscaled arbitrary fine tangent a and coarse frame tangent chi write t=(a,chi) and

    ||t||_b = mu ||a||_{2,E(D_b)} + |chi_y| + |chi_z|,   mu=L^-1.

E(D_b) is the original complete fine containing patch, not a selected support after differentiating. The actual bond-relative logarithm is the map
    l_b(t)=log[ Z_b(exp(a)U,exp(chi)Phihat) Z_b(U,Phihat)^−1 ],
which is zero at tangent t=0 in the original chart. Its first/second tangent derivatives Z1_b,Z2_b are exactly (9.15). Fixed-dimensional analytic log, group products and inverse in this chart have uniform complete coefficient majorants. The first/second Qhat coefficients from b383 (9.10)-(9.14) and the actual two coarse frame factors thus give pointwise majorants on the complete label coefficients at radius r:

    [Z1_b]_r(t) ≤ C_J ||t||_b,
    [Z2_b]_r(t,t') ≤ C_J ||t||_b ||t'||_b.

Both tangent directions here are their block magnitudes in the nonnegative kernel. The second bound includes two derivatives on one actual coarse frame and mixed fine/coarse products; none is dropped. The original analytic star reverses paths without conjugating the background Taylor variables.

## 2. Actual global physical metric and left inverse X

Keep the original positive counting metric M_ph=((Delta+mu² I)I_4)⊕I_c. Since each genuine fine edge lies in O_J(1) bond patches and each coarse site in at most a fixed number of bonds, the actual sum over b of ||t||_b² is ≤ C_J ||t||_{M_ph}². The coefficient majorants above give the following on the true finite torus, uniform in side and L:

    ||[Z1]_r(t)||_2 ≤ C_J ||t||_{M_ph},
    sum_b [Z2_b]_r(t,t') ≤ C_J ||t||_{M_ph} ||t'||_{M_ph}.

This is an absolute label strengthening of (9.16); we only use mu times the actual counting l² fine norm, not a false assertion that taking entrywise magnitudes preserves the fine Laplacian norm. Coarse phases and support labels are held in each literal patch; fixed coarse exponential path weight can be paid by one fixed radius reduction as in b383.

The actual gauge-left-inverse row is X t=−h_x^−1 delta_t h_x, h_x=Phihat_y hhat_yx, with genuine central projection. In a whole-period coefficient majorant, first fine-frame row and column sums are ≤C_J L by b383 and bounded patch overlap, and coarse-frame replication has row sum ≤C_J, column sum ≤C_J L⁴. Multiplication by the actual h_x^−1 costs only a bounded local coefficient majorant. Hence Schur (including the rectangular coarse replication) gives

    ||[X]_r(t)||_{2,sites} ≤ C_J ( L||a||_2 + L²||chi||_2 ),
    mu² ||[X]_r(t)||_{2,sites} ≤ C_J ||t||_{M_ph}.

This is the actual physical same-branch X, not an independently chosen left inverse. Identity X R_tot=I follows from actual joint fine-gauge transformation of h_x, which right transforms by t_x^-1 (primary (9.7)); the coordinate change above is what retains it in centered norm coordinates. We do NOT infer a corresponding bound of the rooted frame X without the compensating tangent conversion.

## 3. Complete actual bond-penalty Hessian relative metric, including discrepancy

At fixed physical coarse V, for each bond define D_b=V_b Z_b^−1 and the analytic scalar J_b(l)=s(D_b exp(−l)) with the exact relative-log orientation. Indeed Z_b(t)=exp(l_b(t)) Z_b, so V_b Z_b(t)^−1=D_b exp(−l_b(t)). This is the original s, analytically continued from its actual real gauge chord; normalized likelihood is one on this genuine regular branch. At the joint background, the original symmetric Hessian in its left tangents is exactly

    H_pen[t,t'] = kappa sum_b ( J_b''(0)[Z1_b t,Z1_b t'] + J_b'(0) Z2_b[t,t'] ).

The second term is required even though it vanishes at the flat background: this is the genuine chain rule and uses current discrepancy, not the assumption that the stationary branch forces every bond discrepancy zero. J_b', J_b'' have fixed coefficient norm bounds at radius r, uniform over bonds/scales for kappa in its fixed compact positive interval. Using the two majorants in §2 and counting Cauchy–Schwarz shows that for the COMPLETE signed Hessian coefficient array, on the whole torus,

    sum_gamma |(H_pen)_gamma[t,t']| r^|gamma|
         ≤ C_J ||t||_{M_ph} ||t'||_{M_ph}.

The coefficient array statement can equally be expressed using the absolute multilinear kernel in t,t' evaluated on block magnitudes, with the same upper bound from the local mu||a||_2 term. No extensive factor appears: each physical tangent enters O_J(1) true patches. This uses only the genuine original penalty and its own left derivative rows; no assumed nonlinear full action Hessian cap. In particular choose a small fixed eta∈(0,1), reduce all scaled background radii to eta r. The nonconstant Taylor coefficients of the already summed true H_pen then have absolute kernel norm at most eta C_J in this relative form, since eta^|gamma|≤eta for |gamma|≥1. At any real background in this uniformly smaller chart,

    |(H_pen(background)−H_pen(flat))[t,t']|
         ≤ eta C_J ||t||_{M_ph} ||t'||_{M_ph}.

Flat subtraction occurs at identical fixed coordinates, original real tangent convention, before norm; it keeps the prescribed full bond Hessian and current discrepancy branch, without artificial deletion of channels. In the same way the complete coefficient kernels Z1 and mu²X have relative nonconstant majorants O_J(eta). Fixed extra normalized background marks have the radius-cost estimate described in b383; each physical label stays on its own actual path or coarse frame.

This pays a genuine pre-L absolute normalized source for the original **bond part** of the joint Hessian on the uniform scaled weak chart and for X. It does not bound the complete S_loc Hessian at an arbitrary weak chart: fine curvature/difference powers of the actual smooth stationary field are needed in (9.31), and the current scaled-log condition by itself gives no O(mu²) fine difference. The site inverse G_U, full completed gauge inverse, actual stationary curved fields, quotient determinant, occupied sector and all-depth integrated cap remain separate suppliers. No new analytic score.
