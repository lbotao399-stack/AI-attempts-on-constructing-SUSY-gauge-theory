# Rooted Green comparison for the original rough Wilson scalar

D06 Issue #300 / PR #303. Original all-AP adjoint Wilson–Majorana, no Codex. Input PR #303 head b5b294fc6074e01c5488944eef751e0d09d18145, human operator Renko6626, native Dot Astra r92_source_split; independent review needed. This improvement is not a tuned-mass or a physical H3 result.

On the compatible periodic gauge torus, V=N^4, beta=4 log N/K; I=[-b2/beta,-b1/beta], 0<b1<b2 strictly below the native pole. Use uniform constants on a slightly larger such interval if desired. Set D=m+W+K, G=D^-1 when invertible. Compare to flat links WITH THE SAME mass and all-AP signs, D0, G0=D0^-1. Let E_x inject the twelve-dimensional site fiber. R78 compressed_gibbs_heatbath.md (69cec95f49d52927e6a12e564e7cd27e2de68d43) gives translation-invariant positive mu_r, positive probability of bad histories sp in N, uniformly bounded polynomial-price mark q_r which agrees up to sp on the common original good histories with 1/2 Re tr E_x^*G E_x. We never integrate an unprotected inverse on bad histories. Critical_mass_subpole_signed_chessboard.md (f2f17d338387bba7ef075c905fcffe116fae9151), the complementary minor comass, and R78 target comparison imply q_A(m)=E_mu_r q_r+sp for the signed all-AP normalized source, including configurations with Pf zero before division. This is a one-mark comparison, not TV applied directly to the unbounded signed inverse.

## 1. Rooted axial gauges: one link costs a line of plaquettes, not the entire box

Work with a fixed root x. Lift the fundamental cube centered at x to integer coordinates with each component among N consecutive centered representatives. For every z define a path from x to z traversing its coordinates in the fixed order 1,2,3,4, using negative steps when necessary; its prefixes form a tree. Perform the SU(2) gauge transformation given by that tree (identity at the root). Write I_e for the identity adjoint-color matrix and U'_e for the transformed adjoint link. On an edge z->z+e_j inside the chart, compare the path to z with one appended step j to the canonical path to z+e_j: commute that step across at most sum_(i>j)|z_i-x_i| steps and accrete or cancel it in coordinate j. Each interchange contributes a unitary conjugate of an elementary plaquette or its inverse. Bi-invariance and elementary telescoping give
    ||U'_e - I_e|| <= sum_(at most C(1+d(z,x)) faces p) ||Ad(U_p)-I|| .
Here d is shortest-arc l1 distance on the torus. The same bound in L^k holds with z replaced by either endpoint; the signed (backward) interchanges and AP signs cause no problem. The torus-cut wrapping edges have no such homotopy; use instead ||U'_e-I||<=2 and d(z,x)>=N/2-1 there, so even these edges satisfy the *next*, probabilistic bound. The scalar AP signs on both D and D0 are the same in the chosen trivialization and only multiply link differences by unit scalars.

For each fixed finite k>=1, R84 center_quotient_covariant_transport.md (R84, Eq. 1, singleton; all translates and orientations) gives || ||Ad(U_p)-I|| ||_(L^k(mu_r)) <= C_k beta^-1/2: adjoint chord squared is bounded by C(1-Re tr_2 U_p/2), whose fixed moments cost beta^-power. Equivalently pass to an integer higher moment if necessary. Triangle in L^k, WITHOUT independent plaquettes, now gives every nearest-neighbor edge
    || ||U'_e-I|| ||_k <= C_k (1+d(z,x))/sqrt(beta).                (1)
Growing clusters are never subjected to R84 as a single cluster.

## 2. One weighted free Green column costs only sqrt(log beta)

Put u=|m|, h=2pi/N, kappa(k)=dist(k,0) on the Brillouin torus. The flat symbol is D0(k)=m+sum(1-cos k_j)+i sum gamma_j sin k_j, normal, with shared singular value sqrt((m+W(k))^2+sum sin^2 k_j). For |k|<=c, sin gives >=c'|k|; if |k|<=c'u then W<=u/2 and the real part also controls u. Away from zero, compactness and the strictly positive Wilson term at the doublers give a fixed gap for all small u. Therefore
    ||G0(k)|| <= C/(u+kappa(k)),   ||partial_j G0(k)|| <= C/(u+kappa(k))^2
by the derivative of an inverse and the bounded stencil derivative. The same on the AP-shifted momentum grid (or with some directions P); h<<u. Pick the standard twist trivialization so the free column g(z)=E_z^*G0 E_x at the chosen root is the shifted Fourier inverse of G0(k), up to unit signs; local changes of seam convention leave block norms unchanged. Modulation by exp(i h(z_j-x_j))-1 shifts the AP grid by one step. For centered |z_j-x_j|<=N/2, |z_j-x_j|<=C h^-1|exp(i h(z_j-x_j))-1|. Parseval entrywise, and the bound along a momentum-grid edge (distance changes by <=h), imply
    sum_z (1+d(z,x))^2 ||g(z)||_HS^2
      <= C V^-1 sum_k [||G0(k)||_HS^2 + sum_j ||(G0(k+h e_j)-G0(k))/h||_HS^2]
      <= C V^-1 sum_k [(u+kappa)^-2+(u+kappa)^-4]
      <= C(1+log(1/u)) .                                           (2)
For the last inequality a grid ball of radius t>=u>>1/N has <=C V t^4 points, with bounded Brillouin volume; summing dyadic shells gives the logarithm for exponent 4 and a constant for 2. No purported fast decay of the interacting propagator is used.

## 3. Random source and interacting row, with their correlation retained

Let D' denote D in the rooted gauge. Equation (1), finite spin-color multiplicity, and (2) give for fixed k>=2 and Y=(D'-D0)G0 E_x
    || ||Y||_HS ||_(L^k(mu_r)) <= C_k beta^-1/2 sqrt(1+log beta).  (3)
Precisely, bound each row by a sum over its eight neighbors of a bounded Wilson hopping coefficient times the link chord times ||g||. The l2 norm of that sequence in L^k is bounded by the l2 sum of the L^k norms, by triangle in L^(k/2) for the squared rows. The shift by one changes (1+d) by a fixed factor. For k<2 use monotonicity from k=2. This bound also holds on the good event with its indicator, without renormalization.

For clarity the L1 signed-pressure result below uses only B3: on each good configuration the number of singular values of D below s is <=C V s² at s>=c/beta. Thus V^-1 tr (D^* D)^-1<=C(1+log beta) on good. The no-mark event may be defined using a particular tiling; use instead the translation-invariant spectral gate A={s_min(D)>=c/beta}. It contains the good set; its complement has sp probability; the R78 polynomial q_r approximates G uniformly on A by the R78 good-spectral tail. Alternatively use the original good subset solely for this last identification, discarding its complement against bounded q_r after testing the following row. On A the same B3 proof holds without an alarm: <v,Wv><=(s+|m|)||v||² when v belongs to the right spectral projection <=s, and the scalar-dominated covariant Wilson heat trace and min-max count at most C(1+Vs²) for s>=c/beta. Translation of the spectral gate and gauge-invariant block norms then implies
    || 1_A ||(G')^* E_x||_HS ||_(L²(mu_r)) <= C sqrt(1+log beta),
since (G')(G')^* is the rooted conjugate of (D^*D)^-1. Here and below put the gated row to zero outside A without forming any inverse there.

There is also a genuine higher-moment upgrade. As in R92 actual_mass_energy_split.md, write P_s=1_[s,2s)(sqrt(D^*D)), rho_s=tr E_x^*P_s E_x. On A each dyadic s>=c'/beta gives the covariant kinetic-density bound V^-1 sum rho_s^(3/2)<=Cs³. For completeness, T=W+N^-2 and unitary heat domination give tr_x 1_{T<=t}<=Ct² (empty below N^-2, heat domination bound C[(1+1/t)^-2+V^-1] at time 1/t above N^-2); splitting P_s E_x by 1_{T<=t} yields lower bound (sqrt(rho_s(x))-Ct)_+² for ||P_s 1_{T>t} E_x||_HS². Sum x and integrate t: left pays c sum rho_s^(3/2), right tr(TP_s)<=Cs rank(P_s)<=CVs³. The final high-energy band only changes constants. Thus by Minkowski over O(log beta) bands and translation invariance
    ||1_A tr_x (D^*D)^-1||_(L^(3/2)(mu_r)) <= C(1+log beta),
    ||1_A ||(G')^* E_x||_HS||_(L³(mu_r)) <= C sqrt(1+log beta).     (4)
The first, simpler L² row bound suffices if only p=1 is needed.

Apply the exact resolvent identity on A,
    E_x^*(G'-G0)E_x = - E_x^*G' (D'-D0)G0 E_x .
The root gauge change preserves the local trace (in fact is identity at x). Apply (3),(4), HS Cauchy then probability Holder: for 1<=p<3 take 1/p=1/3+1/k (k>=1; when k<2 use the k=2 estimate). For p=1 use also the independent L²-row proof. R78 superpoly error on good and bounded q_r on bad gives for s0(m)=1/2 Re tr E_x^*G0 E_x,
    ||q_(r,x)-s0(m)||_(L^p(mu_r)) <= C_p beta^-1/2 (1+log beta),   (5)
    Var_mu_r q_(r,x) <= C beta^-1 (1+log beta)^2.                   (6)
Bad-event restoration is for q_r minus s0, NOT for G: q_r has polynomial sup and s0 is uniformly bounded. Here s0 and its derivative are uniformly bounded throughout I, since each is bounded by the normalized free mesh average of C(u+kappa)^-1 or C(u+kappa)^-2, respectively. Neither centering nor (5) differ by a tunable mass counterterm. The Cauchy/Hölder bounds do not presume Y or the row are independent; both come from the same history.

## 4. Actual signed pressure: a uniform estimate gives a mass-averaged spectral advantage

By the native undivided one-mark comparison above, q_A(m)=s0(m)+O(beta^-1/2(1+log beta)) uniformly on the whole interval. Use native mass_selected_variance.md (6e375e82bda22bd6461ccc709a09c4aae4006424), (1),(2),(5), as follows. Its p=V^-1 log Z_A, q_A=p', x_m=1+m satisfy exactly (x_m q_A)'=x_m g(m), g=Hhat_A(0)>=0, and the Fourier supremum M_m of the genuine centered positive compressed source is <=g(m)+C(1+log beta+beta²/V)+sp, by the trace-square loop and R78 transfer. The variation of x_m s0(m) across I is O(beta^-1) by the just-proved free derivative bound. Endpoint evaluation therefore gives
    integral_I g(m) dm <= C beta^-1/2(1+log beta),
    E_(m uniform I) M_m <= C beta^1/2(1+log beta).                 (7)
For a positive fraction of I the same Fourier bound holds at a single m common to all profiles, by Markov; this does not say that a previously fixed selected m, or the tuned Ward root, belongs to that set. To recover the R87 refined common selection as well, apply (7) on a larger strict interval I' containing I with fixed relative margins, extend g by zero, and apply the centered one-dimensional weak-(1,1) maximal argument of R87 to the mass averages of g. It gives a common m in a fixed positive fraction of I with maximal average and g(m) <=C beta^1/2(1+log beta), hence the M_m bound. Intersections with other independently obtained positive-fraction selections require controlling their discarded fractions, not assuming their optimizing masses coincide.

The former common/averaged bound O(beta^15/16) is improved; (6) is a single-bare-site variance, while (7) is an unnormalized Fourier covariance supremum. Neither supplies the missing physical a², intermediate-band cancellation, a tuned trajectory, or D06 closure. All analytic inequalities are stated on the original strict negative interval, not on m=0.

## 5. Three source consequences on the selected or mass-averaged law

For the actual positive centered covariance C_m(h), Parseval on the finite torus, spectral positivity and the zero-displacement variance give
    sum_h |C_m(h)|² = V^-1 sum_k Chat_m(k)^2
                     <= M_m V^-1 sum_k Chat_m(k) = M_m Var_mu_r(q_x).
Thus the genuine *full lattice* including contact has sum of squared covariances O(beta^-1/2(1+log beta)^3), at the common selections just specified and on average in mass, by (6),(7). This is stronger than individual-site concentration, but the unweighted absolute shell sum and physically amplified H3 remain uncontrolled. No square is taken after mixing masses.

For the mass-density component R_x=m tr_x L'_d(D^*D) from the separate R92 source split, its uniform variance is <= C beta^-3/2 by the Rumin cap/band bound in actual_mass_energy_split.md. For mixed C_qR(h)=Cov(q_h,R_0), the map e_h -> q_h-E q_h into L²(mu_r) has squared operator norm M_m. Taking its adjoint on R_0-E R_0 proves
    sum_h |C_qR(h)|² <= M_m Var(R_0) <= C beta^-1 (1+log beta)
at the just-selected common mass, and on mass average by uniformity of the variance and (7). It does not apply with the extrapolated untruncated singular mark on bad configurations.

Finally, at fixed physical P with the R61 guarded two-slot test and hypercubic symmetrization, near_angular_window.md Eq. (1) bounds the *physically normalized* near contribution by C_F a² T^4 M_m. The proof pairs the unnormalized covariance DFT with the normalized DFT of the radial-cutoff test whose constant through cubic jets vanish. In particular, write B_beta=beta^1/2 (1+log beta) and choose T=floor(a^-1/2 B_beta^(-1/4) beta^-eta), any fixed eta>0. This is asymptotically the window a^-1/2 beta^(-1/8-eta)(1+log beta)^(-1/4), with error O_F(beta^-4eta), at that selected mass and also after normalized mass averaging (average of the absolute near contribution). The hypotheses 2T<N/2 and aT<=1 follow on this fixed-P torus. This increases the previous logarithmic window; it does not reach fixed physical separation or pay any omitted far or midpoint term.
