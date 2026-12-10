# R122: anisotropic holomorphic truncation leaves only boundedly many high-order faces

D06 / Issue #300 / PR #303, human Renko6626, native Dot root. Input f644b98f03e5349847554c022d3209b81f62e035; live main 30547abd7e244914dc7db866fa854e93794b83bb; frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Original all-AP strict inner negative subpole, beta=4 log N and fixed selected mass (or center before averaging), same original X and T, no Codex. Inputs: R118 twocut118 088349c41de0ce0723df2b5333bb0367c78a1885 §§1–3; R117 sandwich117 e91501096e72978cbbaed5c09857360d7c7a5d45 §2, mixed_abel117 4b383bff05adbe8c5baf58f57e6c6af9ee693aaf; R120 heat_review120 985c5e705d10c55acc75e5eba76cae40ab6e5144 §4; R121 dense121 066b4fe80730188dce18f914456629f3dc33b0ee and middle121 b1119558cb9d4e4d7cab2196437e982303113218. The expansion below is of the exact original contracted chronological word, not a new transfer.

**Result.** On the original retained R118 shapes, let D_e be the total link coefficient bandwidth (can use exact spins on R121 high visits). Set epsilon=1/125000. Call a spatial plaquette cold if all four D_e <= epsilon beta/25. There exists a bounded finite combination of the actual ordered ad F_e coefficients such that (i) total ordinary order <= floor(1.1 beta); (ii) on EVERY cold face p, ordinary n_p=Σ_{e in p} n_e <= floor(9 beta/40); (iii) the coefficient for a given multiindex n, with the usual ∏n_e! denominator, has absolute weight <=4^{Σn_e}; (iv) the difference from the exact original X-midpoint word and its adjoint, summed in the original anchored path shells, is <= poly(beta) exp(-c beta) with c>3/8. The number of noncold faces on each retained row is bounded INDEPENDENTLY of beta (very large absolute bound). This prices all large local orders off that exceptional roster on the ORIGINAL midpoint, without assuming independent physical link spins or paying exponentially many coefficient indices. It does not yet give the J-site derivative sum on the remaining orders, not even the low ones on the exceptional faces, or contact reconstruction for this approximation. The explicit cold threshold is very small; not a new site-admissible revisit cap.

## 1. Sharpen a genuine magnetic-character comparison

For j>=0 and z>=0, y=zj, the actual normalized character M_j(z) obeys M_j>=1+y²/6 and, for j>0, M_j>=exp(y/2)/8 as in R117 §2. For 0<eta<=3/40,
    
    exp(eta y) <= exp((7/4)eta²) M_j(z).                     (1)
    
For 0<=y<=1, log(1+y²/6)>=y²/(6+y²)>=y²/7 and completing the square gives eta y-y²/7 <= (7/4)eta². For 1<=y<=12, y/(6+y²)>= 2/25 (minimum at an endpoint; equivalently the concave quadratic y-(2/25)(6+y²) is nonnegative at both ends). Thus log M_j>= (2/25)y >= eta y. For y>=12, eta y-log M_j <= -(1/2-eta)y+log 8<=0. At j=0 or z=0 the inequality is trivial. This is a scalar conversion used inside the exact JOINT original magnetic-character moment, not an independent-spin estimate.

## 2. Anisotropic strip on the true midpoint

Write k²=K, F_e=-log(K_e/k_{0,e}), X=k C k, T=J* K J, C=JJ*. On the active edges E={D_e>0}, all F_e commute; set
     
    P(z_vec)=k exp(Σ_e z_e F_e) a exp(-Σ_e z_e F_e) b k^-1.
    
The physical midpoint is P(1_vec), and the adjoint uses the reflected analytic family P(conj z_vec)*. Untouched factors cancel. Zero bandwidth edges commute with F_e and have no marks. Define alpha_e=max(1,sqrt(epsilon beta/D_e)), epsilon=1/125000, and let z_e lie in the individual strip |Re z_e-1/2|<alpha_e. Conjugating the imaginary parts of the first leg by the central unitaries preserves its norm, support and bandwidth even jointly across links. The two real electric exponents on link e are 1/2-Re z_e and 1/2; both absolute values <=alpha_e. The R118 mixed interval-Abel proof, with linkwise constant positive alpha_e instead of a common 1, therefore bounds the squared original thermal norm by
     
    ||a||²||b||² E_X exp[2 Σ_e alpha_e p(j_e,D_e)/beta],
    p(j,d)=4jd+2d²+3d.                                      (2)
    
Indeed all weights remain rectangular products of increasing scalar weights and the one-link induction telescopes p(j+d,D)+p(j,d)=p(j,d+D), on the full spin core with no projected intermediate charge. The same bound holds for the adjoint. Use the exact actual X joint character moment once, including its single signed-total-variation error. The deterministic log-NORM cost at edge e is alpha_e(2D_e²+3D_e)/beta, and the coefficient of j_e in the squared exponent is t_e=8 alpha_e D_e/beta.

If D_e>=epsilon beta, alpha_e=1; eventually D_e>beta^(1/4). The old R118 price applies, <=6.7 D_e²/beta+o(1)D_e. Otherwise alpha_e² D_e²/beta=epsilon D_e and alpha_e D_e/beta<=epsilon. Put eta=3/40 and z=t_e/eta. Since z/2<=4epsilon/eta<.7, use cosh v-1<=.53 v² on this interval (R118). From (1) the log-norm price on each such cold EDGE is bounded by

    alpha_e(2D_e²+3D_e)/beta + (7/8)eta²
       + (.53/2)(4/eta)^2 alpha_e² D_e²/beta
    <= [5epsilon+(7/8)eta²+4.24 epsilon/eta²] D_e
    < .011 D_e.                                             (3)

We used D_e>=1, so each prefactor is charged to degree. This numerical price, not a fixed >1 prefactor repeated at every small-degree edge, fits the original strict shell slack. On S=.27 ell+3.9 M <=.60 beta, original geometry ΣD<=ell+C0, max D<=M+C0 < .16 beta, ΣD²<=ell M+O(beta), including fixed anchor offsets. By 4(.27)(3.9)ell M<=S², the hot part 6.7Σ_hot D²/beta <= .955 S+O(1). Add .011 ell+o(ell)+O(1) to obtain < S minus a fixed positive length margin, because .045*.27=.01215>.011. Consequently the true joint strip norm B_word is at most the original raw norm times exp(.955 S+.011 ell+o(ell)+O(1)), including fixed offsets and isotype label price as in R121. After summing original anchored q=.185, return 50^M shells this is exponentially summable in ell, with at most poly(beta) factors. The same holds on the reflected adjoint. All estimates are uniform on the indicated product of strips, including arbitrarily large imaginary z_e. The finite PW input approximation and domination by (2) justify holomorphy in the original thermal Hilbert sum, as in R120 (for each finite cutoff there are finitely many active variables). No intermediate projection, no physical deformation of X.

## 3. Product conformal map and Hilbert coefficient square sum

For alpha>=1 put theta=pi/(4 alpha). The biholomorphic map of |Re z-.5|<alpha onto the unit disk sending 0 to 0 and respecting reality is

    w(z)=sin(theta z)/cos(theta(z-1)),  w(1)=sin theta = r_*.

For example map the strip to the upper half plane by exp(i*pi*(z+alpha-.5)/(2alpha)) and use the Möbius transformation taking z=0 to 0; multiplying by a unit phase gives the displayed formula. Equivalently solve tan(theta z)= w cos theta/(1-w sin theta); the inverse has Taylor series

    z_alpha(w)=theta^-1 Σ_{k>=1} sin(k(pi/2-theta)) w^k/k.     (4)

This follows by subtracting the logarithms of 1-w exp(±i(pi/2-theta)), normalized at w=0, and works throughout the disk. The inverse maps each disk point into the strip. In particular r_*=sin theta<=1/sqrt2, and the absolute coefficient sum at the evaluation point is <=theta^-1[-log(1-r_*)] <= theta^-1 r_* /(1-r_*) < 4 by r_*<=theta and r_*<=1/sqrt2<3/4. This uniform bound also covers arbitrarily wide strips, and avoids a factor per unmarked link.

Let Q_nu be the multiple Taylor coefficients of P(z_alpha_e(w_e)) at all w_e=0, and r_e=sin(theta_e). For the reflected adjoint the coefficients are Q_nu*. Integrate the Hilbert-valued squared norm over an independent phase circle of radius rho<1 in each variable. Orthogonality of monomials and the true strip bound give

    Σ_nu rho^(2|nu|) ||Q_nu||_{X,2}² <= B_word²;
    Σ_nu ||Q_nu||_{X,2}² <= B_word²                            (5)

by nonnegative convergence. No claim is made about independence of physical links. Since r_e² <= D_e/(epsilon beta) (hot edges r²=1/2, cold edges sin²theta<=pi² D_e/(16 epsilon beta)), Σ_e r_e² is bounded independently of cutoff on the retained shapes. A Cauchy–Schwarz estimate between (5) and the squared geometric weights shows absolute thermal convergence of the evaluation series at (r_e), even for the growing number of small-degree links.

## 4. Simultaneous cold-face and total truncation without subset explosion

For total degree |nu|>K=floor(1.1 beta), use t=199/100<2:

    Σ_{|nu|>K} ∏ r_e^(2nu_e)
       <= t^(-1.1 beta) ∏_e(1-t r_e²)^-1
       <= C t^(-1.1 beta).
    
The constant is independent of beta because t r_e²<=.995 and -log(1-x)<=x/(1-x), together with the preceding bound for Σ r_e². For a cold face p (all D_e<=epsilon beta/25), alpha_e>=5 and r_e<=pi/20<11/70 on active edges there. Therefore for t_p=36,

    Σ_{nu_p>floor(9 beta/40)} ∏ r_e^(2nu_e)
      <= 36^(-9 beta/40) ∏_{e in p}(1-36 r_e²)^-1
                         ∏_{e notin p}(1-r_e²)^-1
      <= C 36^(-9 beta/40).                                  (6)

There are at most four touching spatial faces per active link and |E|<=ell+C0=O(beta). A union bound on the *numerical coefficient weights only*, followed by Hilbert Cauchy–Schwarz with (5), bounds the norm of omission from the complete evaluation by B_word times poly(beta) exp(-c beta), with

    c=min(.55 log(199/100), (9/80)log 36)>3/8.

For the first inequality use log x>2((x-1)/(x+1)+((x-1)/(x+1))³/3), and for the second 36>32, log32=5 log2>5*2(1/3+1/81). Strict rational certificates are below. Sum the actual anchored word bounds using §2's strict shell slack, including both placements. This pays squared original midpoint errors at physical W>=c0/N via the R118 Parseval mechanism. It does NOT buy any site-norm error by subtraction.

On the retained finite polynomial, the exact multiindex Taylor coefficient of the original P(z_vec) is P_m=k[∏_e (ad F_e)^m_e(a)] b k^-1 /∏_e m_e!. The ad F_e commute because the F_e commute; this is the same exact ordered commutator expansion with multiplicities. Substituting (4) into P(z_vec) gives Q_nu = Σ_{m<=nu} P_m ∏_e [w_e^nu_e]z_alpha_e(w_e)^m_e. In particular m<=nu componentwise. Collect all retained ν coefficients at (r_e) to obtain a finite sum of the P_m, with real weights of magnitude <=∏_e (Σ_{k>=1} |[w_e^k]z_alpha_e| r_e^k)^m_e <=4^|m|. For m=0 the weight is exactly 1. The coefficient support obeys the specified total-order and ALL cold-face caps simultaneously. This nonliteral approximation uses the exact ordinary generators, not additional charges or a new cutoff measure.

Finally every noncold face touches a link D_e>epsilon beta/25; the number of such edges <=25(ell+C0)/(epsilon beta), and the number of faces <=100(ell+C0)/(epsilon beta). Since ell<=20 beta/9, the exceptional face roster is bounded independent of beta, though the constant is enormous. This removes high conformal/ordinary orders outside a boundedly large true-bandwidth roster even when the overall support grows densely. It does not limit the total number of derivative marks on that roster or infer angular cancellations at a hot face. On cold faces the actual R121 dense angular theorem can be applied to the corresponding local paired variables; on a hot face the full site ratio is still unpaid. The near weights in (6) are numerical Taylor weights, not the actual auxiliary jump law or a physical positivity assertion. Remaining work: sharp actual J-site intermediate high-spin orders and their separated rows/contacts, true soft wall covariance and D10 hierarchy. No milestone, obstruction, route or score change.

Root strict finite verification: Anisotropic122.lean and verify_anisotropic122.py certify the elementary price, quadratic/log margins, weighted truncation and finite formal series algebra. Analytic holomorphy, joint X trace, and full transfer are not claimed Lean-mechanized. Independent native AI review requested.
