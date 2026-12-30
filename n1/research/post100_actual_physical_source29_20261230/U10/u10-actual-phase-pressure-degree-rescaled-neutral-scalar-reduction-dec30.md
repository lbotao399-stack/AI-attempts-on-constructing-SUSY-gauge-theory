# Actual phase-pressure scalar reduction: only the charged quadratic class remains

Source-only. Exact #1611 Analytic §§1–3 (original file analytic.md at pr1611-exact-source); Start §2 m=a rho, fixed plateau and P_N polynomial. Use the same complete rooted support records with separate microscopic mass locations, all predicate/mask corrections and actual extracted numerical terms. This is a consequence of the stated finite-order per-root majorant, not an independent uniform bare source radius.

## 1. Degree-rescaled finite-order estimate

Let g_{j,p} be the per-anchor nonnegative majorant of degree p>=2 in the mass variable z=m/a, including newly extracted numerical terms at step j (do not propagate extracted terms, but allowing their positive cost in the majorant is safe). Keep actual same rooted Cauchy product, fixed derivative/cover norm. Truncate at any finite mass order. Put G_j(R)=sum_{p>=2}g_{j,p}R^p, h_j(R)<=C_N R a_j for the actual degree-one bound of Probe(2), with C_N polynomial independent of mass order. For any positive formal R for which p_N(h_{j+1}(R)+G_{j+1}(R))<=1/2 the original coefficientwise argument gives

G_j(R)<=C_J L G_{j+1}(R)+2p_N (h_{j+1}(R)+G_{j+1}(R))².

Here p_N>=1 is the original polynomial nonnegative operation constant. This application is only to finite polynomial coefficients at a possibly large formal radius; it uses the positive coefficient arithmetic, not a previously proved physical convergence domain. Keep the original C_J/L<=1/2. Choose epsilon=1/(64 p_N), R_j=epsilon/(C_N a_j). Then R_{j+1}=L R_j. At top G_N=0. If G_{j+1}(R_{j+1})<=16p_N epsilon², then positivity and degree>=2 give

G_{j+1}(R_j)<=16p_N epsilon²/L², h_{j+1}(R_j)<=epsilon/L.

Thus G_{j+1}(R_j)<=epsilon/L and the smallness condition holds. The linear term is <=8p_N epsilon² and the nonlinear <=8p_N epsilon²/L², so G_j(R_j)<=16p_N epsilon² uniformly in truncation and j. Let truncation increase for the positive numerical bound. At radius 2rho<=R_j for N large,

sum_{p>=4} g_{j,p}(2rho)^p <=16p_N epsilon² (2rho/R_j)^4
<=P_N rho^4 a_j^4.

The analogous p=2 bound recovers original (2). At the actual real rho phase derivative of degree p carries at most p²||f||∞², absorbed by 2^-p compared with 2rho. This proves all extracted numerical scalar degrees p>=4 contribute at most P_N rho^4 times fixed physical volume **per step**, using a_j^-4 anchors, hence rapid after O(N-s) steps. Degree odd numerical scalars vanish by original charge modulo four (one mass line has charge ±2), including the whole summed symmetry orbit, not each arbitrary held coefficient. No claimed new all-source radius or nonperturbative pressure analyticity at R_j.

## 2. Neutral quadratic local phases

For an extracted scalar contribution with exactly two opposite signed mass marks at true microscopic locations x,y, its phase factor is exp(i theta(f(x)-f(y))) with same convention as 7242fea5. The second derivative has magnitude <=||grad f||∞² dist_phys(x,y)^2. Original Analytic §1 explicitly retains each insertion location and its root/connected support through both sums. On its actual parent cover at scale j, distance_phys <=C a_j(1+cover length), with lifted physical distance including winding read; apply bounded smooth periodic f along any lift. Spend two spare connected cover moments (or fixed portion of original exponential reserve before extraction), on the same complete term. Then the rooted degree-two scalar estimate <=P_N rho² a_j² becomes phase-Hessian estimate <=P_N rho² a_j^4, and the total over physical volume and O(N-s) steps is rapid. This argument needs the complete original location records prior to scalar numerical summation; no inferred label distances from a detached scalar coefficient.

Same-sign p=2 is different: phase exponent ±(f(x)+f(y)), not difference. Original compatible rank-preserving scalar can only occur at total integer charge zero, but the actual exceptional rank-changing Q can feed a regular outgoing scalar at identity; mod4 alone permits two same signs. The earlier exact topological amount/energy ledger establishes local rank witnesses but does not bound their actual normalized integrated coefficient by a_j² beyond the stated Analytic(2). In particular later fine-only hard conditional energy is of order beta t, not beta. Do not assume this class negligible.

## 3. Exact residual criterion

Under the original analytic full local profile construction with the same scalar extraction, write true log Z(theta) = b_N(theta)+log Z_ret(theta) (include same initial/terminal numerical convention). Retained difference in Analytic(4) differentiated at theta=0 via distinguished profile leaves and rho-radius slack is O(P_N rho) at fixed s,d, provided the original actual signed profile variation bound holds on that roster; source-independent normalization at theta=0 yields actual same retained nonzero lower and a bounded log derivative. Higher scalar orders and neutral quadratic scalar class just bounded above. Thus total H(F) remains the exact charged quadratic numerical scalar phase curvature plus rapid terms, conditional this common physical profile registration. This is the actual missing charge-resolved integrated quadratic scalar inequality, not a cancellation inferred from global first reflection or compensated TV. The positive Hessian identity 7242fea5 bounds variance if this physical curvature is controlled. It does not itself control the charged numerical part, and no estimate for a nonlocal auxiliary F_B follows by this local profile argument.
