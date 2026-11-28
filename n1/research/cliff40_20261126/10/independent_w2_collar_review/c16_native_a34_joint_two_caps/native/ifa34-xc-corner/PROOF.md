# Native joint x/c source corner: six shared raw moments with real G7

All 16 selected native odds (seven G7 backbone, six fringes, source leaf y, and x/c) are integrated. The true original supports are unchanged for G7 and y. The two additional original odd spins x=(5,3,6,3), c=(7,3,6,5) now have Haar chord caps of radius **1/225** around the same genuinely noncollinear controls x0=(3/5,4/5,0,0), c0=(5/13,0,12/13,0). Fix the true original source direction e1. Other twelve actual shared arguments remain fixed at original noncentral, physically admissible positions listed in the receipt, including the true radial band coordinate p2. There is no claim outside this joint corner.

## Correct native factors and reference

The checker keeps one owner per physical factor: 90 native G7 with its physical fringe factors, eight actual source-leaf factors (including the only marked even connecting y to x), and 13 remaining actual factors meeting x or c. Sum 111 reduced factors, equivalent to **489 primitive terms** before even integration. Exact topology shows x and c each touch eight primitive terms, no direct x-c term, and the unique marked primitive has neither x nor c as endpoint. The remaining thirteen factors include the true H5s, H6 and F3/F7 of the x/c external contacts, not omitted as source-free constants when x/c move.

At the centers evaluate the sharpened actual G7 raw jet, actual source leaf and all remaining x/c factors in original units, and multiply in the six-slot raw algebra. All non-leaf factors are source-free there; the exact normalized source response at the centers is the source-leaf value [-.857613807332,-.857613807311]. This center identity is used only as a reference, not averaged over the moving pins. Absolute raw integrals retain every local heat score.

## Haar-cap smoothing before normalization

To compare true integrated joint corner with its anchor law, reopen the integrated evens, leaving the exact original primitive interactions. For each fixed intermediate original field, change x and c. Their effect at k=1 is an *unmarked* linear exponent D=h_x dot (x-x0)+h_c dot (c-c0), norms of h_x,h_c at most eight. No marked scores change pointwise. This applies even where x and c connect through a shared integrated even: h_x/h_c here are fixed at each reference field sample, so no independence in the final Gibbs law is assumed. The product Haar cap prior, before multiplication by e^D, is independent on x,c. Under such a chord cap on S³, the mean displacement only has inward radial component of magnitude <=r²/2; transverse coordinates are uniform S² given radius. Therefore
    |E D| <= 8r²,
    E D² <= (128/3)r²+32r⁴,
    |D| <= 16r.
In the square bound each spin gives at most 64r²/3 by exact spherical variance and its tiny longitudinal variance; the cross term uses the two means, not pointwise Cauchy.

For the true cap-averaged local factor R(k)=E_Haar exp(kD), signed value and derivative bounds at k=1 are
    |R-1| <= epsilon = 8r² + ED²/(2(1-16r)),
    |R_k| <= eta = 8r² + ED²/(1-16r).
They follow from exact exponential remainder and positive cap averaging. This suppresses linear error before common Gibbs normalization; using supremum pointwise over caps would suffice only at radius ~1/25000. Neither the final Gibbs cap law nor the mark variable is treated as independent.

## Six raw enclosures and actual normalized response

At k=1 the single original mark has primitive A,A_k≤1 and absolute raw second-source score U≤2, |U_k|≤3. True primitive |B|≤489. Multiply center raw integrands by R and add R_k to all corresponding heat products; bound deviations from raw Z by (epsilon, N epsilon+eta, epsilon, (N+1)epsilon+eta, 2epsilon, (2N+3)epsilon+2eta). This handles possible signed primitive heat even when total reference K>0. All six outputs share one exact common support scale: G7 cap Haar mass cubed, times the square of the actual x/c cap mass.

For the actual normalized mixed derivative, use the same tilted law and
    J = E U_k + Cov(U,B) - 2 E A (E A_k + Cov(A,B)).
Set L=epsilon/(1-epsilon), C=(2/sqrt(3))L+L², D_k_eff<=eta/(1-epsilon). Bounded central fourth moments control covariance transport as before. Retain actual conditioned A_old,D_old from the integrated native source leaf (not generic ±N for both). The explicit bound in check.py includes every resulting covariance shift. At r=1/225, epsilon<=.000611690814, eta<=.001065356936, and **true joint J<=-.100778576595**. At r=1/250 upper -.248236100282. This is a strict actual integrated sign of this corner, not an arithmetic mean of local signs. No whole-A34 or island posterior sign follows.

At r=1/225, in the common scale noted above, illustrative directed ranges rounded outward:
    Z [6.60908843,6.63736886]e110
    K [2.47111186,2.48800420]e113
    S [−5.83860020,−5.73982341]e109
    M [−2.19996000,−2.14874914]e112
    U [−4.54343145,−4.51341389]e110
    T [−1.70929291,−1.69246008]e113.
Exact rational endpoints and complete factor roster in receipt.json.

Replay: cd the restored original C16 replay tree; python3 ifa34-xc-corner/check.py . Uses independently verified G7 and leaf receipts; no Git/sampling.
