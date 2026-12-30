# Calendar audit: the shrinking-collar exponent and its summable replacement

**Scope:** Rate compatibility for C17; no change to the regulator, source family or accepted score. Inspect PR #279 head aaa5fba9, n1/research/cliff40_20261126/17/all_depth_calendar_induction.md, (8 B7), (10), and the accepted C12 rooted complement invoice, n1/research/stage40_connected_20261124/quartic/exact_tagged_history_and_scale_norm.md §5, c12_criterion_review.md, science commit 060bbb817a775fdffec43e2393f6dc53f626bba1.

The cited C12 bound uses a **fixed** collar r and coefficient A exp(-h r^2/(4 pi^2 g^2)). On the proposed #279 calendar the inner radius is r_s=c_sf bhat_s^(-1/2)(log bhat_s)^2, and b_s lies between 3/4 and 5/4 times bhat_s. As a numerical matter, even if the C12 hypotheses, constants, and rooted norm transfer were uniform at this new radius, the resulting exponent with g_s^2=4/b_s is only tilted log-fourth-power:
 
    h r_s^2/(4 pi^2 g_s^2)
       = [h c_sf^2/(16 pi^2)] (b_s/bhat_s)(log bhat_s)^4
       >= kappa (log bhat_s)^4,
    kappa=3 h c_sf^2/(64 pi^2).

If a convention instead uses g_s^2=1/b_s, the exponent is four times larger and the displayed lower bound still suffices. Such a numerical invoice cannot imply the stronger e^(-c_lf b_s) bound in #279 (10) uniformly at unbounded physical heights: log^4 B/B -> 0. This is a gap in that inference, not a contradiction in its H_step conditional statement and not a lower bound on the actual complement.

**Fix the contract rather than overpay the rate.** Suppose the actual same-history norm of the remaining complement error has bound E_s <= M bhat_s^d (log bhat_s)^e exp[-kappa (log bhat_s)^4], where d,e>=0 and bhat_s=beta_ref+s s_1 with s_1>0, beta_ref>=1. All constants must be independent of depth/cutoff/volume and the invoice must already be in the fixed physical norm. For any p=1+eta>1, set q=d+e+p. By (log B)^e<=B^e and maximizing q t - kappa t^4 on t>=0 at t=(q/(4 kappa))^(1/3),

    E_s <= M exp[(3 q/4)(q/(4 kappa))^(1/3)] bhat_s^(-p).

Starting from height s=1, the uniform cumulative bound is M exp[(3 q/4)(q/(4 kappa))^(1/3)] / [eta s_1 beta_ref^eta]. The height-zero term, if counted, is additionally bounded by the same prefactor times beta_ref^(-p). Alternatively require beta_ref>=exp[(q/kappa)^(1/3)] to replace that large constant by M. The exact same proof allows a prefactor depending polylogarithmically on 1/g. It cannot absorb a fixed exponential amplification 3^(k s), k>0, since bhat_s is asymptotically linear in s. A scale-dependent norm comparison costing such a factor remains a separate supplier and cannot be waved away with this repair.

To use the **existing fixed-collar C12 theorem** verbatim, keep its outer radius fixed, so its own e^(-c b_s) invoice remains valid, and explicitly estimate the annulus between #279's inner shrinking collar and that outer radius in the same integrated quotient. Alternatively prove the estimate with uniform constants directly at the variable collar. The repaired summability result is elementary and conditional on one of these two genuinely physical inputs, not permission to substitute r_s in a theorem proved only for a fixed r. No Lean replay or physical next-input claim.