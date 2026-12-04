# The temporal forest has exponentially poor relative Wilson likelihood, even after packed-pair integration

At the original lattice stiffness \(\beta=4\log N\) and \(3\mid N\), write \(\mu_\beta\) for the full **positive pure Wilson** gauge law, before multiplication by the original oriented heavy \(m=-1/2\) Pfaffian, and \(\Pi_\beta\) for the exact iid-draw [temporal-forest proposal](WARD_NATIVE_ACCEPTED_PAIR_CONFIDENCE_ENVELOPE.md). All terms omitted from the proposal remain in the likelihood \(L=e^{-\beta S_{\rm drop}}\). The AP signs, true wrap holonomies and complete source terms are unchanged in each signed mark. The result concerns relative overlap with the actual full gauge proposal target, not only a small absolute second moment.

## A common native low-deficit event

Work in the temporal forest gauge. Under \(\Pi_\beta\), the spatial links on each fixed directed spatial line at time 0 are Haar, independently across lines. At each subsequent nonwrap clock, each line is multiplied by an independent central increment with density \(e^{\beta q_0}/Z(\beta)\) against Haar; terminal seam holonomies remain independent. Write \(a_\beta=\mathbb E q_0\in[0,1)\). Pairing \(q_0\) and \(-q_0\) proves nonnegativity. For \(\beta\ge2\), the radial integral at \(u=\beta(1-q_0)\) gives
\[
1-a_\beta
=\beta^{-1}\frac{\int_0^{2\beta}e^{-u}u^{3/2}\sqrt{1-u/(2\beta)}\,du}
                      {\int_0^{2\beta}e^{-u}u^{1/2}\sqrt{1-u/(2\beta)}\,du}
> (16\beta)^{-1}.
\]
The numerator restricted to \([1,2]\) is \(>1/16\) (use \(e^2<8,\sqrt{1/2}>1/2\)); the denominator is at most \(\Gamma(3/2)<1\). In the fundamental quaternion matrix the mean increment is precisely \(a_\beta I\), by the central law.

Use test times \(2,2+L_0,2+2L_0,\dots\le N-1\), with \(L_0=3\lceil 8\beta/3\rceil\). At each test time pick the \(12\) plaquettes rooted at \(x,y=0,2,\ldots,2(\lfloor N/2\rfloor-1)\) and all third coordinates. Their spatial lines are disjoint, including for odd periods. There are \(J_0=N\lfloor N/2\rfloor^2\) per slice and \(J=J_0(1+\lfloor(N-3)/L_0\rfloor)\) in total. Let \(X_p=1-\frac12\operatorname{ReTr}U_p\in[0,2]\) and \(\mathcal E=\{\sum_{\rm test}X_p\le J/4\}\).

Given the entire preceding test slice, the four lines of each next test plaquette evolve independently for \(L_0\) clocks. Each fundamental link (including an inverse) has conditional mean \(a_\beta^{L_0}\) times the corresponding previous link (inverse). Thus the conditional plaquette trace is \(a_\beta^{4L_0}\) times its previous trace, in magnitude \(<e^{-2}<1/4\), and \(\mathbb E_\Pi[X_p\mid\mathrm{past}]\ge3/4\). The first test slice has independent Haar spatial links and also satisfies this bound. Given the preceding slice, within each test slice the tested plaquettes are mutually independent. The chord inequality \(2^{-x}\le1-3x/8\) for \(0\le x\le2\) yields conditional expectation at most \(23/32\) per factor. Iterating conditional expectations and Markov, using \(2^{1/4}<6/5\), proves
\[
\Pi_\beta(\mathcal E)\le [2^{1/4}(23/32)]^J < (69/80)^J.
\]

For the full pure Wilson law, let \(S\) be the sum of all six plaquette deficits per site, \(V=N^4\), and \(\mathcal Z(\beta)=\int e^{-\beta S}dH\) with normalized gauge links. Restrict every link quaternion to chord distance at most \(r=\beta^{-1/2}\) from identity. Its Haar volume is \(\ge r^3/48\): use the positive scalar chart and imaginary radius \(r/2\), whose normalized surface density is at least \(1/(2\pi^2)\). A plaquette product is at distance at most \(4r\), so its deficit is at most \(8/\beta\). Therefore
\[
-\log\mathcal Z(\beta)\le V[48+4\log48+6\log\beta].
\]
Because \(\mathbb E_{\mu_s}S\) is decreasing in \(s\), \(\beta\mathbb E_{\mu_\beta}S\le-\log\mathcal Z(\beta)\). Spatial and temporal translation and hypercubic symmetry of the original pure gauge law give, for every test plaquette,
\[
\mathbb E_{\mu_\beta}X_p\le [48+4\log48+6\log\beta]/(6\beta).
\]
The statement about plaquette means concerns gauge-invariant plaquettes, so gauge fixing does not break the argument. For example at \(\beta\ge256\) the right side is below \(1/8\), hence \(\mu_\beta(\mathcal E)\ge1/2\) by Markov. This crude stiffness threshold gives an asymptotic no-go, not a numerically useful \(N=36\) certificate.

## Relative variance after the exact native pair contractions

For the normalized likelihood \(w=L/\mathbb E_\Pi L\), Cauchy on \(\mathcal E\) gives
\[
\mathbb E_\Pi w^2\ge \frac{\mu_\beta(\mathcal E)^2}{\Pi_\beta(\mathcal E)}
             \ge \tfrac14(80/69)^J,\qquad
J\asymp N^4/\beta .
\]
The result holds unchanged for **any** conditional expectation \(w_{\mathscr F}=\mathbb E_\Pi[w\mid\mathscr F]\) with \(\mathcal E\) measurable in \(\mathscr F\). In particular every packed pair at times \(3j,3j+1\) leaves this event untouched. Even exact **joint** integration over all the [packed pairs](WARD_NATIVE_PACKED_PAIR_VARIANCE.md) (not just random single-pair averaging) retains this lower bound. The same is true for any fixed average of such projections or a randomized average with independent pair indices. This establishes exponential loss of the second-moment effective fraction for this original gauge likelihood, regardless of the small absolute variance in proposal units. It concerns direct independent reuse of this proposal, not every possible algorithm or estimator.

For an original signed raw AP mark \(F\), use \(Y_{\mathscr F}=\mathbb E_\Pi[wF\mid\mathscr F]\). Exactly the same proof gives
\[
\mathbb E_\Pi |Y_{\mathscr F}|^2\ge
 |\mathbb E_{\mu_\beta}[F1_{\mathcal E}]|^2/\Pi_\beta(\mathcal E).
\]
Thus a fixed nonzero fraction of its signed mean supplied by \(\mathcal E\) would transfer the relative obstruction to that mark, with no assumption about signs on the complement. This fraction is not proved for the oriented heavy sea or current; the pure gauge conclusion does not estimate any native six-read sign. One must change the proposal or separately audit the propagated mean rather than infer usefulness from absolute normalized moments.

## An exact independent repair for this exhibited rare event only

Cut the retained temporal forest just **before** each test clock, creating independent open temporal blocks; all newly cut temporal plaquettes are shifted into the true likelihood complement. Retain the disjoint test plaquettes as additional action terms at their block anchor slices. At an anchor before the tilt all spatial links are independent Haar. For each disjoint test plaquette sample three of its four links independently Haar, sample its product from the central tilt \(e^{\beta q_0}/Z(\beta)\), and determine the fourth using its oriented product equation. Haar invariance gives exactly the anchor law with that plaquette action tilt. Sample all other anchor links Haar, then sample independent central increments inside each temporal block. Unused temporal seam variables retain the forest chart Haar factors. The positive proposal normalizer is \(z_\beta^{n_{\rm retained,t}+J}\), \(z_\beta=e^{-\beta}Z(\beta)\), including every action constant.

In this modified proposal the test deficits are independent central radial variables. For \(\beta\ge2\), their means are at most \(14/\beta\): the radial numerator is at most \(\Gamma(5/2)<3/2\), and the denominator restricted to \([0,1]\) is \(>1/9\) using \(e^{-1}>1/3\) and the square-root factor \(>1/2\). Hence it gives \(\mathcal E\) probability at least \(1-56/\beta\). This removes the particular quantified mismatch while keeping an exact independent proposal sampler and the same true Wilson/AP signed target; it does not improve the asymptotic relative second moment globally. Indeed, at those same independent anchors test disjoint \(13\) plaquettes, choosing the two spaced coordinates to be 1 and 3 and allowing all second coordinates. Condition on every direction-1 and direction-2 link at every time. At the anchors all direction-3 links are independent Haar, because the anchor tilt uses only directions 1 and 2 and each temporal block has its own Haar anchor. Each proposed \(13\) plaquette is Haar due to its two independent direction-3 edges, disjoint between tested faces, and its two conditioned direction-1 edges. The same Markov moment bound applies to their low-deficit event with the same \(J\), while the full pure Wilson law treats \(13\) and \(12\) equally. The repaired proposal therefore still obeys the exponential relative lower bound on this second event. A useful independent modification needs a joint spatial proposal, not merely one plaquette orientation anchored on sparse slices.

[Exact grid, constants and likelihood fixtures](check_ward_native_relative_likelihood.mjs).