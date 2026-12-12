# R167 independent analytic audit: flat retained Schur source

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana, independent
native Dot reviewer schur_source_review167. Parent
757581676bcc9c82f6413dee0b21aa0df3a0dc09. Reviewed exact manuscript
flat_schur_source167.md, blob dfb25b4a4c996a77d64fed09b78348ea2070acdd.
Scope is the explicitly specified flat Gaussian curl comparator, not
the retained interacting gauge law.

1. **Disintegration and scale.** With prescribed periods, the held
   observation in the common additive tree chart is linear in the curl.
   Fixing the two-mask exterior (which retains the tree and designated
   period cycles) leaves precisely the possible curls of edits supported
   on the two editable blocks. The covariance-(I) Gaussian on the exact
   curl subspace therefore disintegrates into an independent standard
   Gaussian on that innovation space and its orthogonal held component.
   An independent jointly held period label does not alter either
   covariance. Whiten the original (4/\beta) curl scale once, absorbing
   it into the quadratic form as in the R162 one-slot bound. The Schur
   (Q=J^*J) comes from (J=(I-\Pi_1)d_2), where (\Pi_1) projects onto
   the first editable curl range. On ((\ker Q)^perp),
   (C=JQ^{-1/2}) is an isometry onto (\mathrm{im},J). Null variations
   change no curl and are quotiented, not equipped with a Gaussian
   of infinite covariance. For arbitrary trimmed masks this does not
   require an (N^{-2}) lower bound on the smallest nonzero eigenvalue.

2. **Literal source and slow CDF.** First integrating the independent
   first innovation contributes only its quadratic trace; next removing
   the full held conditional mean gives the sum of the centered second
   innovation Wick quadratic with tensor (C^*K_pC) and the linear
   cross term (2W\cdot  C^* K_p F_H). Here (K_p) is the symmetric
   complexification of the literal R160 kernel, including covariance
   scaling; use the sesquilinear norm in estimates. Under the normalized
   retained Gaussian OU with rate (Q|_{(\ker Q)^perp}), rates are
   first-chaos (Q) and tensor second-chaos (Q\otimes I+I\otimes Q).
   The latter low projector is supported on the first-leg low
   projector. Its Hilbert–Schmidt tensor tail is bounded by the square
   of the full one-slot operator norm times the R166 low rank. The
   first-chaos term gets the same bound only after the Gaussian held
   average: its squared norm is (4|E_eta C^*K_p\Pi_H|_\mathrm{HS}^2)
   with held covariance (\Pi_H), bounded by
   (4|K_p|_\mathrm{op}^2\mathrm{rank}(E_eta)). No claim for an arbitrary
   fixed deterministic exterior; in particular such a held linear
   coefficient could be concentrated on the one soft direction.

3. **Pricing.** The combined scalar spectral measure's CDF is at most
   (\mathrm{poly}(\beta)(eta^2+V^{-1})) for (\eta\le1), and its total
   mass is at most (\mathrm{poly}(\beta)). For the first and second
   regularized inverse, integrate the CDF against, respectively,
   ((eta+\tau)^{-2}) and (2(eta+\tau)^{-3}) over ([0,1]) and
   bound the tail at 1 by total mass. The (eta^2) term is integrable
   for the first and logarithmic for the second. The finite rank
   leakage contributes (O(V^{-1}\tau^{-1})) and
   (O(V^{-1}\tau^{-2})), respectively. This avoids an incorrect
   assertion of uniform hard inverse estimates after protection.
   At (delta=a^{4/3}) the R157 price (a^{-2}K^8) times
   (delta^2+V^{-1}) gives (a^{34/15}+a^{38/5}), up to powers
   of (\beta). These are comparator contributions only.

4. **Conditional endpoint use.** Apply the exact R165 co-adapted
   martingale identity if the true comparison process has these
   actual prescribed marginal laws and the Gaussian side has the
   unit-time *retained OU* conditional kernel (frozen held labels).
   Its centered innovation source has the same CDF in the loss
   variable (1-e^{-s}) because its rate support is bounded on the
   first two chaoses. The squared smoothed norm is bounded by
   (\mathrm{poly}(\beta)[(j+1)^{-2}+V^{-1}]); its one-step drop gains
   another ((j+1)^{-1}) by factoring the multiplier
   (ell e^{-jell}) and bounding with the half-time smoothing.
   Summing square roots of the drops, then applying the genuine
   first marginal energy estimate as in R165, costs only
   (1+V^{-1/2}sqrt M) on that energy factor. Work on the last
   (M\wedge\lceil\delta^{-1/2}\rceil) steps of stationary marginals.
   At the cap the squared price is (a^{14/15}\mathrm{poly}(\beta));
   any strict exponent greater than (1/5) already pays the
   comparator at a single endpoint, with the cap removing any
   upper restriction on the original horizon. This OU kernel is
   not the original R164 Maxwell heat bath, nor is a coupling with
   inherited mass-source accuracy supplied. The omitted held
   predictor is completely fixed by this auxiliary kernel and
   needs its own estimate or compatibility in the real comparison.

Independent exact replay: `python3 -I -B r167_source_review/check_flat_schur_source167.py`
passed 625 rational finite fixtures for a four-dimensional orthogonal
block decomposition, a nontrivial Schur null direction, held linear term,
Wick centering and mixed first/second low projection. This is not a
formalization of the analytic probability/scaling claims.
