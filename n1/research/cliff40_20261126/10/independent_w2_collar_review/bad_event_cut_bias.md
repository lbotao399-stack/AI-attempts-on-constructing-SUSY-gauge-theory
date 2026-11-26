# Bias of a fixed bad-fine-field cut: original probability and signed Pfaffian

Conditional algebra only, not a tail estimate or C15 proof. The pinned [W5 normalized tagged law and complex noise ratio](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L275) uses the same real base law E on fine field and tags. Let A be the bad event on the unperturbed real fine field, G its complement, p=E[1_A], R(z) the true ratio of perturbed to base noise, and D_R(z)=E R(z). Do not move the event with z when taking derivatives. The ratio bounds below are only on the W5-admissible complex neighborhood; a mark changing incoming density or tag likelihood is not just R.

## Ordinary or operator-valued observable

Compare J(z)=E[R(z)F(z)]/D_R(z) to J_G(z)=E[1_G R(z)F(z)]/D_R(z). The denominator is unchanged, so the error is **exactly** E[1_A R(z)F(z)]/D_R(z). At the real base its norm is at most p B for ||F||_A≤B. Uniformly on the pinned W5 collar, ||R||∞≤3/2 and |D_R|≥1/2 imply at most 3 p B, with Cauchy derivative costs on the stated coarse radii. More generally replace p B by E[1_A ||F(z)||]; p alone is not a full amplitude bound. At z=0 with F≡1, the cut gives 1−p, not 1. Replacing the denominator with E[1_G R] instead gives the different *conditioned* law; the numerator subtraction does not authorize that replacement.

## If the observable is divided by a signed/amplitude normalization

Keep P, the signed or complex Pfaffian amplitude if factored out separately, distinct from the positive conditional law itself. Put

    T = E[R P]/D_R,      N = E[R P H]/D_R,
    T_G = E[1_G R P]/D_R, N_G = E[1_G R P H]/D_R.

Here T is the full original amplitude normalization of this signed ratio, not the scalar D_R already controlled by W5. With original T retained, the one-sided trimmed ratio N_G/T differs from N/T by at most ε_N/α if ||N−N_G||≤ε_N and |T|≥α>0. Replacing T by T_G would instead introduce an additional bias. If |T−T_G|≤ε_T<α,

    ||N/T − N_G/T_G|| ≤ ε_N/α + ||N_G|| ε_T/[α(α−ε_T)].

One may use ε_T≤3 E[1_A sup_z |P(z)|] and ε_N≤3 E[1_A sup_z ||P(z)H(z)||] under the pinned R bounds. Conditional positivity alone does not give a floor α for a separate signed or complex T. If a formulation instead puts a nonnegative P into its actual input density, p must be taken under that same law and cannot be recycled from a different sampling measure.

For logarithmic response in one direction, on a domain where both denominators are nonzero,

    |T'/T − T_G'/T_G|
      ≤ ε_T,1/α + |T_G'| ε_T/[α(α−ε_T)],

with ε_T,1≥|T'−T_G'|. This bound is about the actual weighted complement jet, not unweighted p. A convenient sufficient collar test for all jets: if T is analytic and |T|≥α on the collar, and ε_T/α=η<1 uniformly there, then the branch of log(T_G/T)=log(1−(T−T_G)/T) given by its power series has sup at most −log(1−η). Cauchy then costs the appropriate inverse radii (and multi-index factorials for derivatives). A real-axis denominator bound alone does not imply a nonzero complex collar. If the target is an interacting connected expansion, these one-point errors still supply neither rooted joint tails nor the W5 support-price margin.

## Exact stress test

In a normalized three-atom law, with bad mass p=1/10000, let P=(1,−1,−1), and let R≡1. Give the first good atom mass (1+p²)/2, the second good atom mass (1−2p−p²)/2. Then both |P| and the test observable |H| are bounded by 1. Full T=p² while T_G=p+p², despite |T−T_G|=p. Choosing H=1 on the first atom only gives signed ratio gap 500000005000/10001. Perturb P by adding z·1_A. At z=0 the original log-derivative equals 1/p=10000, whereas the good-only derivative is zero. The full T has a zero at z=−p, even though D_R(z)=1 identically. Transferring p²/2 between the two good atom masses yields exact full T=0 but T_G=p>0.

Reproduce with `python bad_event_cut_bias.py`. All atom values and outcomes are exact rational calculations and do not estimate the physical Pfaffian.
