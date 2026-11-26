# Relative signed normalization: fixed base orientations on the W5 mark collar

Conditional test only; no physical Pfaffian sign or C15 acceptance claimed. Use the original positive tagged law E and noise ratio R(z) of [W5 Eq. (4), (13)–(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md#L45-L275). Let W(z)=R(z)P(z), with a separately factored signed Pfaffian P and R(0)=1. Absent such a factor in the actual target, do not invent a signed denominator. A positive W5 body and its own E R(z) are distinct from the signed normalization. For a signed quotient normalized by P, the scalar E R divides numerator and signed denominator and cancels from their ratio.

Assume P(0) real with fixed orientation, and let Ω_+, Ω_−, Ω_0 be where it is positive, negative, and zero. These are measurable classes of **the real base**; never take the sign or phase of P(z) at complex marks. The classes can encode even/odd Pfaffian orientation when a separately proven parity supplies this sign; no identification of parity with physical tags is needed for the algebra. Define M_±=E[1_{Ω_±}|P(0)|], M=M_++M_->0, and

    D_+(z)=E[1_{Ω_+} W(z)], D_-(z)=−E[1_{Ω_-} W(z)],
    D_0(z)=E[1_{Ω_0} W(z)], D(z)=D_+(z)−D_-(z)+D_0(z).

In particular, D(0)=M_+−M_−. Zero-base Pfaffian atoms can acquire amplitude at nonzero marks; D_0 is generally not zero and must be included in estimates. Use a single global orientation so D(0)>0 if the base has nonzero sign; otherwise use absolute values and the complex disk about D(0).

For a fixed local bad event A as a subset of the real fine field, define on the prescribed closed complex polydisc

    sigma = |M_+−M_-|/M,
    eta ≥ sup_z E[|W(z)−W(0)|]/M,
    theta ≥ sup_z E[1_A |W(z)|]/M.

All three must refer to the **same original law**. Assume integrable domination so the sector integrals are holomorphic. Then the full signed normalization lies in the complex disk of radius M eta about D(0), and the trimmed normalization D_G=E[1_{A^c}W(z)] lies within M(eta+theta) of D(0). Thus a sufficient margin is

    sigma > eta + theta;
    inf |D| ≥ M(sigma−eta),   inf |D_G| ≥ M(sigma−eta−theta).
    sup |D_G/D−1| ≤ theta/(sigma−eta) < 1.

The log(D_G/D) power series converges uniformly, with absolute value ≤−log[1−theta/(sigma−eta)], and supports ordered mark-jet bounds through Cauchy (multi-index factorial and inverse radii for derivatives). This does not rescale the trimmed law; it bounds how much doing so would change the normalization. With original D retained, an amplitude numerator cut costs only its own bad weighted mass divided by M(sigma−eta). Strict margin is sufficient, not necessary; failure of this estimate is not proof of vanishing D.

Useful explicit input tests:
* To bound the movement, one may take eta=(E[1_{Ω_+} sup|W−W0|]+E[1_{Ω_-} sup|W−W0|]+E[1_{Ω_0}sup|W|])/M. Alternatively tighten via cancellations by certifying sup|D(z)−D(0)| directly.
* Positive-body comparison, if P0≥0: sigma=1 identically, with no cancellation. It still requires amplitude movement and weighted bad mass less than one. For a bounded marked body, theta≤(3/2) E[1_A sup_z|P(z)|]/M from W5. Bare unweighted probability p alone does not certify theta if |P|/M is large on A. If P is incorporated into the actual positive input law, use the bad probability of **that** law.
* For the signed case write f_minus=M_−/M after choosing positive global orientation. Then **missing physical input** is a volume-uniform, actual-chart bound f_minus < (1−eta−theta)/2, or any alternative denominator lower bound on precisely the original law. A merely positive but tiny real average sign is not enough for the complex collar. No branch-count, unweighted bad probability, or positive E R estimate establishes f_minus. Complex marked amplitudes do not preserve base sign pointwise. Even this signed margin does not supply the connected support estimates and forced restorations needed for full W5.

Exact fixtures (`python pfaffian_orientation_collar.py`): a strict three-atom signed collar gives sigma=4/5, eta=9/200, theta=21/200, trimmed floor 13/20 and relative loss ≤21/151. A different bounded-sign three-atom example at p=10^-4 gives sigma=eta=p² and theta=p(1+p), with a real zero at mark z=−p despite E R≡1. These fixtures use the same positive base law separately in each example and are tests of the inequality, not physical evidence.
