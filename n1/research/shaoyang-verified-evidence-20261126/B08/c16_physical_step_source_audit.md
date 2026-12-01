# C16: the actual one-loop finite part, and a quantitative one-step bridge

**Disposition:** C16 remains open. This distinguishes the original Wilson–Majorana real compact map, C09's perturbative piece, and the pure-YM analogy. No alternate regulator and no numerical matching constant are substituted.

## Exact source

The [Wilson–Majorana compact proof, fixed d933ca6, (12)–(16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/research/stage30_20261124/wilson/ward/compact_one_loop.md#L298-L440) identifies the native one-loop finite step, in a common subtraction, as

    g_out^(-2) - g_in^(-2) = -6/(4π)^2 log 9 + Δ_match,
    Δ_match = c_W - c_coarse.

c_W is the original Wilson projected finite part; c_coarse is the projected finite part of the actual stationary Schur-lift coarse vertices, in the same subtraction momentum, infrared pin/thermal treatment, orientation and gauge normalization. Their difference can equivalently be extracted as the curvature-square coefficient of the fiber one-loop action

    A1(v) = 1/2 log det H_f(v) - log J_H(v)
            - log[3^(-6Vc) Pf(C L(v))/Pf(C)]

after accounting for the displayed logarithm and applying the same prescribed projection. Each factor is evaluated at the actual fiber minimum, with the original ordered product of three edge links. This is **not** the flat holonomy channel or just the constrained-gauge log determinant. The coarse gauge residue is exactly 3^(-4)·3²·9/p²=1/p² in integrated link units (14); the exact coarse fermion is (15), including its contact I/3. The retained coarse Pfaffian is not inserted again inside (13). Absolute signs, infrared windings and finite anisotropic terms must survive the extraction; native original based-plaquette separately has two projections (Maxwell responses 8 and 4), not a scalar Wilson matching substitute. [Based-plaquette source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/based_one_loop/README.md#L42-L70).

## Narrow real interacting foothold, not H1 yet

The cited Wilson proof lines 316–326 establishes a coefficientwise O(g²) saddle error, also after a fixed number of background/source derivatives, on a fixed finite fiber with explicit physical Haar and lifted Majorana amplitudes. The complementary action gap in lines 294–296 has no cutoff-uniform reserve. That gives an actual **local** parameterized quantitative target, not an all-depth step:

Let I(v) be the source-free lifted fiber integral with retained gluino set to zero, and let the rescaled leading factor be A(v)>0 along a compact real test chart. Set r(v,g)=I(v)/(g^d exp[-S*(v)/g²] A(v))−1, excluding constant normalization. For a prescribed local probe direction v(t), if outward |r|≤ε<1, |∂_t r|≤ε1 and |∂²_t r|≤ε2, then the second-jet error on −log I is at most

    ε2/(1−ε) + ε1²/(1−ε)².

Proof is two derivatives of −log(1+r); about the original thermal chart it requires bounds along the actual probes and v(t), not smooth limiting background alone. If the projector is a sum of directional second jets, multiply by absolute weights and the physical normalization. This shows how a derivative-strength real normalized fiber remainder would produce a finite numerical correction to the genuine local coupling. The positivity/absence of zeros of this rescaled lifted density on the named chart must be checked; it is not a statement about positivity of the retained coarse or thermal signed measure. And even this result does not identify a fixed physical output coupling until the actual scheme-dependent coordinate on the full coarse measure and its relation to this jet are supplied. Retain all generated parameters and normalized source entries.

## Shooting target and shortest acceptable evidence

At block side 3 and convention β=g^(-2), reverse flow orientation gives β_f−β_c= s log 3−Δ_match+R, s=3/(4π²). The pinned [H1 audit and Remark 3.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/14_coupled_shooting.md#L322-L336) demands |β_f−β_c−s log3|≤(s/4)log3≈0.02087 on admitted common histories. If using this center, an outward |Δ_match|+|R|≤(s/4)log 3 suffices. Preferred if finite mismatch is not negligible: center using s log3−d for an interval midpoint/enclosed constant d, feed half-width plus |R| into Remark 3.2, and prove its strict face/window conditions on the **same** full history domain. β=4/g² multiplies every drift, width and remainder by four; it cannot be mixed with the Ward bare convention without conversion. Arbitrary one-step constants must not be silently repeated at all levels as if the new action were again Wilson.

Deliver first: a positive-width real step domain with fixed original pairing and source data, declared physical β extractor and projection, certified finite part interval or strict direct finite-g β-face signs, signed normalized full-output bounds incl. relevance/mass drift. For full C16 rather than this one-step milestone, additionally establish an invariant admitted domain/iteration with uniform remainder widths and physical-scale endpoint calibration. The [C16 catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/milestones/catalog.md#c16) makes all three required. Neither a one-loop matching quadrature, original N42 fixed-bare root, pure-YM variable-block widths, nor the free coarse Wilson mass reduction supplies it.

Alternate route bypasses perturbative matching: certify actual normalized physical-coordinate images on full coupling and mass faces at side 3, composing with a single supported history and next-input admission, then use general windows/Poincaré–Miranda. This removes the separate numerical Δ_match computation, not the bound or uniform-history burden. No positive-width interacting history with these inputs is presently identified.
