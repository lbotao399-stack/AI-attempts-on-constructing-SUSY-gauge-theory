# Exact chiral variance budget for the bounded terminal mark

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`5941aad74c3c2e9b9551189d931c1359fd248120`.

**Status.** This note rewrites the fixed-strength mean bounded mark exactly as
the sum of a prediction bias and the positive chiral variance. It retains the
variance of every discarded conditional mean. It is an exact reduction, not
the missing interacting bound; it does not close C14--C18 or change a score.

## 1. One physical law and one terminal frame

Use the fixed reduced strength `a` of #613 and the exactly equivalent
translated-origin top law of #616, with the corrected averaged-holonomy
comparator of #617 when a flat predictor is desired. A sample is `(s,U)`,
where `s` labels a translated origin of the same complete physical source.
Identify its terminal lattice with one fixed terminal lattice by the unitary
terminal translation `R_s`, including the thermal seam sign, and put

```
A = R_s^* A_s(U) R_s.                                           (1)
```

This is only a common coordinate frame. It does not average regulators or
replace the physical source. Trace, singular values and the mark are
unchanged. On every field, including terminal kernel blocks,

```
Re A=A^*A=AA^*,       ||A||_op<=1,
m=(1/4)Tr(1-Re A),    0<=m<=l,        l=3*32^4.                 (2)
```

The enlarged-law mean is the original fixed-origin quantity `d_0=E m`.

## 2. Exact conditional identity

Let `G` be any conditioning sigma-algebra and define

```
M_G=E[A|G],
V_G=E[(A-M_G)^*(A-M_G)|G].                                     (3)
```

All matrices are bounded, so these conditional expectations exist without
an inverse moment. The circle identity gives

```
V_G=Re M_G-M_G^*M_G>=0.                                        (4)
```

Also

```
(1-M_G)^*(1-M_G)
 =1-2Re M_G+M_G^*M_G.                                          (5)
```

Adding (4) and (5), taking the trace and conditional expectation, yields the
exact budget

```
E[m|G]
 =(1/4){||1-M_G||_HS^2+Tr V_G},
d_0=(1/4)E{||1-M_G||_HS^2+Tr V_G}.                              (6)
```

Algebraically, (6) is the choice `B=1` in the regression identity (1) of
`overlap_terminal_prediction_dec16.md`. The present use is its
origin-aligned, arbitrary-conditioning form, with the two positive pieces
identified respectively as prediction and the chiral quartic variance; no
new terminal-circle claim is made.

Therefore, for fixed `epsilon>0`,

```
E||1-M_G||_HS^2+E Tr V_G <=4(1-epsilon)                         (7)
```

is equivalent to `d_0<=1-epsilon`. By #614 it implies the explicit positive
fixed-threshold event for the least singular value of the actual full-strength
terminal quadratic. Equation (7) is one power of the physical auxiliary
density and contains no fine inverse.

At a deterministic safe flat comparator, (2) gives

```
||1-A_flat||_HS^2=4m_a(H_av)<=1/4.                              (8)
```

Thus the exact remaining budget in (7) is `15/4-4epsilon`; there is no
terminal-rank factor in the flat contribution.

## 3. Discarded conditional means are retained exactly

Let `G_0` be coarser than `G_1`, and write `M_i,V_i` for (3). Conditional
orthogonality gives

```
V_0=E[V_1|G_0]
    +E[(M_1-M_0)^*(M_1-M_0)|G_0],                               (9)
```

while

```
E[||1-M_1||_HS^2|G_0]
 =||1-M_0||_HS^2
  +E[||M_1-M_0||_HS^2|G_0].                                   (10)
```

Combining (9)--(10), the conditional-mean variance moves with opposite signs
between the variance and prediction pieces, and their sum stays exactly (6).
Consequently a variance estimate alone cannot prove normalization: every
variance removed by finer prediction reappears in the squared prediction
bias. Conversely, no extra change-of-density factor is paid when both pieces
are estimated together.

## 4. Chiral quartic interface

Let `G_phys=G join sigma(s)` also contain the translated-origin label and its
terminal-frame data, and write `M_phys,V_phys` for (3) at this finer
conditioning. The connected four-gluino coefficient of each physical source
is the one in `overlap_quartic_chiral_flow_dec16.md`, equation (3). Its
displayed contraction contains the matrix `V_phys` **and** a separate
index-covariance bilinear. Thus `V_phys` is recovered only after that
index-covariance term is retained and accounted for; it is not legitimate to
delete the term or call the uncorrected contraction `V_phys`.

For a conditioning that forgets the origin label, (9) gives

```
V_G=E[V_phys|G]
    +E[(M_phys-M_G)^*(M_phys-M_G)|G].                            (11)
```

The first term is supplied, after the index correction, by the physical
connected quartics origin by origin. The second is precisely the positive
variance of the discarded origin/finer conditional mean. It is not a
connected coefficient of one fixed physical source and must be kept
separately.

The other term in (7), `||1-M_G||_HS^2`, is the matrix prediction budget.
#616--#617 prove vanishing first variation only for the **scalar total mark**,
equivalently the sum in (6), not for this matrix term or `Tr V_G` separately.
Therefore a one-/two-loop proof may start at quadratic order only if it
estimates the combined scalar budget, or after an additional matrix
first-variation theorem. Bounding the two positive pieces independently can
lose the known first-order cancellation. The identity itself supplies no
cutoff-uniform estimate.

Thermal resonance and comparator-chart transitions remain in the bounded
bad-region contribution when the safe cutoff is used. Exact and accidental
kernels are included by the zero blocks in (2). Charged sectors and all image
multiplicities contribute to the full terminal traces in (6)--(11); they are
not removed by the first-variation cancellation.

The extensive clipped-pressure error does not bound either term in (7). The
translated `beta^(-3/50)` gain is useful only if cyclic control reaches their
sum; a persistent noncontact quartic or prediction term at fixed relative
strength still needs at least `beta^(3/50)` cyclic growth.

Replay:

```sh
python3 -I -B check_overlap_chiral_mark_budget_dec17.py
```

The checker verifies (2), (4)--(6), the two-level identities (9)--(10),
terminal kernel blocks and unitary frame invariance on finite complete
matrices. It does not evaluate the interacting gauge integral or the physical
four-gluino coefficient.
