# Exact origin averaging removes the bounded-mark linear term

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`de632ab2bf26a97b6b91679a619786e26942b49e`.

**Status.** This is an exact reformulation of the single physical-source
mean mark. It restores fine-translation covariance by averaging translated
origins of that same source and proves that the safe-flat discrepancy has no
linear term. It does not bound the quadratic remainder under the interacting
law, close C14--C18, or change a score.

## 1. Translated copies of one physical source

Keep `N=32c`, `c=3^j`, the fixed reduced strength `a` of #613, and the
actual hierarchical terminal row map `Q_c`. For each block origin

```
s in S={0,...,c-1}^4,
```

translate the complete blocking partition, every hierarchical tree path and
the thermal seam signs by `s`. Denote the resulting physical top coefficient,
terminal circle matrix and bounded mark by

```
p_s(U),       A_s(U),       m_s(U)=(1/4)Tr(1-Re A_s(U)).          (1)
```

These are not soft probes: each `Q_c^s` is the same complete physical source
with a translated origin. Fine translation `T_s`, including its thermal spin
sign, gives exact covariance

```
p_s(U)=p_0(T_(-s)U),       m_s(U)=m_0(T_(-s)U).                  (2)
```

The original gauge weight and Haar measure are translation invariant.
Therefore every translated partition has the same normalization and mean:

```
Z_a^s=integral p_s dmu_beta=Z_a^0,
d_s=(Z_a^s)^(-1) integral p_s m_s dmu_beta=d_0.                 (3)
```

No estimate and no comparison of different regulators enters (3).

## 2. The exactly equivalent enlarged top law

Define

```
p_bar(U)=|S|^(-1) sum_s p_s(U),
m_bar(U)= [sum_s p_s(U)m_s(U)]/[sum_s p_s(U)]                   (4)
```

when the denominator is positive, and set `m_bar=0` when it is zero. Then

```
0<=m_bar<=l,       l=3*32^4,
integral p_bar dmu_beta=Z_a^0,
E_bar m_bar=d_0.                                                (5)
```

Equivalently, first choose `s` uniformly and then use density `p_s/Z_a^0`.
The mean in (5) is exactly the mean required by the one-strength theorem for
the original source. Thus a strict bound `E_bar m_bar<1` proves the original
normalization result and its full-strength least-singular-value event; no
event for the mixture is substituted for the physical event.

The joint action

```
(s,U) -> (s+t mod c, T_t U)                                    (6)
```

preserves the enlarged law. Because each fixed-origin construction is already
covariant under translations by `c`, summing all origins modulo `c` gives

```
p_bar(T_t U)=p_bar(U),       m_bar(T_t U)=m_bar(U)               (7)
```

for every one-site translation `t`. Gauge covariance similarly makes both
quantities gauge invariant. This is an exact symmetry average of equivalent
physical sources, not evidence pooling across routes.

## 3. Complete first-order cancellation

Let `H` be a safe commuting Cartan flat field with temporal distance at least
`h>0` from resonance. Every `p_s(H)` has the same positive value and every
`m_s(H)` has the same value. Hence differentiating the quotient in (4) gives

```
Dm_bar(H)[B]=|S|^(-1) sum_s Dm_s(H)[B].                          (8)
```

All derivatives of the weights `p_s` cancel in (8). By (7), the right hand
side is a fine-translation-invariant linear functional. It therefore
annihilates every nonzero fine Fourier momentum, including every block-alias
mode left by #615.

The global Cartan stabilizer kills the charged root directions, and gauge
invariance kills infinitesimal gauge-orbit directions. Only the four neutral
constant flat-link directions can remain. Use the averaged-holonomy
comparator `H_av` constructed in
`overlap_averaged_holonomy_comparator_dec17.md`. In its smooth nonresonant
chart its differential extracts exactly those four flat-toron directions.
Since the flat origin-averaged mark equals the ordinary flat mark, the
discrepancy

```
z_bar(U)=m_bar(U)-m_bar(H_av(U))                                 (9)
```

obeys the complete cancellation

```
Dz_bar(H)[B]=0                                                   (10)
```

for every link perturbation `B`. At a linkwise central flat representative,
the full global `SU(2)` stabilizer replaces the Cartan argument.

This is stronger than treating the transported source as fixed: the
field-dependence of every shifted hierarchical tree is present in each term
of (8), and it is the exact origin sum that restores one-site translation.

## 4. Bounded variance gate in the enlarged law

Let `f_av` be the translation-invariant safe-holonomy cutoff constructed
with `H_av` in `overlap_averaged_holonomy_comparator_dec17.md`, and let `G`
contain `H_av` and `f_av`. With expectation in the enlarged law,
put

```
z_mean=E_bar[z_bar|G],
v_bar=E_bar[f_av(z_bar-z_mean)^2],
q_bar=E_bar[f_av z_mean^2],
b_bar=E_bar[(1-f_av)m_bar].                                    (11)
```

The conditional orthogonality proof of #614 is unchanged:

```
E_bar[f_av z_bar^2]=v_bar+q_bar,
d_0<=1/16+b_bar+sqrt(v_bar+q_bar).                              (12)
```

Thus

```
b_bar+sqrt(v_bar+q_bar)<=15/16-epsilon                          (13)
```

is an exact sufficient supplier for the original fixed-origin physical
normalization. Equation (10) says that, in a valid perturbative chart, the
prediction begins at quadratic order. It does not bound `v_bar`, `q_bar`, or
the Taylor remainder.

Thermal resonance and its transition region remain in `b_bar`. Exact and
accidental kernels are retained in every `m_s` and hence in the convex mark
`m_bar`; configurations on which all `p_s` vanish have zero enlarged density.
Charged modes return in the quadratic remainder with their full terminal
image multiplicities. No fixed-origin source is declared pointwise equal to
the averaged one; only the exact integral identities (3)--(5) are used.

This removes the linear alias obstruction but leaves the actual hard task:
a one-/two-loop bound with a uniform nonlinear remainder for (13) in original
vacuum units. An extensive clipped-pressure error still does not control this
bounded scalar. The `beta^(-3/50)` gain helps only if cyclic control reaches
the quadratic remainder; a persistent noncontact term at fixed relative
strength still needs at least `beta^(3/50)` cyclic growth.

Replay:

```sh
python3 -I -B check_overlap_mark_origin_average_dec17.py
```

The checker verifies exact finite-orbit normalization, equality of all
translated mean marks, the weighted-mixture identity, cancellation of weight
derivatives in (8), restoration of one-site Fourier selection, and toron
subtraction. It does not integrate the physical gauge law.
