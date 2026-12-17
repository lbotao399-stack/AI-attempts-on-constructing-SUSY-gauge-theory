# Exact first-variation selection for the bounded physical mark

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`a3907cbdd0dac3f01914f9bd83a5c75b45dae8d0`.

**Status.** This note identifies the complete linear support, about a safe
Cartan flat field in the smooth comparator chart specified below, of the
bounded terminal discrepancy introduced in #614. It is an exact finite-cutoff
selection theorem. It does not estimate the surviving modes under the
interacting law, close C14--C18, or change a score.

## 1. Actual mark and physical covariance

Keep `N=32c`, with `c=3^j`, and the complete transported physical row
`Q_c` of [the exact blocking construction](uv20_exact_blocking.md). Each
terminal row is rooted at `cX`; its coefficient on every fine site in that
cell is `c^(-2)`, and the actual hierarchical tree transport is retained.
Let `a>0` be the single fixed reduced strength chosen in
[the flat-margin note](overlap_reduced_mark_flat_margin_dec16.md). The
terminal circle matrix and bounded mark are

```
F_a(U) = m_a(U) = (1/4) Tr(1-Re A_a(U)),       0 <= F_a <= 3*32^4. (1)
```

No inverse is used in (1). On an exact terminal kernel its zero singular
directions contribute directly. At a safe commuting flat field `H` whose
temporal holonomy has distance at least `h>0` from thermal resonance, the
flat lower bound makes the massless `D(H)` invertible. The admitted Wilson
kernel also has its uniform sign gap. Therefore `F_a` is real analytic in a
finite link-coordinate neighbourhood of `H`. This local differentiability
claim is not extended across an accidental or topological kernel.

The full physical construction is gauge covariant. If `g` is a fine gauge
transformation, `D(U^g)` and `Q_c(U^g)` are intertwined by the fine and
terminal adjoint actions, so `A_a(U^g)` is terminally conjugate to `A_a(U)`.
Thus `F_a(U^g)=F_a(U)`. Translation by `cz`, `z in Z^4`, maps every rooted
hierarchical cell and seam sign to the corresponding rooted cell and
terminally conjugates `A_a`. Hence

```
F_a(T_(cz) U) = F_a(U).                                          (2)
```

In general a one-site translation moves the fixed blocking partition and is
not a symmetry of this observable. Equation (2), not fine-translation
invariance, is the exact input below.

## 2. Block-alias theorem

Use fine Fourier momenta `p_mu=2*pi*n_mu/N`. Let `B_(p,r)` be an
infinitesimal link perturbation about `H`, with momentum `p` and adjoint
Cartan weight `r=0,+1,-1`. Differentiating (2) at the translation-invariant
flat field gives, for every `z in Z^4`,

```
DF_a(H)[B_(p,r)]
 = exp(i c p.z) DF_a(H)[B_(p,r)].                                (3)
```

Consequently

```
DF_a(H)[B_(p,r)] = 0
unless exp(i c p_mu)=1 for all mu.                               (4)
```

Equivalently the only possible Fourier support is

```
p_mu = 2*pi*k_mu/c,       k_mu in {0,...,c-1}.                   (5)
```

These are the modes aliased to zero momentum by the physical terminal
blocking. The statement includes the variation of every transported row in
`Q_c`; treating `Q_c` as a fixed soft probe would not prove (2)--(5).

There are two further exact eliminations. First, the stabilizer of a
noncentral Cartan flat field contains the global Cartan circle. Gauge
invariance gives

```
DF_a(H)[B_(p,r)] = 0                  for r=+1 or r=-1.           (6)
```

At a linkwise central flat representative the full global `SU(2)` stabilizer kills every
adjoint colour component at first order. Second, differentiating gauge
invariance along an infinitesimal gauge orbit gives

```
DF_a(H)[nabla_H omega] = 0.                                     (7)
```

Thus at a noncentral flat field the only possible first variation is carried
by neutral, gauge-transverse block-alias modes.

## 3. Flat comparator and conditional prediction

Let `H_sharp` be the measurable commuting flat comparator of #613--#614.
Work in a smooth holonomy chart, away from Weyl identifications and the
thermal transition region. Assume `H_sharp(H)=H`, and assume its differential
is the flat-toron extraction: it is the identity on the four neutral constant
flat-link directions and vanishes on the chosen non-toron Fourier, charged,
and gauge-orbit directions. The weaker condition
`DF_a(H) DH_sharp(H)=0` on those non-toron directions is sufficient. For

```
z(U) = F_a(U)-F_a(H_sharp(U)),                                  (8)
```

the `p=0`, neutral flat-toron derivative cancels exactly. Combining
(4), (6), and (7),

```
Dz(H)[B] = Dz(H)[B_alias],                                      (9)
```

where `B_alias` contains only nonzero neutral transverse momenta satisfying
(5). Equation (9) is a support statement, not a norm estimate and not a
global differentiability statement for `H_sharp`.

If a perturbative conditioning `G` is translation invariant and its chosen
link logarithm is centered mode by mode, then the conditional mean of the
linear term in (9) vanishes. In that chart the prediction variable of #614
therefore starts with the quadratic term. This last sentence is conditional
on the existence of that centered logarithmic chart; it is not asserted for
the unrestricted top law.

For any twice differentiable path `U(t)` staying in the chart with
`U(0)=H` and `B=U'(0)`, Taylor's
formula keeps the full remainder:

```
z(U(1)) = Dz(H)[B_alias]
        + integral_0^1 (1-t) D^2z(U(t))[U'(t),U'(t)] dt
        + integral_0^1 (1-t) Dz(U(t))[U''(t)] dt.               (10)
```

For exponential link paths the last term is part of the nonlinear gauge
remainder. No cutoff-uniform bound on either integral is claimed.

## 4. Consequence for the normalization route

The bounded supplier from #614 remains

```
b_a + sqrt(v_a+q_a) <= 15/16-epsilon.                            (11)
```

The present theorem sharpens the perturbative interface for `q_a`: a valid
one- or two-loop estimate need not control a general linear functional. It
must control the neutral transverse alias list in (5), including the
field-dependence of the hierarchical transports, and then bound the complete
nonlinear remainder in (10). Chiral circle identities keep the scalar mark
bounded but do not remove this alias list.

The theorem passes the requested obstruction tests as follows.

* **Thermal resonance.** The derivative theorem is used only on the smooth
  safe chart. Resonant and transition fields remain in `b_a`; no derivative
  at a resonant kernel is asserted.
* **Accidental kernels.** Formula (1) remains defined there, but analytic
  perturbation theory is not invoked. Their full mark remains in (11).
* **Charged saturation.** Charged modes vanish only at first order about a
  Cartan flat field. They return in the second derivative and retain all
  terminal image multiplicities.
* **Aliasing.** The nonzero list (5) is not discarded. It is exactly the
  in-block transport obstruction that a loop estimate must pay.

An extensive clipped-pressure error still cannot control one low quartet or
(11). The translated `beta^(-3/50)` gain becomes useful only if cyclic
control reaches the alias contribution and the remainder; any persistent
noncontact term at fixed relative strength still needs at least
`beta^(3/50)` cyclic growth.

Replay the finite representation tests with

```sh
python3 -I -B check_overlap_mark_alias_selection_dec17.py
```

They check the four-dimensional alias support, the abstract toron-extraction
differential hypothesis, Cartan and
central stabilizer averages, a longitudinal Ward contraction, and conjugacy
invariance of the terminal-circle mark. They do not sample the interacting
gauge law.
