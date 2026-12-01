# Cliff40 18: signed terminal normalization on an admitted interacting class

Task [#152](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/152),
parent #121, umbrella #134. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/terminal_normalization`.
Main input: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Regulator: the full compact Wilson gauge action with one adjoint
Wilson–Majorana field and antiperiodic temporal fermions.

**Bounded result:** an explicit positive terminal partition constant,
independent of ultraviolet cutoff at fixed physical period, on a nonempty
interacting endpoint class. A flat holonomy obstruction and a complete
reference-based signed good/complement criterion are also proved.
Admission of the actual tuned histories remains open. No official milestone
or score is changed. Lean status: not formalized or compiled.

## What was calculated

[The full proof](terminal_normalization.md) preserves all four spinor entries,
three adjoint colours, the exact scalar vacuum factor, every Pfaffian sign,
and the entire original source family. Its useful conclusions are:

1. The complete antiperiodic `D_{0,1}` reference has singular-value gap at
   least `(1/2 + L_p/pi)^(-1)`, a distinct accretivity gap one half the square
   of that value, and the exact full-colour Pfaffian product in equation (10).
2. A flat temporal Polyakov loop `i sigma_3` cancels antiperiodicity for two
   colour directions and creates eight full-spinor zero modes. All plaquettes
   remain one. The proof covers the literal October terminal periods
   `4 | L_p`; the verifier applies the actual Wilson stencil on `4^4` sites.
3. The actual signed terminal integral has the lower bound (21) whenever
   its actual body mass and full inverse-free complement price satisfy
   (19)–(20). No field sector is removed from the integral.
4. A direct Haar-neighborhood calculation gives the explicit positive
   constant (30) for the full compact mass-zero Wilson endpoint. Arbitrary
   complete real gauge-invariant higher interactions in the stated global
   norm ball retain at least half that constant. A nonzero local quartic
   supplies a concrete interacting example.
5. The existing physical-transfer theorem supplies a stronger **imported**
   unperturbed bound. Its new full-soul extension on the original signed
   bare-mass interval `|m| <= 1/2592` is:

   - At internal norm radius `sqrt(2592/20737)`, the entire zero-source soul
     may have global norm at most
     `log[1 + (2591/20737)^(6V)/2]`.
   - The signed partition is then at least
     `(2591/2592)^(6V) Z_gauge / 2`.
   - At any complete original source norm bounded by `M_p`, the normalized
     source norm is at most `2 (20737/2591)^(6V) exp(M_p)`.

The exact same `Z_gauge` cancels from the last source ratio. For
`beta <= beta_bar_p`, the absolute vacuum-subtracted lower bound is
`(2591/2592)^(6V) exp(-12 beta_bar_p V)/2`. Dependence on physical volume is
explicit; no volume-uniform or all-history theorem follows.

## Files and reproduction

- [terminal_normalization.md](terminal_normalization.md): analytic proof and
  exact scope, including the original scalar/Pfaffian normalization.
- [verify_terminal_normalization.py](verify_terminal_normalization.py): exact
  rational/symbolic finite checks; no floating-point arithmetic.
- [terminal_certificate.json](terminal_certificate.json): deterministic
  results, counts, proof/program hashes and negative controls.
- [terminal_coefficients.json](terminal_coefficients.json): all 49,152 exact
  finite internal/source coefficients across the six fixtures, including
  all zeros and the singular holonomy example.
- [source_registry.json](source_registry.json): immutable source pins and
  local-byte hashes.
- [CONTINUE.md](CONTINUE.md): acceptance mapping and the next actual supplier.

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/18/verify_terminal_normalization.py --check
```

The finite checks include 24,576 complete exterior/minor identities, 12,288
even-minor operator bounds, 20,480 full normalized source-contact coefficients,
and 24,576 entries of the literal Wilson action on the eight zero modes of
the actual `4^4` thermal lattice. Five negative controls are retained.

One development failure caught the incorrectly written scalar check for a
positive-mass one-link fixture. The complete Pfaffian computation showed
that the exact factor is `(m+2)^2 [(m+1+cos(theta))^2+sin(theta)^2]^2`.
The scalar check was corrected; no analytic theorem or acceptance criterion
was weakened. Review also corrected the terminal-period description to the
literal October `4 | L_p` contract, distinguished raw and normalized Berezin
integrals, and made the Gaussian-reference change explicit.

Separate reviews are internal AI reviews, not external human refereeing or
Lean verification. Their records are added after independent replay.
