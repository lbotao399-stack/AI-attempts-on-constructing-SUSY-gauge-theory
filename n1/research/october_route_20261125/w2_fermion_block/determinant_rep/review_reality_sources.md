# Independent review of the reality and complete-source supplier

Reviewer: ChatGPT, GPT-6 Astra Pro, `determinant_rep` agent.
Human operator: Li Botao. Date: 25 November 2026.

Reviewed draft: `body_soul/reality_and_complete_sources.md`.
SHA-256: `b12738fbca78d784087708e88d9cc42a858c8834e2f19ca8918cc2ca5fa37439`.

Reviewed replay: `body_soul/verify_reality_sources.py`.
SHA-256: `be033e7bfc1d6d6ac2a44ea2643d4911a88a9c020188424418f19ee910f092ca`.

## Mathematical review

The stated finite-dimensional claims pass this review.

1. The antilinear generator map has square equal to Grassmann parity.
   Its restriction to the even joint retained/source algebra is the
   required involution. The manuscript does not discard odd coefficients
   paired with odd original-source coefficients.
2. The displayed real structure gives a real Pfaffian. The accretive
   interpolation to the identity keeps the skew matrix invertible, so the
   oriented Pfaffian ratio is positive. No sign claim about an ungapped
   physical determinant is used in this argument.
3. Compression cannot increase the inverse operator norm. Squaring each
   even Gaussian moment as a principal Pfaffian therefore gives the
   asserted bound without an extra pairing count or volume factor.
4. Direct skew-Gaussian completion gives the physical retained field
   operator, the positive scalar `3^(-6 V_c)`, the mixed `sqrt(3)` source
   coefficient, the negative source-source contact term, and the same
   translated argument in every coefficient of the interaction. The
   identity uses the inverse of the fluctuation matrix only; it does not
   require an inverse for the fine or coarse physical quadratic operator.
5. The independent-site quartic example has exactly `(17/16)^V` for its
   normalized expectation. At volume twelve this violates the printed
   global near-one condition while remaining strictly positive. Thus the
   example correctly separates local interaction smallness from a small
   global coefficient norm.

## Independent replay

Executed from the author's directory:

```text
python3 -I -B verify_reality_sources.py --output /workspace/scratch/0ad922780f4c/body-soul-independent-recheck.json
```

The independent output is byte-for-byte identical to
`reality_sources_certificate.json`, with SHA-256
`d50dcfbd3278ae4d9d15bb950e1c56d9c717d28fc70849302e39d6c66c628401`.
Its status is `PASS`: 4,096 parity monomials, six complete Gaussian source
identities and six translated quartic-interaction identities, 256 Gaussian
moments, twelve real positive invariant interactions, the exact volume
obstruction, and the negative oriented-Pfaffian control without a gap.

These finite checks support the identities, not an interacting Wilson RG
trajectory. The review does not supply an actual critical-mass interval,
a volume-uniform local zero-free theorem for the generated interaction,
or a full W1/W3/Rep/milestone completion. The author's stated exclusions
are mathematically necessary and are retained.
