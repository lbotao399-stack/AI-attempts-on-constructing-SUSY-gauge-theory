# Distinct review: full physical current faithfulness

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: `/root/b08_force_signal`, same actual AI model family.
This is an internal AI mathematical review, not external human
refereeing or formal verification. The reviewer authored the separate
running-domain component and did not author this signal component.

**Decision: accept the stated finite physical theorem.** For the
original Wilson–Majorana theory, all admitted masses and positive
couplings in the note, the full spatially summed two-step current is
nonzero on the original physical Hilbert space. The original thermal
amplitudes satisfy `c2 > |c1|`. No absolute or cutoff-uniform signal
margin, strict Wronskian or nonzero mixed Ward determinant is accepted.

## Exact object reviewed and actual replay

- Proof: `signal/full_physical_chi_faithfulness.md`, 16,185 bytes,
  SHA-256 `e3b314c69a94f438107aa726cf397376010fc1cad520c7f49825f6e467a03c17`.
- Verifier SHA-256:
  `56e01db751811cd2d4e0296715cab165411de5a57f8745782b72fa5d9ea3dd32`.
- Frozen certificate SHA-256:
  `062ed04a1e067b5d9fa48a4545d40a8cfdd6ad9580c8d637fe5eeaf7b24c4a43`.
- Exact source registry SHA-256:
  `b61eb750719f353adf6c50db9df416c7f74885b86f331d9e86821d659af92400`.

The reviewer actually executed the following script with its absolute
checkout path; this is the equivalent command from the packet root:

```sh
python3 -I -B signal/verify_full_physical_chi_faithfulness.py --check
```

Exit code zero. The output reported that the
complete six-mode fixture was checked on all 64 states and that all
**46 named exact checks** matched the frozen certificate. The registry
checks all 11 pinned source copies. The finite fixture retains all
four output spinor rows and all three colors; it is expressly an
auxiliary rational-complex source-map calculation, not an evaluation
of the original compact gauge integral.

## Analytic checks

1. **Original source, including both electric halves.** The reviewer
   compared the source placement with the pinned Wronskian equation
   (8) and the temporal-clover theorem's equation (1). A left derivative
   of the central link in the future plaquette has the positive
   `beta q / 2` factor; the past plaquette has the negative factor.
   The right derivatives on incoming bonds have the corresponding
   based signs. Haar integration by parts therefore gives the exact
   anticommutator in equation (3), including the derivative of the
   full middle density. The canonical field stays inside its original
   coherent source map. The outer canonical scalar is nonzero and
   unchanged. The magnetic term and all coefficient-derivative terms
   remain in the full operator.
2. **Complete source-map injectivity.** The coherent outer product has
   the same number of independent matrix entries as the entire
   Grassmann algebra has monomials. Complementary Berezin pairing is
   bijective, and multiplication by the full Grassmann exponential has
   its exact inverse. This proves injectivity for every full linear
   Majorana row without assuming a background spacetime inverse.
3. **The differential core argument is valid.** At a fixed finite
   regulator the positive middle density gives bounded smooth outer
   factors and bounded inverses. The exact Wilson convolution is
   injective and smoothing, with both properties preserved on the
   original physical space. If its double sandwich of the first-order
   middle expression vanished, integration by parts and injectivity
   make the formal adjoint vanish on every smooth physical test.
   A second integration by parts makes the middle expression vanish
   there. No inverse transfer power or unproved graph-norm core
   approximation is needed.
4. **The physical commutator is nonzero.** The plaquette test is gauge
   invariant. Its two nonzero origin derivatives have opposite signs;
   the full Clifford coefficient has adjoint square `I4/2`. Distinct
   site Majorana variables cannot cancel that coefficient. The two
   disjoint noncommuting loop holonomies leave only the center as a
   gauge stabilizer, and that center acts trivially on the complete
   adjoint Fock space. The explicit local frame from their axes and
   cross products permits an arbitrary Fock value in a smooth physical
   section. Continuity then makes the nonzero multiplication nonzero
   on a set of positive Haar measure. This is a physical-space witness,
   not only a colored kinematic vector.
5. **Both thermal orientations supply strict positivity.** The
   existing complete spectral cone has `b_j >= |a_j|` and retains
   the equal-energy terms and both orientations. A nonzero bounded
   current on a positive injective transfer has at least one nonzero
   matrix element with finite energies. The exact identity
   `cosh(u) - |sinh(u)| = exp(-|u|)` then gives a strictly positive
   contribution to `c2 - |c1|`. No lower bound uniform in the number
   of sites or in the inverse coupling follows from that argument.

## Precision and scope

During review the canonical-source sentence was shortened to refer
directly to the exact original placement, and the local frame was
written using the first axis and the full cross product. These changes
remove unnecessary ambiguities; the frozen objects above include them.

The theorem establishes the denominator needed to define the complete
current columns throughout its finite domain. It does not remove their
possibly severe size dependence, prove a physical gap, or locate a
critical mass. The old complete thermal counterexample with a zero
Wronskian and zero Ward determinant is fully compatible with this
strict current norm. Original B08 remains open.
