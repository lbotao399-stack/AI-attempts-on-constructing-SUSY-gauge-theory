# Independent review: Cliff40 task 01 / Issue #135

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, distinct agent
/root/cliff_task_audit. Author: /root/odd_calendar.
Review date: 25 November 2026 UTC. This is an internal AI review by a
separate agent in the same model family, not external human refereeing or
Lean verification.

Main input: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Reviewed scope: all eight frozen files in
`n1/research/cliff40_20261126/01/`.
The companion receipt identifies every reviewed byte by SHA256 and Git blob
SHA1. The reviewer read the full two analytic proofs and verifier, checked
the final README and continuation, and independently executed the final
frozen verifier.

## Decision

**Accept the bounded exact-kernel, bare-gap and numerical-calendar result.**
This acceptance does not establish the actual interacting next-step
hypotheses, complete C15, or a construction score increment. The official
Wilson–Majorana score stays 40/100.

The proofs preserve the original fine Wilson–Majorana field, all spinor and
adjoint-colour entries, the matrix contact, scalar normalization, every
original source and its contact term. No field restriction is used to
obtain the stated margin. The compact gauge variables remain unrestricted
in the bare real-field theorem.

## Analytic findings

1. **Literal composition.** The route's repeated physical ratio-three
   kernels have the contact recursion
   \[
   c_{\rm next}=I/3+Q c_{\rm previous}Q^{\mathsf T}/3,\qquad
   I/3\le c_L\le I/2.
   \]
   The physical mean is \(L^{-1/2}Q_L\lambda\). The normalization retains
   \(\det(c_L)^{1/2}\) on the full coarse spin/colour space. At a flat field
   \(c_L=(1-1/L)I/2\), whereas the direct ratio-\(L\) contact is \(I/L\).
   The different flat scalar and mass-map controls are therefore necessary.
   The full-source Gaussian translation and mixed/contact signs agree
   with the inherited W2 identity. Collapsing the normalized intermediate
   kernels is polynomial integration; it requires neither the physical
   input inverse nor inverses of intermediate physical Dirac operators.

2. **Hierarchical paths.** The final proof correctly pays repeated fine
   edges. A path has length at most \(2(L-1)\). A fixed unoriented edge can
   occur once in each of the \(j\) monotone stages, hence at most \(j\)
   times. Comparing with the cell-root value and then minimizing at the
   average gives
   \[
   \|\psi\|^2\le\|Q_L\psi\|^2+
      2jL^4(L-1)\sum_{\text{fine edges}}\|\nabla_U\psi\|^2.
   \]
   The Wilson kinetic form and \(c_L^{-1}\ge2I\) consequently supply the
   stated conservative margin
   \[
   \gamma=\frac1{8jL^4(L-1)},\qquad |m|\le\gamma,\qquad
   \operatorname{Re}\!\left[D_W(m)+L^{-1}Q_L^{\mathsf T}
                                  c_L^{-1}Q_L\right]\ge\gamma I.
   \]
   This is a bare theorem. Applying it to an unknown later effective
   interacting operator would be an additional unproved inference.

3. **Original fine-link tube.** The proof expands intermediate transports
   into original fine edges before taking variations. The displayed
   \(\Delta Q_L\), \(\Delta c_L\), and \(\Delta c_L^{-1}\) bounds retain the
   contact's field dependence. Their penalty contributions are
   \(48+24+72\) times \((L-1)\epsilon/L\), so that
   \(\|\Delta M\|\le152\epsilon\). The choice
   \(\epsilon=\gamma/608\) pays \(\|\Delta M\|\le\gamma/4\).
   The resulting contraction with
   \(\rho=1-\gamma^2/400\) is consistent with the stated complex operator
   norm bound.

4. **Complete price and ordered derivatives.** The inherited Gaussian
   source bracket is explicitly accompanied by
   \(\gamma d_B^2/100\), complete coordinate counts, collar support, and
   source multiplicities. The corrected cumulative ordered-direction
   condition uses \(\epsilon/(4r)\), including the adjoint norm factor two
   and the sum of \(r\) perturbations. The source radii for the actual
   transported sources are kept as a separate admission requirement.
   A scalar source estimate is not silently promoted to that requirement.

5. **Calendar dependency order.** The stage selected at step \(m\) is
   \(J(m+1)\). Its first entrance is paid by the current coupling and scale,
   rather than a later value. Stagewise ratios are fixed after legitimate
   pre-ratio parameters and before their finite post-ratio thresholds.
   Delaying \(J\) meets those thresholds while preserving one-step growth,
   monotonicity, deep growth, and Gentle. Extending the initial factors
   below stage four resolves the numerical monotonicity clause.
   The period sequence is common to every level; its displayed bounds
   pay size and patch requirements. This proves numerical Fits
   compatibility conditional on the explicitly retained pure-gauge and
   stage-data suppliers; it does not prove their analytic BlockControl.

6. **Obstruction.** The growing Gentle example with factors
   \(3^{n^3}\) eventually has grouping integer zero. It demonstrates that
   Gentle alone cannot pay the support reserve. The small exact finite
   fixture is explicitly labelled with its own parameters
   \(\bar\beta=2\) and slope one, rather than confused with the theorem's
   large entrance hypotheses.

## Corrections resolved during review

The early path estimate did not pay stagewise repeated-edge multiplicity;
the final proof includes \(j\), and the actual two-stage enumeration detects
49,928 paths with a repeated edge. The derivative collar initially omitted
the adjoint-direction factor two; the final entrance uses \(4r\), with a
negative control. Full coordinate multiplicities, initial factor extension,
and the fast-calendar fixture's parameter label were also made explicit.
These corrections changed constants or scope statements, not the frozen
milestone criteria.

## Independent replay

Executed from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/01/verify_calendar_kernel.py --check
```

Observed exit code: **0**. Observed result: **PASS**, including deterministic
byte equality with the frozen certificate.

- 400,689 actual four-dimensional two-stage hierarchical paths; 6,561
  endpoints; exact weighted edge congestion 8,778.
- Full thermal-seam controls at the declared ratios 3, 9, 27.
- Three rational Gaussian fixtures with all 12 spin/colour entries and
  original source rows, including a zero physical Pfaffian. These compare
  all defining Gaussian data; they are not an enumeration of arbitrary
  high-dimensional source polynomials.
- Four exact calendar entries, ratios 3, 9, 27, 81; complete integer and
  rational sufficient inequalities.
- Negative controls for the repeated-edge issue, wrong direct kernel,
  missing contact scalar, underpaid ordered derivatives, and insufficient
  Gentle condition.

Finite checks support the algebra and constants. The all-ratio and
all-field quantifiers rest on the written proof, not on extrapolation from
these fixtures.

## Sources and remaining obligation

The reviewer compared all nine source-registry entries with pinned bytes.
The W2 composition and bare-gap inputs, original centered geometry, and
PR133 direct/grouped suppliers have matching Git blob SHA1 values. All four
October source SHA256 values match the pinned manifest. The review did not
run Lean or reinterpret source-integrity checks as a Lean theorem.

The first downstream obligation is the actual interacting fluctuation
margin and complete original-source admission at the next step. Thermal
symmetry, conditional measure, source transport, coupled reset and
all-depth closure remain separate tasks. Full C15 and the other frozen
construction criteria remain open.

Signed: **ChatGPT, GPT-6 Astra Pro, /root/cliff_task_audit**.

