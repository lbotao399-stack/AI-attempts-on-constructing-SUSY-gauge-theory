# Independent check of the strictness prerequisite and the next tuning estimate

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Date: 27 November 2026, America/Los_Angeles.
Input: `47c86c54fef029f2fd68d024d02c39a605bd7459`, Issue 149,
PR 166, original Wilson–Majorana route. This is an internal AI review,
not external human refereeing or formal verification. Exact reviewed
file hashes are in `review_inputs.json`.

## 1. What was independently checked

The source `b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md`
proves strict positivity of the original complete-current Wronskian.
I checked its logical chain against the copied complete spectral theorem.
No new numerical sampling or source truncation was used.

1. In the nonnegative spectral sum, equality requires either only zero
   absolute transition energy or one positive absolute energy with a
   common saturated spinor sign. For the second case the nonnegative
   quantities in the spinor cone must each vanish; the coherent adjoint
   reverses that sign on the reverse transition. Thus the claimed
   four-spinor intertwining identity follows at the full-operator level.
2. Removing common density factors uses only bounded invertibility on
   the real compact domain. Removing the Wilson convolution uses its
   injectivity and dense range after both remaining compositions have
   been shown bounded. The proof does not apply an unbounded inverse
   transfer operator to a physical state.
3. A finite polynomial physical section has a finite polynomial
   preimage under the Wilson convolution: its finite representation
   span is invariant, every character multiplier there is positive,
   and uniqueness of the inverse preserves gauge invariance.
4. The Polyakov-dressed full clover section vanishes identically on
   the homogeneous flat family. Therefore all multiplication terms of
   the complete first-order source vanish on that section, including
   differentiated density terms and the full cubic contributions.
   The derivative of the dressing itself is multiplied by the same
   zero curvature. Only differentiation of the full clover survives.
5. At the positive real solution
   \[
   z^2+z^{-2}=4+2m,
   \]
   the two charged zero-spatial-momentum denominators vanish. For a
   charged mode, the imaginary part forces \(\sin p_1=0\). The
   \(p_1=\pi\) case cannot reach the same kinetic sum, and at
   \(p_1=0\) the other two cosines must both equal one. The neutral
   sector stays regular because \(6\kappa<1\). This covers every
   spatial mode, rather than only the modes used to detect the pole.
6. The complete surviving residue is
   \[
   \frac{4\kappa}{\beta N^3}
   (z^2-z^{-2})(z^{2N}-z^{-2N})\gamma_0\gamma_2.
   \]
   At \(z>1\) its scalar coefficient is strictly positive, and
   \(\gamma_0\gamma_2\) acts injectively on each retained coherent
   input row. Both charged colors are required for the displayed
   product. In particular the undressed color trace would cancel and
   would not prove strictness.
7. The contradiction is between a holomorphic convolution output and
   a rational physical test section with a nonremovable pole. Equality
   in the physical Hilbert space first implies equality everywhere on
   real links by smoothness and full Haar support. Only then is the
   homogeneous unit-circle family used for one-variable analytic
   continuation. No equality of unaveraged kernels is assumed.

I found no defect in these steps. This conclusion is conditional on the
imported complete-source transfer formula and character positivity at
the stated pins; this review did not rederive the entire earlier
transfer construction. It validates a prerequisite already used in
40.40. It supplies neither a new completion point nor a quantitative
bound uniform in the cutoff.

## 2. Why it does not yet produce a critical mass

The original exact identities are
\[
s_1=\partial_0^c c_2-2\tau_1,
\qquad
s_2=\partial_0^c c_1-2\tau_2,
\]
\[
\mathfrak m_{N,\mathrm{original}}
=\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}.
\]
Strict positivity of
\[
c_1\partial_0^c c_1-c_2\partial_0^c c_2
\]
does not assign a sign to the original numerator or to either mixed
electric–total response. The two equalities needed for a common
numerator/denominator zero remain exactly \(\tau_1=\tau_2=0\).
No physical estimate excluding this pair, or giving an actual
numerator crossing at \(\beta_N=4\log N\), was obtained here.

I also examined mass reflection and the partition-function mass
convexity. Fixed Wilson parameter does not give a symmetry
\(m\mapsto-m\) about the admitted cap. The complete partition's
convexity controls the scalar density, not the transverse Ward
numerator. Neither supplies the missing sign.

## 3. Exact precision required of a perturbative substitute

The original prescription uses
\[
g_N^2=\frac1{\log N},
\qquad N\mathfrak m_{N,\mathrm{original}}\longrightarrow0.
\]
Suppose a proposed mass calculation cancels through a fixed order
\(g^{2L}\), with a proved residual bound of the form
\[
|\mathfrak m_{N,\mathrm{original}}|
\le Cg_N^{2L+2}
=\frac{C}{(\log N)^{L+1}},
\qquad C>0.
\]
Then the only resulting scaled upper bound is
\[
N|\mathfrak m_{N,\mathrm{original}}|
\le\frac{CN}{(\log N)^{L+1}}.
\]
For each fixed nonnegative integer \(L\), that right-hand side tends
to infinity. To verify this without an asymptotic expansion, set
\(x=\log N\) and use the positive exponential series:
\[
\frac{N}{(\log N)^{L+1}}
=\frac{e^x}{x^{L+1}}
\ge\frac{x}{(L+2)!}\longrightarrow\infty.
\]
This is an insufficiency statement about the displayed remainder
bound. It is not a lower bound on the actual residual and does not
prove that the physical mass cannot be tuned perturbatively.

If the same constant \(C\) were controlled while the order \(L\)
grew with \(N\), the displayed upper bound would tend to zero
exactly when
\[
(L(N)+1)\log\log N-\log N\longrightarrow+\infty.
\]
With order-dependent proven constants, replace this condition by
\[
(L(N)+1)\log\log N-\log N-\log C_{L(N)}
\longrightarrow+\infty.
\]
No such all-order remainder estimate has been established for the
original physical Ward mass in this review. A fixed number of
additional loop coefficients therefore cannot, by itself, close
B08.3. The direct finite-cutoff root route would avoid this particular
remainder issue if the actual roots and admissibility were proved.

## 4. Outcome

No actual mass sequence, endpoint sign, compatible running trajectory,
or renormalized critical-source identification is established by this
independent investigation. The unchanged acceptance and score remain
\[
\boxed{40.40+0=40.40.}
\]
The next useful supplier is a complete interacting numerator crossing
or a direct original residual witness for every sufficiently large
admitted cutoff at \(\beta_N=4\log N\). This review changes no
criterion, weight, source family, mass cap, or coupling prescription.
