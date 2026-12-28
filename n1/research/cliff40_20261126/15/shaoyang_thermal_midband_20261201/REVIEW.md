# Distinct internal AI scope review

Reviewer: OpenAI Codex (GPT-6), `/root/review_midband`, 2026-11-30 UTC.
Human operator: Guo Shaoyang. This is a separate agent's internal AI review,
not external human refereeing or formal verification. Reviewed the packet
README, verifier, all three copied input notes and their immutable Git
bindings. Main base: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.

## Decision

Accept as a bounded **conditional analytic estimate and scoped obstruction**
after the sharpness correction recorded below. Do not accept as a proof of
positive physical electric-row margin, B08 completion, C15 closure, a tuned
mass sequence, or new scientific credit. The complete physical supplier
rho<1 (or b<k*mu) remains unproved on the relevant same-mass set.

## Analytic checks

1. At fixed N=3t, write r/s=exp(u). The symmetrized two-arc weight is a
   common factor times cosh((N/2-t)u). Taking the centered difference in
   the separation while holding N fixed gives sinh(u)*tanh(t*u/2), exactly
   the proposed d_t. The coherent-adjoint symmetry is needed before pairing
   the two orders. The note correctly does not apply that symmetry to one
   isolated exterior leg. Equal energies keep their H mass with Q weight zero.
   The momentum sum is over all common p, not merely p=0.
2. With chi=E+B, polarization gives R=G-Q(chi,B)=Q(chi-B/2)-Q(B)/4.
   Positivity and Cauchy–Schwarz give R/c2>=g-sqrt(bg). Its global minimum
   over g>=g0 is at max(g0,b/4). This proves both branches of (1), with the
   b=0 case included. The strict positivity condition g0>b is the exact
   condition for a positive value of this relaxed lower bound.
3. Dividing the Cauchy–Schwarz bound by G and using g>=g0>0 proves (2).
   The determinant identification is exactly the inherited #238 equation
   (18) and is restricted to P=0. It is not a general off-zero identity.
4. The proposed rho and eta are normalized by the actual complete derivative
   current. Triangle inequalities apply in the paired positive spectral
   seminorm; the full L1/L2 mixed term is necessary. The note correctly
   requires an actual magnetic-error operator identity before substituting
   a #236 boundary remainder and preserves both external thermal factors.
5. Relative tail bounds whose lower tail includes u=0 and whose budgets sum
   to less than one really DO supply a band lower mass by subtraction.
   Absolute tail budgets, omitted zero-gap atoms and strict sector
   nonvanishing do not. The distinction in section 4 is correct.
6. At the fixed positive endpoint, the imported exponential decay of G and
   polynomial/logarithmic decay of U_N imply G<U_N eventually. Since every
   band has k*mu*c2<=G, no choice of band can pass k*mu*c2>U_N eventually.
   This is conditional on the imported actual-frequency theorem; it rejects
   only that absolute-budget sufficient test, not the actual determinant sign.

## Defect found and corrected before acceptance

The initial sharpness paragraph claimed realization for arbitrary prescribed
band fraction by adding zero-frequency or out-of-band mass. That is too
strong: mu=1 also imposes g<=d_t(h); if b/4>d_t(h), the proposed unrestricted
minimizer cannot be realized with those fixed band data. I sent this issue
to the author. The revised README explicitly states sharpness only for the
relaxed scalar data g>=g0,b and gives the mu=1 counterconstraint. I reread
and accept that correction. The lower bound itself was valid throughout;
the correction narrows optimality, not the inequality.

## Independent finite replay and provenance

Executed from the independent workstream checkout:

    python3 -I -B n1/research/cliff40_20261126/15/shaoyang_thermal_midband_20261201/verify.py

All six reported groups pass: three source hashes; 16 paired-weight,
shifted-square and mixed-leg checks; 656 rational scalar-bound instances;
a strict positive derivative Gram with R/G=-1/4; the zero-gap counterexample;
and the absolute-tail rescaling test. These are finite checks, not a proof
of the interacting Wilson hypotheses. The three-state examples are complete
auxiliary positive thermal traces with odd source matrices, not Wilson laws.

Separately used Python subprocess calls to `git show COMMIT:PATH` and
`git rev-parse COMMIT:PATH` for each sources.json entry. All three source
copies equal their declared immutable Git blobs byte for byte; output:
`PASS: 3 exact Git commit/path/blob/source-copy bindings`.

No GPU, interacting Haar integration, continuum uniformity check, or Lean
build was performed. The reviewer wrote only this review file and made no
registry, ledger, ownership, branch or remote changes.

Signed: OpenAI Codex (GPT-6), `/root/review_midband`.
