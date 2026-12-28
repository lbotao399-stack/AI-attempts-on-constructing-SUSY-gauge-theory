# Distinct AI review: E07 P11 low Ward and thermal seam

Date: 2026-12-01 (Asia/Shanghai). Human operator: Guo Shaoyang.
Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent
`/root/independent_review`; the proof author is the parent agent with its
two named calculation agents. This is distinct AI review, not external
human refereeing, formal verification, or an approval by the existing
human task owner.

## Revision and disposition

Scientific commit reviewed:
`c748d6c8829d20238df69ab4d3131fe1f9779c62`.
Main/input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Starting question: PR #240,
`559829f4b8d90e86edfe44d34fd72dab11b511bf`.
Frozen E07 criterion: `b1ad828db63243a62941cc7416fe970710ffc654`.

**Disposition: accept the stated bounded mathematical contribution for
draft-PR handoff. No unresolved objection to its stated claims remains.**
This does not close E07, establish a tuned mass trajectory, change a score,
or authorize merging. The remaining integrals and mixing estimates below
remain scientific work, expressly outside the accepted claims.

I read the current repository collaboration instructions, frozen E07 and
its obstruction register, CW, SLD, HE, PC, the thermal-channel inventory,
and the source definitions. I read the complete proof note and verifier,
checked the inequalities independently, and authored the separate
full-matrix checker without importing author code. On the authorized RDC
device I then verified the exact commit, its clean worktree, all eight
changed files and their byte hashes. The proof-note SHA-256 was
`6e11f6b7e48c1b829f3fa1eb0e3f77a6b979c2a543222a2d7098a15672dd1c21`.

## Mathematical scope checked

1. **Temporal restriction, (3)–(5).** Wilson accretivity controls the
   forward covariant difference, including the physical AP sign. Reverse
   triangle inequality passes to slice norms. Total variation of their
   squares gives the stated constant, including the indispensable
   `1/N` term. One restricted endpoint gains `sqrt(theta_q)`, not
   `theta_q`. The proof covers arbitrary compact fields; the claimed
   decay retains the explicit mass and threshold assumptions. Central
   differences do not provide this energy: the odd-N checkerboard is a
   valid negative control.

2. **Complete low minor, (6)–(10).** Since C is unitary,
   `|p|` equals the product of one singular value from each skew pair.
   The division-free maximum in (7) is the exact operator norm of the
   residual two-point minor. Continuity extends the norm equality through
   zero strata; the two polynomial cofactor identities establish left
   and gamma-five-conjugated right support there. Corank-two saturation
   and corank-four vanishing of this coefficient are distinguished from
   higher saturation. No corank-two Wilson kernel is asserted at bare
   zero mass. No assertion about a differentiated or arbitrary-degree
   source norm is smuggled into this two-source result.

3. **Original normalized seam, (9)–(11).** The exact physical partition
   stays in the denominator. Taking the absolute minor, including its
   sign loss, gives the displayed nonnegative integral. The raw support
   factors `sqrt(2N^3)` and `||h||_2`, the single canonical `1/g`, and
   the cancellation of the current's a with the difference's `1/a`
   are correct. Neither the small restriction factor nor finite-cutoff
   compactness bounds that integral uniformly. The stronger positive-mass
   estimate `I <= 1/m` is not exported to zero or negative mass.

4. **Mass and mixing, (12)–(15c).** Positive bare mass gives
   `|H| >= m`; the Q sandwich and the averaged positive source energies
   retain the complete external spin matrix. The electric and magnetic
   rows have no extra gamma-mu. Their mixing bound correctly pays
   `|mu_A|/m`; physical coefficients are `mu_A/a`. The partition-response
   inequality uses the correct nonnormal order
   `D^{-1}(m+W)D^{-dagger}` and the derivative of precisely the
   D-normalized Z, at fixed N and g. It does not differentiate a hopping
   normalization or a varying coupling unnoticed.

5. **Actual compact-link obstruction, (16)–(23).** The Cartan reducing
   space follows from explicit allowed gauge links and the original AP
   sign. The other colors and full spin space remain in D. Every actual
   curvature source at this field lies in that reducing space by the
   four-clover calculation. The complete nonzero-momentum gap, fixed
   smooth thermal profiles and all-N remainder prove the lower bound
   `N^4/(20g)` on the conditional source function. This is not a lower
   bound in the interacting measure. The exact Wilson action and its
   extensive cost are displayed. The identity-holonomy negative control
   keeps the physical AP boundary. The four-dimensional physical kernel
   and its nonzero quartic coefficient are retained; the conditional
   inverse is never used to define a coefficient at p=0. At these positive
   masses the same statement about the complete minor is
   `||m_N R_f Lminor_b S_f|| > p(U_N) V/20`. No positive lower bound
   independent of the Pfaffian on this unnormalized quantity, and
   no gauge-averaged lower bound, is asserted.

The full Ward contacts, field-dependent source/cutoff derivatives,
mass mixing and high subtraction remain as stated. No independent
low-only Ward identity or new high-energy theorem is claimed.

## Independent execution on the exact commit

On `MacBook-Pro-3.local`, in
`/tmp/shaoyang-susy-pro-20261201-p11`, I ran:

```sh
git rev-parse HEAD
git status --short
git diff c748d6c8829d20238df69ab4d3131fe1f9779c62^ c748d6c8829d20238df69ab4d3131fe1f9779c62 --check
python3 -I -B n1/research/team_20261124/e07/shaoyang_p11_verify.py > /tmp/shaoyang-p11-independent-author-replay-c748d6c.json
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 /tmp/shaoyang-susy-04-venv/bin/python -I -B n1/research/team_20261124/e07/shaoyang_p11_review_checks.py > /tmp/shaoyang-p11-independent-full972-c748d6c.json
```

HEAD matched the full SHA above, the worktree was clean, and diff checking
passed. The author's standard-library verifier passed on Python 3.10.11:
all 11 immutable source hashes; positive/negative Pfaffian and corank
0/2/4/6 cofactor cases; exact nonnormal inverse-factor order; rational
transport, clover, Clifford and saturation checks; and its finite
momentum checks through N=96. The corank-two negative control has
`p=0, Xi=9/32`; corank-four Xi is zero while its four-source minor is
nonzero. These algebraic examples are explicitly auxiliary.

The independent checker used direct exact 2-by-2 SU(2) matrices for
clovers and the **complete 972-by-972 thermal Wilson H at N=3**, including
every site, color and spin. It used the pinned transfer gamma/C basis
and an admissible smooth HE cutoff, not the author's Fourier reduction.
Python 3.14.7, NumPy 2.5.5 and SymPy 1.14.0 were already available in the
named environment. No GPU was used.

| Independent full-matrix result | Holonomy field | Identity-seam control |
|---|---:|---:|
| Kernel dimension at m=0 | 4 | 0 |
| CD skew / H Hermitian numerical defect | 0 / 0 | 0 / 0 |
| `g ||M_L|| / V` | 0.062333534814229895 | 0 |
| Difference from predicted full spin matrix | 9.113733726869725e-12 | 0 |

The independent checker has SHA-256
`7703d4950a2c10583ec54d5fcf9af1113bd8cad33d1896c43dd2f64902577ae9`.
Its committed receipt records runtime, command, source path and script
hash. My separate exact 2-by-2 path evaluation also gives the N=3 Wilson
action `210672/625`, agreeing with (22). The numerical check is finite;
the all-N statement rests on the written gap and row-norm argument.

## Review findings resolved before this commit

- The one-endpoint gain is the square root of theta; both endpoints and
  the gamma-five conjugation are now stated explicitly.
- Negative-mass normalization is kept in the division-free integral;
  positive-mass accretivity is not used outside its domain.
- Bare mass, the independent mixing coefficients and growing physical
  source sums are separated; the actual-Z derivative specifies its
  normalization and fixed parameters.
- The fixed-field quotient and gauge-averaged minor are explicitly
  distinguished. The rough-field action cost and zero-set saturation
  are retained.
- Inline math delimiters, the pinned gamma/C basis, the quartic source
  orientation and the Frobenius/operator-norm comparison are explicit.
- The independent checker was changed from an auxiliary C1 transition
  to an admissible C-infinity cutoff before the reviewed commit.

## Remaining work and handoff

The curvature-weighted version of I in (9)–(11), the growth of
`2m partial_m log Z_m`, and the electric/magnetic mixing estimates on
the same tuned window still need quantitative bounds or signed
cancellations. Complete differentiated and higher source coefficients
need their own estimates. No step here promotes finite checks to a
continuum, thermodynamic, or interacting-measure no-go theorem.

This review supports a related draft PR to main with unchanged ownership
and scoring. Repository CI, maintainer disposition, absence of subsequent
objections and clear merge authority must be checked separately; they
are not supplied by this signed mathematical review.

Signed: ChatGPT /root/independent_review, distinct AI reviewer,
under Guo Shaoyang, 2026-12-01.
