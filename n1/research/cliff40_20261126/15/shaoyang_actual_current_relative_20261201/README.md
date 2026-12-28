# B08 P01: actual-current relative comparison and its obstructions

1 December 2026 (Asia/Shanghai). Human operator: Guo Shaoyang.
Authors: ChatGPT, GPT-6 Astra Pro, /root, /root/relative_operator and
/root/second_route. Distinct internal AI reviewer: /root/scope_review.
Issue #149 / cliff40-15, bounded B08 contribution. Existing owner
Li Botao / lbotao399-stack remains unchanged.

**Result:** two explicit positive-comparison suppliers for the unchanged
#242 band test, and two independently derived obstructions to replacing
those suppliers by weaker one-cut or raw-coefficient information.
**The actual interacting inequality g0>b is not certified by this packet.**
The remaining physical quantities are specified below; no score, milestone,
criterion, owner, mass domain, regulator or physical source is changed.

## Inputs and bounded file scope

| Input | Full commit |
|---|---|
| Latest main read before branching | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |
| PR #242, current-relative midband criterion | fbf6871ce7471c00c9fff0694faa8bd5a1161cc2 |
| PR #239, actual magnetic/electric sources and endpoint limitation | 890995fbbfb84c8b839ad648dcfa45799e28498f |

The two PRs are open-PR mathematical inputs, not asserted to be merged
premises. Byte-identical source copies, Git blob IDs, SHA256s and reference
paths are in input_provenance.json. Original relative links inside copied
proofs refer to their original Git trees. Parent instructions, the live
Issues, frozen B08 criterion, current research index and obstruction
register were read. The inherited criteria and all original files remain.

Branch: shaoyang-susy-pro-20261201-p01, based on main and targeting main.
Exclusive scientific directory:
n1/research/cliff40_20261126/15/shaoyang_actual_current_relative_20261201/.
A dedicated new CPU-only workflow is scoped to this directory and its own
.github/workflows/shaoyang-susy-pro-p01.yml. The only shared edits are a
generated research-index update and a signed append to AGENT-DISCUSSION.md.
No task/ledger/assessment/ownership edit.

## Original physical target

Keep the original interacting Wilson–Majorana law: periodic compact SU(2)
gauge links, spatially periodic and temporally antiperiodic gluino,
3|N, N>=36, t=N/3, |m|<=1/2592, beta_N=4 log N, the original character
cutoff and full source/Pfaffian coefficients. All momenta, four spinor
outputs, two exterior thermal legs, both ordered mixed traces,
density/source/cubic contacts, and independent histories in scalar
products remain. No gauge integral is replaced by a positive scalar
probability law.

Use #242's complete paired forms H,Q, actual c2=H(chi,chi), G=Q(chi,chi)>0,
B=Q(chi^B,chi^B)>0, R=Q(chi^E,chi), and fixed I=[ell,h].
Put k=d_t(ell), K_I=k H_I(chi,chi), g0=K_I/c2, b=B/c2.
The requested strict inequality is exactly B<K_I.
Merely proving B/G<1 would be a distinct sufficient route to positive R,
and would not by itself prove this prescribed-band inequality.

The original #242 identity gives, on P=0 only,
delta/W=R/G with W>0. Its absolute-budget endpoint failure is inherited
unchanged; a different narrower band does not repair it.

## 1. Positive comparison with both exterior weights

[operator_comparison.md](operator_comparison.md) proves the following.
Construct only a comparison column
M_J=1_I sqrt(k/d_t(u)) M_chi, so its complete commutator norm is K_I.
For a complete identity

\[
 \mathcal C_B=\sum_\nu V_\nu\mathcal C_JW_\nu+\mathcal E,
\]

explicit block Loewner bounds at every original pair of exterior
thermal powers imply contraction constant kappa. If the entire residual
has norm at most eta sqrt(K_I), then

\[
 \boxed{B\le(\kappa+\eta)^2K_I.}
\]

Consequently kappa+eta<1 supplies literal b<g0 and
delta/W>=1-kappa-eta on P=0. The complete identity includes both
boundary commutators; their cross term is retained. No inverse T is used.
The band multiplier acts in the weighted Hilbert space; no bounded
Schur-multiplier assertion on all physical operators is made.

**Missing physical input:** actual V_nu,W_nu, their two weighted operator
bounds, and a bound for the complete residual with kappa+eta<1.
The finite positive example establishes the algebraic certificate's
consistency, not these Wilson hypotheses.

## 2. A quantitative supplier at the original adjacent cut

[nearby_cut_supplier.md](nearby_cut_supplier.md) works at the same
N,m,T,Z and with the same complete source marks. For s=t-1,

\[
 B_t\le\frac{t}{t+2}B_s,\qquad
 H_{t,I}(\chi,\chi)\ge
 \frac{\cosh(th/2)}{\cosh((t+2)h/2)}H_{s,I}(\chi,\chi).
\]

The first inequality includes ALL magnetic tails. These are matrix orders
for complete real-source Grams, so the mixed entries are retained.
Define

\[
 \kappa_{t,h}=\frac{t}{t+2}
 \frac{\cosh((t+2)h/2)}{\cosh(th/2)}.
\]

The actual same-mass condition

\[
 \boxed{\kappa_{t,h}B_{t-1}
          <k H_{t-1,I}(\chi,\chi)}
\]

therefore supplies g0>b with the unchanged band. This is an analytic
positive-operator comparison; no original spectrum was numerically
assigned.

**Missing physical input:** a sufficiently small bound for the displayed
actual magnetic/current-band ratio on the candidate mass set. The theorem
does not claim that this anchor is easier to prove. A longer-cut relative
ratio alone has a complete finite counterexample.

## 3. Stronger one-cut information still does not suffice

[thermal_obstruction.md](thermal_obstruction.md) gives complete auxiliary
thermal traces with J_B^*J_B=J_chi^*J_chi=I in both orders, odd sources,
strict electric/magnetic derivative Gram, and all transitions in one
fixed band. With a source independent of N, the exact N=36 example has

\[
 B/G=2.777776232\ldots,\qquad R/G=-0.666665739\ldots .
\]

A rational N-dependent source makes R/G unbounded below while the band
stays fixed. A disjoint-matching control instead has B/G>3 million but
R/G=1, distinguishing failure of the relative norm test from row sign.

A six-state extension, still auxiliary, matches BOTH common-source scalar
frequency limits imported at the positive endpoint in #239, for every
nonzero fixed real source combination. Nevertheless B/G->25/17 and
R/G->-3/17. At x=2592/2593 and N=15552, exact fractions certify
-1/5<R/G<-1/10 and B/G>1. This matches only those scalar frequency data,
not the physical Wilson source, Ward, gamma-zero or Pfaffian structure.

Earlier #239 work already warned that relative transfer order and
arbitrary-time positive insertions do not control source-normalized
responses. Those results are credited in input_provenance.json.
The new tested premise here is equality of both source squares plus a
fixed current band; it is not a claim to originate the general warning.

## 4. A separate obstruction on original compact links

[raw_clover_obstruction.md](raw_clover_obstruction.md) constructs an
original periodic SU(2) field for every 12|N, N>=36 with
F01=F23=-2T3 and all four clover leaves retained. The complete raw
4-by-12 current matrix has rank 2, while the magnetic matrix has rank 4.
Thus no finite K can give C_B^*C_B<=K C_chi^*C_chi on this field.

The exact active-color remainder is

\[
 D^*D=\tfrac14(E+D)^*(E+D)+4P_+.
\]

Both mixed terms are essential. The residual projector cannot be dropped.
This is a raw-source coefficient obstruction on an actual allowed field,
not a counterexample to thermally propagated B/G or an evaluation of the
interacting integral.

## Validation and interpretation

From the repository root, with Python and SymPy 1.14.0:

~~~sh
python3 -I -B n1/research/cliff40_20261126/15/shaoyang_actual_current_relative_20261201/verify_packet.py
python3 -I -B coordination/manage.py check
git diff --check
~~~

The packet gate checks frozen file/source hashes and replays five new
finite checkers plus the unchanged #242 verifier and the #239 endpoint
scalar verifier. The five new checkers cover direct thermal traces,
common-frequency algebra, the positive block certificate, original clover
coefficients, and adjacent-cut transport. Independent reviewer replays are
separate and are not counted as new scientific results.

The initial copied #242 verifier could not run because its own three
frozen proof copies and sources.json had not yet been restored. They were
then restored byte-for-byte; the unchanged verifier passes.
local_run_summary.json records that packaging failure and correction.

Finite checks do not evaluate the physical gauge integral, prove the
actual band inequality, or establish volume/scale uniformity for the
original measure. The analytic proofs state their own quantifiers.
No Lean declarations or external human refereeing are claimed.

## Handoff

The next useful physical quantity is either the complete weighted
factorization error eta together with kappa, or the same-mass adjacent-cut
ratio in section 2. It must include all magnetic transitions and full
boundary terms. Neither a raw coefficient lower bound nor the two scalar
frequency limits supplies it. An actual signed numerator bracket,
same-mass determinant exclusion and the original admissible N-scaled
mass-ratio sequence remain separate obligations.

This PR requests review of the bounded theorems and obstructions only.
It leaves the original B08 criterion, both input PRs and existing owner
unchanged. Output commit, distinct review and publication status are in
OUTPUT.md and REVIEW.md.
