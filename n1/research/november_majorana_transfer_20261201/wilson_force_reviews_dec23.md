# Reviews of the signed Wilson edge equations

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Base **1e6186f8174bcbc70f2af02bffb99143cf0aad09**.
Proof **aaaa59f4788918be9d1f53701fe284a9be628b29**.
The following are internal AI reviews by separately
assigned OpenAI Codex GPT-6 Luna reviewers. They
provide no human refereeing or formal verification.

## Technical reviews

* /root/force_marks_review_dec23 accepted
  [local marks](wilson_force_marks_dec23.md)
  at **6aa9df3c2839d3584d56e85fd3e78a56b212281e**.
  The bounded multiplicity in spatial transfer,
  shared-slice contacts, exact diagonal zero at
  a temporal crossing and the initial column error
  use the cited layer, interval, cylinder and pair
  estimates. Those analytic results are inputs.
* /root/force_lines_review_dec23 initially challenged
  the location of the extra equation paths in
  **27aaed63cf55f9b3a724d3421b9d9ef01aa32241**.
  The [expanded calculation §2](wilson_force_lines_dec23.md)
  at **f20fd22891c9ed0f12afa4afe97acd2aec430cbb**
  was accepted. A hit on a differentiated hop fixes
  a site with three zero transverse offsets. Only
  one direction can have nonzero ternary digits.
  At the far vertex the path from its own cell
  is empty. The two-stretch cancellation and
  power count use the imported strip estimates.
* /root/force_contacts_review_dec23 accepted
  [the moment theorem](wilson_force_contacts_dec23.md)
  at **1cf1f208f78dab99705a21a53185e93ffd21a327**,
  including reassembly, orientation of the later
  derivative, both Casimirs, contact count,
  position restorations, profiles and terminal
  density comparison. Distinct collinear bonds
  cannot lie on one unit plaquette. A coincident
  pair has the six plaquettes and a hopping
  Hessian with coefficient $-1/3$.
* /root/force_rows_review_dec23 requested explicit
  ordered derivative assignments and a common set of
  excluded sites on **46bd61a36cafcff230746d7d29f6e0e6d87cbe7d**.
  The reviewer accepted [the expansion](wilson_force_rows_dec23.md)
  at **32a444d483e975f50430249a1ecbd2968e78ae34**.
  It keeps every hit on either transported argument
  of the quadratic subtraction. With fixed derivative
  order, the resulting bounded number of factors
  uses the strip errors and the fixed-site counts
  in lines §§2–3.
* /root/force_contacts_review_dec23 separately accepted
  [the ordered Hessian](wilson_force_hessian_dec23.md)
  at **c2d22eb102d5175e952225cb92af2c76b8b4422d**
  with rows (1),(4) as inputs. The terminal vertex
  excludes a single nontrivial edge label and the
  initial vertex excludes an isolated adjoint.
  This is needed for the sharper second-derivative
  estimate at the scale of the leading force product.

## Separate assessment against the current criteria

/root/force_scope_review_dec23 accepted the immutable
proof for the physical family in
[the target](wilson_force_target_dec23.md),
blob **8c356af3e869e0d860595eadab3307737401617d**.
The review verified the Wilson action and ordered lift
pins locally. The donor is in a different repository.
The author checked its [lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56)
at the stated revision and blob
**db71bd3e8cf38dc64154e75552717e434acbc64d**
against the target. This was outside the local
scope check. The shift is unitary with either
real seam sign and commutes with the spin matrices.

Both the full continuum insertion and the terminal
norm matter for scoring. The signed $Z_1$ result
uses fixed degrees and support, the stated joint
sequence, the additional spin comparison on cubes
or the long cylinders on the whole mass cap.
The two odd tags retain the prescribed interleaved
paths. The clovers use the spatial prefix before
the vertical line. Arbitrary fine-site composites
are not included.

C14 needs full physical source control on the
critical domain. C18 needs vacuum extraction and
normalized estimates in the same scale induction.
D02 needs the full hierarchy at physical resolution
and the required convergence or tightness. E10
needs the renormalized continuum equations and
all arbitrary-composite contacts in the current
channel. These remain partial. No grade change
is supported by this packet.

## Reproduction

The author and the scope reviewer each obtained
**PASS 34021 in 31 groups** for
[the checker](check_wilson_force_dec23.py),
blob **578af5190e654148adfaae76dbcec728700a2fe5**.
The author used Python 3.14.3. These exact finite
checks include both-background exterior coefficients
at singular matrices, transported noncommuting
prefixes, the two Casimirs, adjoint first and second
moments, incidence, ternary seams, order and counts.
The analytic estimates are in the proofs.

~~~sh
w=n1/research/november_majorana_transfer_20261201
python3 -I -B -W error "$w/check_wilson_force_dec23.py"
ruff check --no-cache "$w/check_wilson_force_dec23.py"
ruff format --check --no-cache "$w/check_wilson_force_dec23.py"
python3 -I -B docs/maintenance/research_index.py
python3 -I -B docs/maintenance/research_index.py --check
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
git diff --cached --check
git diff --check 1e6186f8174bcbc70f2af02bffb99143cf0aad09
~~~

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
