# Scientific scope review of the spectator-independent transformation identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09,
E11, E07.2 and E12.2. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am
OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed
Local, Conservation, Matching and parts of the
joint schedule.

**ACCEPT [Normalization §§1–5](overlap_physical_current_normalization_dec26.md)**
at blob **fde0603d4a872a79d59330396ea202445539385f**
under its stated hypotheses. I checked all twelve
input blobs at **715c6036205a43002264be77a62e3fb074d9323b**,
including [Line](overlap_physical_current_line_dec26.md)
**033ce6d20691f5d7dcf0cb69eda3142b63755f15**,
[Local](overlap_physical_current_local_dec26.md)
**1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1**,
[Rank](overlap_physical_current_rank_dec26.md)
**680870b84f434651c43bf73965bf221847f8dded** and
[Conservation](overlap_physical_current_breaking_dec26.md)
**477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.
The eight earlier inputs match
main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**,
including [Original action](overlap_supercharge_action_dec25.md)
**407b0cef3ceed85256150d3a01715276e270ec4a**,
[Original normalization](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2**,
[Matching](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1** and
[Volume](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
has PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* The Hermitian projection in Line §4 is on
  the transported current line in the two
  multiplicities at the reference. The root
  scalar and a phase of the spanning vector
  cancel. The same projection acts for every
  component, with its reflection on the other
  chirality. At fixed period these currents
  are conserved after the cutoff limit. The
  projection error need vanish only in the
  subsequent volume limit.
* For each of the six bilinears the first
  bracket and its image are odd. Both means
  vanish. Moving the reflected test to the
  front gives one minus on each side of (2).
  The Hermitian lower bound of Matching gives
  bounded inverse on all 24 components. The
  limit of the system in reading coordinates
  satisfies $\mathsf Q_\alpha U|_{V_3}=
  a^{-1/2}U|_{V_{7/2}}\mathsf Q_\alpha^1$.
  In the original action the conversion from
  root to volume coordinates is the same on
  both sides. Thus (3) has just one current
  factor and one inverse change on the input.
* In (4) the outer insertion crosses one odd
  field before applying (2) and one after.
  For the inner insertion the first exchange
  cancels the shell minus. Moving the spectator
  current out and back contributes two further
  minus signs. The nested plateaus separate
  every differentiated cutoff from the inner
  support needed for the corresponding action.
  No odd slot of $W$ is permuted.
* For a scalar input the two orders have
  charge $2-1+1=2$ modulo four. Charge
  projection removes both the disconnected
  terms and the mean of the representative.
  Rank gives exactly two derivative copies
  in this quotient on all physical and
  buffered auxiliary spectators. The vector
  commutant is scalar. With the four mixed
  spin matrices this yields one map $c_d$.
  In the eight fixed bilinear tests all
  factors in either shell are separated.
  The two factors $a^{-1/2}$ multiply the
  coefficient $a$ in Line (4) to one.
  Bounded inversion yields (6) without
  any bound on a general second action.
  The derivative sign is $-B(\partial_\nu g)$.
* Only external fields remain before Joint (1).
  Every additional partition change is confined
  to the spectator group. At each fixed measured
  graph one may average the entire auxiliary
  observation over site rotations, preserving
  its norm bound and reads. The same parity
  crosses the measured slots on both sides.
  The measured contacts are retained with one
  common start on every sublist. Volume (2)–(3)
  controls substitution of the converging
  coefficients on fixed bases. For joint smooth
  tests use the separated charts with one extra
  derivative. The proof uses no uniformity in
  period of the shrinking-flux error.

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3 -I -B** via stdin. In the
source order the four flattened mixed spin
blocks have Gram matrix $2\,1_4$ and determinant
$-4$. I checked the 192 proper signed permutations,
624 nonzero complex spanning vectors for the
projection identities and 30 spectator parity
counts. These checks concern finite algebra.
I use the cited analytic and rank inputs
conditionally. The sector statement retains
the original low-probe scope. This gives no
general coincident-link identity, full charge
domain, grade, formal proof or mass gap.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
