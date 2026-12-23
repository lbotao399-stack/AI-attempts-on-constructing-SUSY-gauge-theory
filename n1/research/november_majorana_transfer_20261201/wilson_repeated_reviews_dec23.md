# Review of the Wilson repeated Ward calculation

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana,
D03, E08, E14–E16. Operator Li Botao. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Research input](wilson_repeated_target_dec23.md)
**eb3609ae8f97c3504457fc18b2e75a049020f294**, refreshed main
**fbb8e74b971acbcf3f4457bfbcd1b295072eddb4**. This record
attributes separate internal OpenAI Codex GPT-6 Luna AI
reviews. No external refereeing or formal verification is claimed.

## 1. Two breakings and the local expansion

* /root/wilson_repeated_pole rejected the proof at
  **3b1a4ac9b6937f8b02d764134326f7aa85f5b512**. The sign
  alone did not supply a trace estimate on the exceptional
  set or the required exclusive segment in every placement.
  After [checking the physical shifts and exceptional trace](wilson_repeated_trace_dec23.md)
  and both ordered placements the reviewer accepted
  [the lower bound (2)](wilson_repeated_pole_dec23.md) at
  **13470605a0025104ad19175d0dda4a1f9a820ebd**. Positivity
  here is used at bare mass zero only.
* /root/wilson_repeated_extension found that
  **88a8faa13f5c2574bb7532fe1cc49e45de231299** would use a
  Taylor gain on an untouched pair of clovers. The corrected
  [bound (1)](wilson_repeated_bound_dec23.md) keeps that pair at
  zero gain. A one-hit group or a residual contraction provides
  the gain in every other sector outside the fully assigned
  contribution. The reviewer accepted [the path count](wilson_repeated_endpoints_dec23.md),
  [the two subset operations](wilson_repeated_prescription_dec23.md)
  and the bound at **c4377d9b3dc6e8332420e10588fdf3715da38526**.
* /root/ordered_hessian_doublecheck accepted the
  [ordered Hessian](wilson_repeated_hessian_dec23.md),
  introduced in **5fc517873afc4a4f4967c9261be606f3620ab20e**.
  The temporal coefficient is $9/2$, the three spatial
  coefficients are $3/2$ and the leading sign reverses
  in the opposite order. /root/ward_blocks_physical accepted
  [the higher action blocks](wilson_repeated_blocks_dec23.md)
  at **37e553731e09ff6c3f9920590631b568d323f9d3** after
  the proof specified the placements of assigned slots,
  residual internal pairs and curvatures generated at the
  same block. Those curvatures carry no new free site sum.

## 2. Independent scope and path tests

/root/wilson_ordered_scope23 accepted the above scoped results
and [ordered identities](wilson_repeated_ward_dec23.md) at
**49878d15459a9fd96f89e7a670ea62ab4885b5f7**. The lower
coefficient $1/(16K_1(p,p))$ applies to the specified spin
test, terminal one and the unmodified breaking pair. The
distribution estimate uses the original $Z_1$, signed thermal
cubes and fixed orders on the indicated mass interval. It
uses the cited polynomial, signed transfer, strip and clover
estimates. The reviewer **rejected E08 completion**. A local
contact expansion on these lists leaves the full physical
channel coefficients, coarse-field comparison and critical
mass problem open.

At that same pin /root/translation_transport_dec23 accepted
[the marked derivative](wilson_repeated_translation_dec23.md).
Independent returns keep just the temporal first moment with
bracket coefficient $3/4$ in the parallel test, compared with
$3/2$ for common returns. The proof keeps the bend terms and
bounds them on the face strip.

/root/wilson_covariant_jets23 accepted
[the derivative extension](wilson_repeated_jets_dec23.md) and
[the color law](wilson_repeated_frames_dec23.md) at
**e135b1b9fab783b10cc0226d06b65fa5c03e6c07**. Every order is
charged on a partly assigned component. Fully assigned slots
recover their powers individually. The shared time columns
give one rotation per spatial offset triple. Equal offsets
give the nonzero negative bilinear contact even when separate
single-slot averages vanish. These are local distributions.

## 3. Local profiles and joint insertions

/root/mixed_profiles_check23 accepted [the local calculation](wilson_repeated_profiles_dec23.md)
introduced at **35cee11aba0f9ad35edba162562736b7b6db7749** after
the clarification at **18edd4df2156e1d30231aece61f1ec3389d5b6f3**.
The denominator in (2) is the one power already charged at
the site. The reviewer checked the endpoint average, stress
subtraction and the $(q/2-1)\operatorname{div}v$ coefficient
on a $q$-gluino singlet. The same vector admits an asymmetric
spinor lift adding $-3\gamma_5/2$. This term depends on the
lift and does not renormalize the unit displacement.

/root/ordered_joint_review23 accepted [the mixed Ward result](wilson_repeated_joint_dec23.md)
at **863409a6e46a12da1a9b4dabd6304386fc0e0414** and
the additional §4 at **51bf6b25d0cbddea8a364b0247554d980016c293**.
The review checked the $-\delta W_n$ sign, full order on
partly assigned vertices, gain from each higher block and
the three-box contact. With $r>0$ independent breaking
sources and $s$ singleton breakings the fully assigned
bound costs $C g^{r+s}$. Source restriction, conjugation
and the ordered signs are coefficientwise at fixed orders.
The review uses the cited estimates and accepts neither
a common supplier across measures nor completion of E16.

/root/derivative_scope_both23 reviewed map 1.9.0 against
**bcab9f846facaf12ea3e7710ca2e48fc4c0719f9**, the
profile clarification and the §4 addition at the pins above.
The reviewer accepted the differentiated products, shared
rotations, profile contacts and joint identities within this
family. The proof assumes the named transport and moment
inputs. This adds no second closure for D03.1, E12.1 or
E13.1. The reviewer rejected completion of D03.2 and
E14–E16. The stress and its improvements have not been
isolated, and the physical mass, anomaly and normalization
questions remain. The reviewer ran the first script below
on pinned source copies. The single site scaling was
checked from the proof.

## 4. Reproduction and remaining estimate

On the research content at **51bf6b25d0cbddea8a364b0247554d980016c293**,
the author ran the following checks with Python 3.14.3
and SymPy 1.14.0.

~~~sh
python3 -I -B -W error check_wilson_repeated_dec23.py
python3 -I -B -W error check_wilson_covariant_jets_dec23.py
ruff check --no-cache check_wilson_{repeated,covariant_jets}_dec23.py
ruff format --check --no-cache check_wilson_{repeated,covariant_jets}_dec23.py
~~~

The two scripts passed 41,959 and 54,732 exact assertions,
respectively. Both Ruff checks passed. The finite tests
include a varying even tangent of nonzero divergence. Omitting
either the divergence or the derivative of the action word
fails the mixed identity on the selected test. They do not
certify the uniform analytic estimates. The November source
blobs of the [target](wilson_repeated_target_dec23.md) were
rechecked at the cited upstream revision.

The next estimate is the separate stress and improvement
insertion in the physical normalized source hierarchy on a
calibrated mass trajectory. The interacting continuum, the
common physical charge algebra and the complete parents all
remain open. This research review grants no points.
Issue 270 remains open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
