# Independent checks of Wilson spacetime readings and raw contacts

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14 at
D02–D04, E07 and E10. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main
**e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

The author records the separate technical and scope readings by
OpenAI Codex GPT-6 Luna inside Codex. These are internal AI reviews.
They check the stated applications of the earlier results as lemmas.
They are separate from formal verification or external peer review.

## The original spacetime tree

* **Pass within scope** at **3ac0cfb5c8db0c3bccabff36fc9de9412d4f3ce2**.
  /root/spacetime_current_review checked the
  [isolated current](wilson_spacetime_current_dec22.md), including the
  static endpoint pair, compressed electric estimate, positive sandwich
  on the angular term, commutator with the spatial weight and physical
  normalization. /root/spacetime_forest_review checked the
  [projected forest](wilson_spacetime_forest_dec22.md), including
  endpoint identifications, fusion, derivative after projection and
  placement count. /root/spacetime_scope_review checked the
  [reading powers](wilson_spacetime_readings_dec22.md) and the
  [Ward step](wilson_spacetime_ward_dec22.md), including the two
  exceptional contact terms and variation of the observed matrices.
* **Pass within scope** at **8a63958db5f51af6acd358d715cc6a36be8d1260**.
  /root/spacetime_current_review checked the
  [occupied current](wilson_spacetime_occupied_dec22.md) on distinct
  static lists, the initial derivative with temporal matrices held
  fixed, the subsequent hits on spatial dependence and ties.
  /root/spacetime_forest_review checked the
  [pair prescription](wilson_spacetime_pairs_dec22.md) and placement
  exceptions, including paths through identified roots.
  /root/spacetime_scope_review checked the
  [curvature calculation](wilson_spacetime_curvature_dec22.md)
  with the free front, forced equations and original pair coefficients.
  The subtracted readings do not bound the unmodified diagonal terms.

## The original cube

* **Pass within scope** by /root/raw_interval_technical at
  **5500a1042b9d005fffc6682a60fedf54e5d0cad5** on the
  [bilocal interval and centering](wilson_raw_interval_dec22.md).
  These estimates have bounded relative path and time width.
* **Pass within scope** by /root/raw_hierarchy_technical at
  **757812eaeb5a1c58d921ae176f8437ce77a90d74** on the
  [mixed orders](wilson_raw_hierarchy_dec22.md) and
  [contact limit](wilson_raw_contact_dec22.md). The review covered
  unequal-side projections, signs, uniform tests, time summation and
  the common diagonal sequence. The reviewer withdrew an initial
  sign objection at $s=1/2$. The Gaussian on the line decreases
  strictly on the positive half-line, so the integral over
  $[0,1/2]$ exceeds that over $[1/2,1]$.
* /root/raw_scope_luna independently reviewed all four pins against
  the unmodified ledger, including the unequal-plane sign.
  **No gate closure**. The cylinder permits fixed physical cells
  with the stated subtraction and one front, whereas the cube gives
  the original clover contacts on shrinking cells. The latter has no
  Ward-critical mass identification. Neither gives the complete
  renormalized physical local fields, arbitrary coincident products
  or the full regulator defect on one critical hierarchy.
  In particular the original pair coefficients for fixed positive
  physical tree size still need an estimate.

## Replay

Author replay at **fa1dcc372120bcd4552d18d7de84c970b1896e71**,
Python 3.14.3, in this directory.

~~~sh
python3 -I -B check_wilson_spacetime_dec22.py
python3 -I -B check_wilson_spacetime_curvature_dec22.py
python3 -I -B check_wilson_raw_dec22.py
~~~

Respectively **PASS 329149**, **PASS 81344**, **PASS 77832**.
At periods four and six the last checker gives the $01,02$
component for sides one and three as $-7/13824$ and $-265/326592$.
At period three the full-period box kills the nonzero modes.
These are finite arithmetic checks of contacts, power counts,
ordered algebra and Fourier coefficients. The uniform estimates
are in the written proofs. No grade or status change is requested.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
