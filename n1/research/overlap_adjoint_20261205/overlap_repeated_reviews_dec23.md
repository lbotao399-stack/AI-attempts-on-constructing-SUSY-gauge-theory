# Review of the adjoint-overlap repeated Ward calculation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap, D03, E08, E14–E16.
Operator Li Botao. OpenAI Codex GPT-6 /root, 23 December 2026
UTC. [Research input](overlap_repeated_target_dec23.md)
**eb3609ae8f97c3504457fc18b2e75a049020f294**, refreshed main
**fbb8e74b971acbcf3f4457bfbcd1b295072eddb4**.
The following are distinct internal OpenAI Codex GPT-6 Luna
AI reviews. No external refereeing or formal verification
is claimed.

## 1. Two breakings, the path estimate and the cubic

* /root/overlap_repeated_pole accepted [the original pair (2)](overlap_repeated_pole_dec23.md)
  at **9e5ab78a54c8107a0089e39f2987a57e8d40aa9e** with
  crossed errors bounded by $C(g/m+g^2/m^2)$ and terminal
  multiplier one. The same reviewer rejected the endpoint
  estimate at **3575ed65f7089cc80ec7d9ef640bd3b14738c507**.
  Two outgoing parallel runs a single row apart can have
  disjoint bond sets without satisfying the comparison
  distance $\beta^6$. At **28afab74e5747bca8793e9cd14ba07b049fa7382**
  the reviewer accepted [staggered depths and the successive
  one-cut comparison](overlap_repeated_endpoints_dec23.md).
* /root/overlap_diagonal_tensor accepted
  [the summed cubic estimate (2)](overlap_repeated_diagonal_dec23.md)
  at **9de2bb3a479aa8d0b9ff708e69c0cae6a8afc3ce**.
  The color projection symmetrizes the three spin slots.
  Signed-axis covariance of the periodic Gaussian curl and
  the spin identity cancel the averaged quadratic term.
  The claim concerns the sum in fixed moments. It is not
  a pointwise cancellation on every field.
* /root/overlap_repeated_extension accepted
  [the prescription](overlap_repeated_prescription_dec23.md)
  and [the bound (1)](overlap_repeated_bound_dec23.md)
  at **2d9a89f314a802bc567d26336f104910ca4d6518**.
  The field and mixed subset sums retain the original slots
  and the orientations of the chosen pairs. The subsequent
  clarification **b2af222b9127c8e1248293e64468fcb7a76d18d5** keeps a pair consisting only of
  clovers at zero gain.
* /root/ordered_hessian_doublecheck accepted
  [the Hessian](overlap_repeated_hessian_dec23.md), introduced
  at **40b01cbe7341e330831298e70b13da0f35e8746a**. The literal
  half-normalized symbol gives $9/4+3m/4\le A_\mu\le3$ and
  the opposite order reverses the leading sign.
  /root/ward_blocks_physical accepted [the higher action blocks](overlap_repeated_blocks_dec23.md)
  at **6719a306e24d5327d4db3454bfb1b6b78ffa6767** with
  explicit placements of assigned slots, internal contractions
  and local curvatures produced by the derivatives.

## 2. Independent scope and path tests

/root/overlap_ordered_scope23 accepted the results above and
[the ordered identities](overlap_repeated_ward_dec23.md) at
**1c6b868163b1a6b6bc286437a49335a8c1c4e118**. The original
lower coefficient $2/81$ and the simultaneous local expansion
use the positive Majorana exponent, the original convolution
and $Z_m$ at the stated masses. The all-assigned bound uses
the averaged cubic. These estimates use the earlier localized
kernel, force moments and physical segment comparisons.
The reviewer **rejected E08 completion**. The full physical
channel basis, critical trajectory and massless vacuum remain
open. In particular $\beta^{-1/4}\le m\le1$ implies $m/a\to\infty$.

/root/translation_transport_dec23 accepted
[the derivative contact](overlap_repeated_translation_dec23.md)
at the same revision. For one marked field, independent paths
remove every first moment. A short common return retains the
full symbol with its bare mass residual. Bends are confined
to the specified time-face strip.

/root/overlap_covariant_jets23 accepted
[the extension](overlap_repeated_jets_dec23.md) and
[the shared rotations](overlap_repeated_frames_dec23.md) at
**3b5d363a9f40b2374558ae563c42b65462b095f3**. The Wilson
input **e135b1b9fab783b10cc0226d06b65fa5c03e6c07** supplies
only the finite slot algebra. The six-run paths require their
own color calculation. The four-offset rectangle gives the
second moment of the character, one, versus nine with common
returns. This contact gives no noncoincident interaction test.

## 3. Local profiles and joint insertions

/root/mixed_profiles_check23 accepted [the local calculation](overlap_repeated_profiles_dec23.md)
introduced at **06e0dbcbedf673f99f9069a8574230a6cad5c942** after
the clarification at **fd916660c33e6a9fcd07e0ec5d8b3634414f82bc**.
The denominator in (2) is the one power already charged at
the site. The reviewer checked the endpoint average, stress
subtraction and the $(q/2-1)\operatorname{div}v$ coefficient
on a $q$-gluino singlet. The same vector admits an asymmetric
spinor lift adding $3\,\mathrm{chir}$. This term depends on the
lift and does not renormalize the unit displacement.

/root/ordered_joint_review23 accepted [the mixed Ward result](overlap_repeated_joint_dec23.md)
at **3ac3b5173af5756767caf3208e9b0fc4bdc4ef49** and
the additional §4 at **7403572988a59a64dc2095023fa952dc47f6f977**.
The review checked the $-\delta W_n$ sign, full order on
partly assigned vertices, gain from each higher block and
the three-box contact. With $r>0$ independent breaking
sources and $s$ singleton breakings the fully assigned
bound costs $C g^{r+s}$. Source restriction, conjugation
and the ordered signs are coefficientwise at fixed orders.
The review uses the cited estimates and accepts neither
a common supplier across measures nor completion of E16.

/root/derivative_scope_both23 reviewed map 1.9.0 against
**c026f5fe6f26ba1339f8379075fe92ba1d285346**, the
profile clarification and the §4 addition at the pins above.
The reviewer accepted the differentiated products, shared
rotations, profile contacts and joint identities within this
family. The proof assumes the named transport and moment
inputs. This adds no second closure for D03.1, E12.1 or
E13.1. The reviewer rejected completion of D03.2 and
E14–E16. The stress and its improvements have not been
isolated, and the physical mass, anomaly and normalization
questions remain. The reviewer ran the first script below
on pinned source copies. The fourth moment is derived by
character orthogonality. The second script, run separately
by the author, also checks its finite rotation counterpart.

## 4. Reproduction and remaining estimate

On the research content at **7403572988a59a64dc2095023fa952dc47f6f977**
after integrating the shared finite checks from main at
**d585a65c735b4bbb8604ac5d0f765cd224b367c5**,
the author ran the following checks with Python 3.14.3
and SymPy 1.14.0.

~~~sh
python3 -I -B -W error check_overlap_repeated_dec23.py
python3 -I -B -W error check_overlap_covariant_jets_dec23.py
ruff check --no-cache check_overlap_{repeated,covariant_jets}_dec23.py
ruff format --check --no-cache check_overlap_{repeated,covariant_jets}_dec23.py
~~~

The two scripts passed 51,297 and 78,856 exact assertions,
respectively. Both Ruff checks passed. The finite tests
include a varying even tangent of nonzero divergence. Omitting
either the divergence or the derivative of the action word
fails the mixed identity on the selected test. They do not
certify the uniform analytic estimates. The November source
blobs of the [target](overlap_repeated_target_dec23.md) were
rechecked at the cited upstream revision.

The next estimate is the separate stress and improvement
insertion in the physical normalized source hierarchy on a
calibrated mass trajectory. The interacting continuum, the
common physical charge algebra and the complete parents all
remain open. This research review grants no points.
Issue 305 remains open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
