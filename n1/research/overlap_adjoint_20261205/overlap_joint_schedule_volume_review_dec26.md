# Scientific scope review of the joint four-space limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and
D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/folded_review, a
distinct same-family internal AI reviewer. I also reviewed
the retained variation, local rows, contact table and sewing.

**ACCEPT [volume §§1–4](overlap_joint_schedule_volume_dec26.md)**
at blob **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
under the stated hypotheses. All 15 input pins matched
**31ce6ad976400a00b3b90cd651051661ffdb668d**. In particular I use
[Fixed limit](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b** as a hypothesis,
with [Sewing](overlap_joint_schedule_sewing_dec26.md)
**599d8226d8e7f5990d673531c3631825515b9c8b**,
[Contacts](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6** and
[Table](overlap_joint_schedule_table_dec26.md)
**e740066ac9bbe1c41b68ec70286c9397fefc5486**.
The other 11 matched main
**79fbd58a98704d0e04189e772203e37ee72efb4e**, including
[Limits](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336** and
[Translations](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
has PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* On $d=3^i$ the prescribed $u=3^j/32$ gives
  $d/u=32\cdot3^{i-j}$ eventually. Translating
  by a period preserves the common lower corners.
  Each sign change has determinant $(-1)^{12}=1$.
  Count at most $2+R/u$ cells on each axis,
  giving $u^4(2+R/u)^4=(R+2u)^4$ and one
  additional $u$ for the second budget. This
  uses the spin-color norm of the profile.
  Include both link ends, all decisions and
  the compact translation cell in the lift.
  Reflection §5 propagates the margins since
  $3(8b_l)-b_l\ge 8(2b_l)+2$.
* In (1) take the full rotation mean on the
  finite tree block before projection, with
  the two square budgets. The degree-$k$ term
  of Forest (2) covers $(C\sqrt{1+k})^k/k!$.
  There is no cross pairing with the remaining
  block. Its absolute pairing count times $k!$
  is at most $(b-k)!\,k!\le b!$. Odd $b$ gives
  zero. Apply multilinearity for sums of types
  and truncate fixed square tails in this same
  bound. The gauge factors cost one bounded
  profile sum each, including repeated reads.
* The ratios of the specified shrinking widths
  use the common cutoff sequence. Weak selection
  of the stencil laws suffices for their fixed
  smooth tests. At fixed positive widths the
  Borel observations use the same Haar variables
  and incidence maps once the offsets stabilize.
  This gives variation convergence on the fixed
  local graph. A dense set of continuous functions
  on each finite group product, the countable
  widths, radii and equality coordinates require
  just a further subsequence of the periods.
* In (2) transfer the complete word at fixed
  $W_0$ with shared choices. The alternating row
  bound is the product of the cell norms. The
  physical density alone is equivariant, so the
  rotation average on the auxiliary variables is
  contractive after Fixed limit (1). Use its
  matching parity part in Limits (8), taking
  label cap one for an empty physical list.
  The filled-cell exponent uses $d^4/M^4=\ell^4$
  and $V_s/M^4=(\ell/a_s)^4$ for $M=d/\ell$.
  The local reference law is a probability.
  Each partition in Translations (5)–(7) uses
  each physical profile once. Hence the bound
  is uniform in $d$ and $W_0$.
* Limits §4 gives one selection for all local
  integrable tests. The finitely many transferred
  levels converge in that norm for each fixed
  test, with the same fitted parameters. Fubini
  gives measurability in $W_0$. Replace the
  measured factor in variation first, then use
  dominated convergence against the limiting
  variation. This justifies (3) for jointly
  Borel arrays. For (4) the loss of $mq$
  derivatives leaves $4q+2$ in dimension $4q$.
  The cutoff tail uses Fixed limit §5 at each
  period. Only the cutoff limits need the
  uniform estimate (2).
* For an unmarked index selection use Contacts
  (4) before projecting the centered output.
  Saturation (3) and chirality preservation
  move the projection through the substitutions.
  On finitely many local slots only the signs of
  those slots are needed. No projection through
  the higher mark maps is asserted. Their total
  uses the original common vacuum with all
  compulsory factors and trivial center background.

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3 -I -B** via stdin. Exact auxiliary
checks covered 1,840 grid and support cases, 2,475
cell scalings, 8,385 factorial splits, 15,480
Fourier orders, 10,731 index selections and 792
margin and sign cases. These test arithmetic and
counts. Acceptance covers the iterated limits on
the stated subsequences for fixed local data.
It implies no interchange of limits, regulator
uniqueness, grade, formal proof or gap.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
