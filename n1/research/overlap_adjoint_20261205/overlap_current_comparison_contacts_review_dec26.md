# Scientific review of the comparison on the low-field diagonals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11,
E12.2, E13.2, D06.2 and D08. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI
reviewer. I also reviewed Window.

**ACCEPT [Contacts §§1–4](overlap_current_comparison_contacts_dec26.md)**
at blob **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**
under the named hypotheses, including
[Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1** and its
[signed review](overlap_current_comparison_matching_review_dec26.md)
**dac60f2a2283f117cf16b3806d955c3a41353aa1**.
I verified the 13 local input pins at
**e3e5fda16af7e368fd91527a60841d4df7d92e8c**.
The 12 preceding Matching also agree with main
**232d38767ed2b5d65f395c4dae0afffce25257f7**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
has PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I use the cited analytic estimates as inputs.

1. I challenged the source sign at
   **f2dfdf2babe53939e69fceeedf4d0d7b11a9f213**.
   The revised opening and §4 resolve it.
   In [Reflection (14)](overlap_schedule_reflection_dec26.md)
   **beb174559c379ad9e4ffc9b8e89671e49aeee1ba** the
   field-order factor on the occupied coefficient of a
   block with $m$ odd inputs is $\mathrm i^{m\bmod 2}$.
   Including the source permutation gives
   $\mathrm i^{m\bmod 2}(-1)^{m(m-1)/2}=\mathrm i^m$.
   In particular the occupied pair preimage in the
   bilinear basis enters the field-order difference
   with sign plus. The source substitution has sign minus.
   For a scalar the field-order coefficient is
   $(-1)^{m(m-1)/2}D_B$. Removing $2j$ odd inputs,
   for a nonnegative integer $j$, changes the reversal
   exponent by $j(2m-2j-1)$, of parity $j$.
   This cancels the internal signs, including in a word
   with odd spectators. The order of the remaining
   blocks still contributes its permutation sign.

2. [Original collision (4),(6)](overlap_division_collision_dec24.md)
   **ac6ed47efd644e24705294419e44df5f2dff848e** initially
   includes both equal-parity pairs. In
   [Minimal scheme (a)–(c)](overlap_coinciding_ward_dec25.md)
   **f8ccf51ae90be2654efbbb4f0c8cd2cd20f25d74**, two
   weight-three labels have $w_B=2$, so their bilinear
   has $v_N=0$. Two odd inputs have $w_B=3$ and allow
   exactly the undifferentiated bilinear. Every larger
   nonsingleton fails its parity threshold. This agrees
   with [Products (2)–(5)](overlap_schedule_products_dec26.md)
   **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
   The common centered clover contraction cancels.
   In source order the bilinear coefficient after substitution
   is $-H^2_{d,N}-C^2u_{\{i,j\}}=-H^1_{d,N}$.
   One can compare the exponents on the centered letters
   before applying the common linear centering operation.
   Only deterministic scalars are pulled through that
   operation. A collapsed pair can feed a scalar of the
   outer prescription, with its deficiency unchanged.
   This is included in the logarithmic difference (3).

3. The test $fg=g$ puts exactly the desired profile on
   the pair. Disjointness from $g^R$ kills every joined
   scalar involving the reflected bilinear. The scalar
   on the two odd inputs multiplies its zero mean.
   The even first label gives the plus sign in (4).
   Matching (6) permits the reflected inputs to vary
   by a bounded converging matrix. For the full
   six-dimensional reflected matrix one has
   $$
     c|v|^2\le \operatorname{Re}(v^\dagger G^2_{d,N}v)
               \le |v|\,|G^2_{d,N}v|.
   $$
   This controls the inverse through the cutoff limit
   at each sufficiently large selected period and then
   through the period limit. No sign or invertibility
   of a single component is required.

4. The constant density in (5) uses the microscopic
   site average of Minimal scheme (b) and the average
   of the scalar **exponent** in
   [Translations (5)](overlap_schedule_translations_dec26.md)
   **5f988c639db34254db83b538ce41e709b3d2a66e**.
   For the scalar types $m$ is even and $m+2b\le8$.
   With at least two labels this leaves 13 possible
   pairs of counts before symmetry. The per-root bounds
   in Minimal scheme (5) and Products (6), with bounded
   test lengths and spare cover, allow a fixed power
   of $a_s^{-1}$ after conversion to density.
   There are at most $C(1+|\log a|)$ levels.
   The fixed-period polynomial bound therefore
   suffices without a separate limit of either bare scalar.
   In the coordinates of (5) each original derivative on
   $x_p$ is the tangential derivative minus the derivatives
   in the relative positions. The total order is preserved.
   For positive tangential order the zero Fourier coefficient
   vanishes. In four dimensions $j+5$ integrations by parts
   leave shell exponent $3-(j+5)=-j-2$ and gain at least
   $a^j$. Choose $j$ greater than the polynomial loss.
   Testing the remaining jets by the normalized monomials
   in §3 isolates one normal derivative at a time. For
   joint tests the shell exponent is
   $4p-1+m'p-(m'+4)p-2=-3$.

5. In [Joint limit §§1–5](overlap_joint_schedule_limits_dec26.md)
   **61cffc261002b5877ff8a6035100c614e8fbff8b**
   the substitutions use the full corrected coefficient
   born at the same $t(N)$ on every sublist.
   A scalar acts on its own positions. The other variables
   retain the joint seminorms, so the tangential estimate
   still applies with these factors present.
   Profile differentiation precedes restriction by
   [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
   **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
   The independent complements there are reflection stable.
   No changed block spans strict opposite halves.
   Thus the reflected matrix is obtained by the same
   linear change on positive words and its adjoint on
   their images, with the original margins and permitted
   planes of the measured and auxiliary prescriptions.

I used **git hash-object**, **git rev-parse**, **rg**, **sed**
and **python3 -I -B**. Exact checks via stdin covered
51,744 signed choices of blocks through degree seven,
103,488 cases with additional spectator parities, 535 changes
of diagonal jet coordinates and 108 complex six-component
columns with positive Hermitian part of the test matrix.
Omitting the scalar conversion failed 27,345 of the block
checks. I reran the repository checks for
[Collision](check_overlap_division_collision_dec25.py),
[Coinciding Ward](check_overlap_coinciding_ward_dec25.py),
[Marked identity](check_overlap_marked_identity_dec26.py),
[Composite products](check_overlap_composite_products_dec25.py)
and [Joint schedule](check_overlap_joint_schedule_dec26.py).
All passed. The checks are finite.

Acceptance concerns the two successive selected limits
on all diagonals of the thirty low fields and the stated
extension by a change of prescription. It gives no matching
of independently prescribed higher-field contacts, direct
microscopic mixed experiment, uniqueness across subsequences,
grade, formal proof or gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
