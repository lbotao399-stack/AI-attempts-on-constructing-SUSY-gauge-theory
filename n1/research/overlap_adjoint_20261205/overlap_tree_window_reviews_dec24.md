# Independent reviews of the descending overlap spectral window

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and recorder,
24 December 2026 UTC. Input **dc8b8b5053bb54962f9aa5148cd8334f6c6baaba**.
Both reviewers read the candidate at
**ac973f391af07a217629254dd3436050b9fcfa0c**,
tree **20f81066a0fca56afe02702384c186ac41f71337**.
These are two internal Codex GPT-6 Luna AI reviews.
Neither is external human refereeing or formal verification.

## 1. Technical review

ACCEPT from /root/tree_rotation_technical24 for the bounded result.
The reviewer checked the [target and original law](overlap_tree_window_target_dec24.md),
the [conditional entropy and rotation](overlap_tree_window_rotation_dec24.md),
the [resolvent response](overlap_tree_window_response_dec24.md),
the [ternary subcells](overlap_tree_window_cells_dec24.md)
and the [trace inequalities](overlap_tree_window_velocity_dec24.md).

* Each plaquette meets at most one free bond. Conditional
  independence holds in the gauge reference. The Gaussian
  posterior bound treats all the actual free lines together.
* Removing the Gaussian shifts uses a column fixed before
  the shifts. The path differences enter separately. The
  single-line operator estimate is uniform on the clean tube.
* The tube failure power is $17/16+7/8-5/2=-9/16$.
  The response after noise removal costs at most
  $C\ell^{20}\beta^{-7/256}$. The near-cell sum has power
  $-1/128$ before absorbing the logarithms. Compression
  retains both copies of the same smooth spectral weight.
* The Wilson gap is used inside the sign. The covariance
  estimate on the physical operator is restricted to singular
  values above $\beta^{-11/10}$.

## 2. Scope review

ACCEPT from /root/tree_window_scope24 for
[the normalized twelve-slot trace (1)](overlap_tree_window_velocity_dec24.md)
alone. The reviewer checked the exceptional offsets, the private
interval and its exclusion from another cell, the four adjoint
rotations and the low and high sharp cutoffs. The statement
holds at every indicated mass including zero. The portion
through $\beta^{-11/10}$ still permits
$2-\sqrt2+C\beta^{-1/512}$.

The [C14.1 criterion §3](../../milestones/spectral_sources_1_11.md)
still requires control of all ordinary degrees on the actual
nested means, the joint profiles, paths, coincidences and terminal
observations with their original normalization. The present
trace bound establishes neither that result nor D01.1, a
limiting excitation or a physical gap. No grade change.

## 3. Replay

Both reviewers and the author ran the
[finite checks](check_overlap_tree_window_dec24.py).
The author's replay used Python 3.14.3 from the repository root.

    python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_tree_window_dec24.py
    PASS 92787 exact checks

These cover finite identities, digit geometry, compression
and rational exponents. The written arguments supply the
estimates uniform in the cutoff.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
