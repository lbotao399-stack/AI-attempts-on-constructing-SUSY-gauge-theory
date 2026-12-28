# Review of the sharp charged spectral tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/contact_review,
distinct same-family internal AI reviewer, 27 December 2026 UTC.
No grading, external refereeing or formal verification.

**ACCEPT within the conditional research scope.** I reviewed
**4d2db005da03c767c6c39677e7cf83bab44b9311** against its parent
**3c224c115238f14636d60ee7cc8986a7efe54bb3**. I verified all
22 dependency pins and checked Proposition 118.6 and Lemma 118.7
in the cited November manuscript, pp. 954–955. I retain the
assumptions of the cited estimates, the one four-axis antiperiodic
massless adjoint Majorana history and its original vacuum at
fixed order and fixed selected period.

* [Trace](overlap_window_trace_dec27.md)
  **194a8009477707e10bdaa255c48da74022fa6f0c**.
* [Jump](overlap_window_jump_dec27.md)
  **d6019596a00ea041b45db95613308e755c1307c0**.
* [Ratio](overlap_window_ratio_dec27.md)
  **94b59c048195c2871d63062148639103103ca225**.
* [Original checker](check_overlap_window_jump_dec27.py)
  **d3c8a37c92c9d4d0c4d26ec74e96e419d0538103**.

**Trace.** The identity $P K Q=P V[D,\phi]VQ$ places the
commutator on the uncut inverse. The central restriction gives
two separated Hilbert–Schmidt bounds. The omitted term has
mean $O(a^{-3}\exp(-b_\Delta/a))$ after scaling by $q^2/a$.
The multiplier on the sharp line costs $q/a$ by the overlap circle.
The conjugate-space factorization contracts the operator norm
and the transpose in the trace pairing preserves the ordered
determinant. The two opposite signs cancel its Pfaffian minus.
All four kernel coordinates must be filled at a singular contribution,
which stays wholly at zero. The $1/M$ high bound applies to one
line against an uncut line, with the stated position factorization,
positive gap and $t,u\ge\epsilon N$.

**Jump.** The physical-height weight can be removed on $v\ge b>0$.
The uncut reading then restores the low part. Marking atoms,
bounding position strips and using variation convergence of the
positive history controls justify fixed endpoints and bounded Borel
observations. Integration against one common phase convolves a
compact logarithmic kernel of bounded variation, giving a uniform
Lipschitz bound on the function of $i q K$. The countable partition
argument and Fatou give the integrated variation bound. After the
cutoff selection this gives logarithmic mean convergence and almost
every grid offset on the prescribed countable lists. The smooth
bottom is taken against fixed observations and can survive.

**Ratio.** Both marks are microscopic here. Averaging the two
orders before applying complex position profiles gives half the
full spin trace. The bound $st\log^2(s/t)\le(s-t)^2$ and the
Hilbert–Schmidt commutator estimates give the claimed variation.
At distinct positive cuts the inverse logarithmic weight is bounded
on the smaller-low, larger-high rectangle. Keeping its inner ends
finite before taking the outer limits excludes any atom at zero
or infinity in the marginal argument. I obtain all four assignments
by subtraction, the stated grid limits with a fixed ratio gap, and
the area bound along the selected sequence.

**Checks and limits.** I ran the following in the proof directory.

    OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_jump_dec27.py

All 26,771 original checks passed. With the plus block first,
$C^{-1}=\Gamma J$ acts on the second chirality by $-\sigma J$.
The original checker used $+\sigma J$. The common minus cancels
in its determinants and norms, so those checks do not certify
an individual covariance sign. In memory I corrected that sign
and added 24 comparisons against $(CD)^{-1}-C^{-1}$, all passing.
My separate tests using nine paired matrices with three colors and
the torus metric passed 36 ordered sharp cases, including the
symmetric trace and logarithmic bound. These are finite tests only.

**Correction and final decision.** I reviewed the only change in
**22d10a37e66791adb9d602b83fbe630597ed519e**, the [corrected
checker](check_overlap_window_jump_dec27.py), blob
**0c877c9a117039f7ea6cd4527e8319769f418812**. The three proof
blobs are unchanged. I reran the same command at this commit.
All **26,807** finite checks passed, including 12 comparisons of
$q((CD)^{-1}-C^{-1})$ with $qKC^{-1}$ and 24 comparisons of
the summed signed bands with the corresponding off-diagonal
block. The factor $-\sigma J$ now acts on the correct column.
Restoring the old sign in memory failed the new signed block test.
I accept the three notes and revised checker together within the
conditional scope above.

The equal two-cut threshold, unrestricted sharp lower sequences,
the antisymmetric two-filter part, general physical generators and
volume uniformity remain open. This review supplies no full D01.2
conclusion.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
