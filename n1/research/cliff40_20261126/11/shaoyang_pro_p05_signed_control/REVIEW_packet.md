# Final independent AI integration review

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
Human operator: Guo Shaoyang. Review type: distinct-agent internal AI integration
and scope review, not external human refereeing or formal verification.
I independently reviewed the ramp, witness-budget, source-Gram, and negative
neighborhood proofs and replayed their verifiers, as recorded in the separate
reviews. I authored the spin-trace contribution, so **this is not an independent
review of that proof**; its distinct review is `REVIEW_spin_trace.md`, by
`/root/negative_sector`.

## Reviewed integration versions

| File | SHA-256 |
|---|---|
| `README.md` | `87710e2bc6907241d8dd454a09b50502097783c7064f99564316a2334d3c2bda` |
| `scope_and_failed_routes.md` | `bad40f4c27217c9a7eb99130c82153072264740abec956ec7f5941446a527c4f` |

Scientific input main is `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`;
PR246 input is `e5bb30e5900fd62b7ee42264d974b0359404d75d`;
frozen rubric pin is `b1ad828db63243a62941cc7416fe970710ffc654`.
This review does not attest to later publication, CI, or an unobserved remote
commit. Those belong in the receipt and final PR metadata.

## Integration verdict

Accept the README as an accurate account of the bounded mathematical packet.
No unresolved mathematical or scope objection remains after the corrections
listed below. This is acceptance for a draft research contribution, not C14
completion, a score change, or permission to merge.

1. **The original measure is preserved.** Every physical conclusion uses the
   original unblocked compact Wilson gauge density, Wilson–Majorana matrix,
   thermal seam, and signed partition. The positive comparison references are
   identified separately. The global convention now explicitly means
   `Pf(CD)/Pf(C)` with the inherited orientation, including every `p_*` and
   source coefficient; no odd-volume charge-phase ambiguity remains.
2. **The PR246 interface is exact.** Its algebraic `a,b,s` identity applies to
   any specified positive reference in the same gauge integral. For the ramp
   reference, `M_(1/2)<=p_*` gives `a+s<=1`, and the original physical transfer
   gives `a-b=Z/Z_*>=exp(-E)`. Their ratio yields exactly the same-radius source
   bound. This does not import the separate fixed-terminal conditional root
   theorem or identify its internal matrix with the unblocked physical matrix.
3. **Source scope is correctly retained.** The canonical envelope includes
   every degree, vacuum, exact physical zeros, and full saturation. Actual
   transport/contact coefficients remain in the input polynomial norm. The
   corrected README explicitly says that this functional inequality does not
   independently bound the full physical dictionary uniformly in scale.
4. **Finite numerical claims have the right meaning.** The N=432 mass exactly
   matches the original negative-field certificate. The certified exponent
   intervals and the `2.5e18` / `4e-19` consequences agree with the separately
   reviewed rational certificate. They are weak inequalities on actual finite
   integrals at that mass, not ensemble measurements or a root determination.
   Old and new auxiliary references are not interchanged.
5. **Original versus new work is separated.** Vacuum mass reflection, the
   positive thermal transfer, its extensive loss, earlier first-order
   suppression, and the archived short-walk vacuum attenuation are credited
   as inherited results. New claims are the reduced ramp budget and Green
   constant, complementary-coordinate source attenuation, the separately
   reviewed spin-trace improvement, and the quantified finite neighborhood.
6. **Mass and limit domains are explicit.** The physical negative-mass interval
   is stated numerically. No independently established physical tuned root is
   asserted. The remaining `Vt^(5/2)` term is exposed, and the README does not
   turn the finite negative certificate or its neighborhood into a
   thermodynamic statement. The fixed-terminal conditional law requires a
   separate bridge.

## Independent check of the method obstruction

I checked `scope_and_failed_routes.md` independently of its author. On the
actual identity spatial field, the modes with
`|n_i|<=floor(N sqrt(u)/8)` obey `w(n)<=u`, since the exact rational comparison
`6(22/7)^2<64` holds. Their count includes all six canonical spin/color copies.
The empty-occupation middle Fock factor gives the displayed product lower
bound, and an invertible common pairing congruence preserves its optimal
comparison constant. Continuity of the ramp and finite-dimensional generalized
eigenvalues correctly extends the lower bound to an essential supremum.

For `0<u<=1`, the logarithmic estimate is in the correct direction, and
`2floor(q)+1>=q` gives
`N log(c_slice)>=3a V u^(5/2)/512`.
The admitted `a>9/16` yields exactly `27/8192` after replacing `u` by `t`.
I executed the two rational constant checks directly with `Fraction`.
The statement concerns the specified proof's worst slice and occupation cost,
not the actual auxiliary/physical partition ratio. Its `u<=1` hypothesis is
retained in the README table. No gauge-independent factorization or lower
physical total-variation claim is inferred.

## Review corrections and resolution

The initial README received four precision comments, all resolved in the hash
above: explicit oriented Pfaffian normalization; replacing vague window wording
by `0<t<=1/2592`; separating the functional bound from a uniform source-dictionary
budget; and parenthesizing the principal Gram determinants unambiguously.
These corrections changed neither the scientific inequalities nor their
independently reproduced certificates.

The packet should remain a draft for the existing main process unless the
repository's separate final-head checks and explicit merge permission are
satisfied. Its unresolved scientific input is the integrated occupation/low-mode
or negative-event determinant control needed to avoid the extensive comparison
cost on an independently established critical trajectory.

Final formatting addendum: the README source-Gram table changed its absolute-value delimiter from literal Markdown pipe characters to LaTeX `\lvert`/`\rvert`. I independently read the changed row and reversed that one replacement in memory; its SHA-256 exactly matched the previously reviewed README hash `f8a26dcb12f015bc94a67b8f1c77e30e21237278fdc4f49b7cd94b549b33f2c3`. Thus the current README hash above differs only by this rendering fix, with no mathematical or scope change.
