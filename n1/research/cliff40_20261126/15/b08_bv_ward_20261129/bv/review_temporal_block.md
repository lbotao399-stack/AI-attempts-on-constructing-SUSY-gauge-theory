# Independent internal review of the exact temporal BV block

Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent `/root/bv_match_36`.
Author reviewed: `/root/bv_block_36`. Date: 29 November 2026.
This is an internal AI analytic review and independent executable replay,
not external human peer review or a formal proof certificate.

| Reviewed file | SHA-256 |
|---|---|
| `blocking/compatible_temporal_bv_block.md` | `cd174f669d917ee552b8969c2ee5d99764ade9dd454b8ba68138e87ca64d2a8c` |
| `blocking/verify_compatible_temporal_bv_block.py` | `2680799822a02478df4743722a485d3ed22c6923ae179145c216e6fb06f3dda9` |
| `blocking/compatible_temporal_bv_block_certificate.json` | `e27b19feb56276cb06f664b104c702ac453e7ae96874cb55a332ba5d5528561a` |
| Shared dependency `comparison/wilson_fixture.py` | `743a153a0559e234084e5a7b724693b41130d840815d6579efd7b0bfbe678fd3` |
| `bv/blocking_independent_replay.json` | `bb70146da3d81f32fbffd5a7cadf07b94c84198c7f02a1c1c2e7a232153c1c94` |

## Analytic checks

The two-link map \(V=U_0U_1,\ W=U_1\) preserves the complete product
Haar measure. The full intermediate Majorana slice has even dimension
\(12N^3\), so moving that complete slice through a complete retained
slice introduces no ordering sign. The original temporal seam and the
original source clover words remain in the action and insertion.

The variation and cotangent coefficients have the required order:

\[
Q_\xi V=(v_0+\operatorname{Ad}U_0\,v_1)V,
\qquad U_0^*=V^*,\qquad
U_1^*=\operatorname{Ad}(U_0^{-1})V^*+W^*.
\]

Pairing the displayed antifields with the original odd variations
reproduces the transformed Hamiltonian. The field dependence of the
transported second-link covector is essential. The corrected text uses
the repository's left-multiplication frame, with its nonholonomic BV
correction, consistently with the companion proof.

After this cotangent lift, the density factorizes into retained and
fine coordinate densities. The fine Haar and Berezin divergence
integrals vanish. Therefore integrating the full unnormalized density
at zero fine antifields commutes with the retained BV Laplacian.
The odd source coefficient is

\[
\int_{\rm fine}e^{-S_{\rm total}}
 [(Q_\xi S_{\rm total})\chi_a-Q_\xi\chi_a],
\]

with the same minus sign on the insertion contact as in the original
Ward equation. The original ghost support makes the separated probe
contact vanish only after the full source identity has been established.
The pushforward does not require, or prove, \(Q_\xi^2=0\).

I independently checked the fine-block coercivity calculation:

\[
\frac{D_{ff}+D_{ff}^\dagger}{2}
=(1+m)1+\frac12\sum_{i=1}^3(2-T_i-T_i^\dagger)
\ge\frac{2591}{2592}1,
\qquad\|D_{ff}^{-1}\|\le\frac{2592}{2591}.
\]

It is valid uniformly in all original links and at the prescribed
coupling. It controls the fine inverse alone. It does not exclude a
kernel of the full physical matrix or a zero of the physical response
determinant.

The Schur complement, conditional mean and ordered two-source formula
have the correct signs. In particular the fine contraction and the
product of retained means add in the physical ordered pair; the
coefficient of two left odd external sources has the opposite sign.
Differentiation retains the fine Pfaffian derivative, inverse derivative,
Schur derivative, both source-row derivatives and the contraction
derivative. After the retained integration these are complete
complementary minors, so no retained or physical inverse is needed in
the general theorem. The normalized mass response retains its separate
partition-function contact.

The scope paragraph correctly identifies the already nonzero
first-ghost Wilson breaking, with external \(\xi\), in addition to
the missing higher-ghost data. It does not infer a zero quantum master
defect from exact BV pushforward.

## Independent executable replay

I read the verifier and ran

```text
python3 -I -B blocking/verify_compatible_temporal_bv_block.py
```

from the packet context. All three scientific method groups passed.
The replay validates the stored full certificate and records the short
result in `bv/blocking_independent_replay.json`. The tests include the
noncommuting product/cotangent term, the compact-fiber source-inclusive
BV pushforward with a nonzero insertion contact, and the complete
36-coordinate Wilson Schur/Pfaffian/source/mass-response fixture.

The last fixture is explicitly \(3\times1\times1\times1\), at a
fixed gauge configuration, with overlapping short-period supports.
Its complete 16-by-16 source-pair comparison checks contraction and
contact algebra; it does not evaluate the required original separated
\(N^4\) gauge integral. A later separate actual-link-response check
is outside the three frozen files reviewed here.

## Verdict

The exact block theorem and its stated finite checks pass this review.
No physical signed center, determinant margin, small regular residual
or asymptotic tuned family follows. No score increment is justified.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_match_36`.
