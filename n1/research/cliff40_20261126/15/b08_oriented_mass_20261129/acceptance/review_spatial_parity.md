# Independent analytic review of the spatial parity calculation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/oriented_acceptance_35`.
Human operator: Li Botao. The reviewer is distinct from the author
`/root/oriented_center_35`. This is an internal AI analytic review,
not external human refereeing or a formal proof-system certificate.

## Frozen material and replay

Input: PR 218, commit
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`, tree
`352b70b2cac5afa684992af3afd65d48dc84ab47`.

Reviewed proof: `orientation/spatial_parity_nonelimination.md`,
8,973 bytes, SHA-256
`e08c402a7f53276d780c72ac90ac82fcc927ab5bd22be13c339314b694b58487`.
Reviewed verifier SHA-256:
`0a55dc4f41e82ea67b5bede865c7be92775d9d7cd5a698cd3d1a7ba12b02233c`.

I matched all three copied suppliers against the independently fetched,
untruncated input tree and recomputed their Git blobs and SHA-256 values.
I replayed the author's script using `python -I -B`. Its six exact
groups and 62 assertions passed. All seven reviewed orientation files
were identical before and after replay. The byte identities and results
are recorded in `orientation_reviewed_bytes.json` and
`orientation_independent_replay.json`. These provenance checks are
separate from scientific groups.

## Independent analytic checks

**Accepted in its stated non-elimination scope.** The Majorana phase is
essential. The inherited Clifford identity gives

\[
\gamma_0^TC\gamma_0=-C,
\qquad
(i\gamma_0)^TC(i\gamma_0)=C.
\]

The complete fermion action is preserved because the spatial link
inversions exchange forward and backward hopping at the same time as
conjugation by `i gamma_0` exchanges their spatial Clifford factors.
The temporal factors, original mass, time coordinates and antiperiodic
boundary condition are unchanged. Each spin transformation has
determinant one. Each exchange of two complete twelve-coordinate site
blocks has sign `(-1)^(12*12)=1`. Thus the fixed Berezin orientation,
and consequently the oriented Pfaffian itself, is retained. Positivity
of the Pfaffian is not assumed in this symmetry argument.

For every clover, reflection maps its complete four based paths to the
four paths or their inverses with the correct orientation. The electric
clovers change sign and the magnetic clovers do not. The electric
Clifford bivectors anticommute with `gamma_0`, while the magnetic ones
commute. Their full spinors therefore transform identically by
`i gamma_0`; the mixed term is not parity odd.

I checked the additional full-defect reasoning against the inherited
polynomial source identity. The spatial components of the supercurrent
transform by `-i gamma_0`, and the spatial centered derivatives change
sign as well. Their divergence transforms by `i gamma_0`, as does the
temporal term. The endpoint-averaged gauge derivative is preserved in
the temporal direction and changes sign in a spatial direction under
spatial inversion. Applying this to the complete fermion action gives
the same direction-dependent sign for the entire cubic bracket. Its
sign cancels the sign from the exterior `gamma_mu lambda`; both endpoint
derivatives and all cubic terms remain. The original polynomial
identity then supplies the transformation of the full remainder `R`.
No integrated strip Ward identity is substituted inside a coincident
unintegrated polynomial.

The mass insertion `Sigma` is invariant. Consequently changing
variables in the full source generating integral commutes with taking
its mass derivatives and with the connected normalization subtraction.
This transports all contact terms together, including two cubic sources
and further mass insertions. The six executed groups test Clifford,
hopping, clover, measure and readout algebra; this full cubic and
connected-source conclusion is an analytic argument, not an additional
claim about what the finite script executed.

For the complete two-source matrix, parity gives

\[
\mathcal G\longmapsto-\gamma_0\mathcal G\gamma_0^T.
\]

Cyclicity of the full spinor trace and the inherited charge-conjugation
identity then give, with no spinor component discarded,

\[
\begin{aligned}
-\operatorname{tr}(\gamma_0^TC\gamma_0\mathcal G)
&=\operatorname{tr}(C\mathcal G),\\
-\operatorname{tr}(\gamma_0^TC\mathcal G)
&=\operatorname{tr}(C\gamma_0\mathcal G).
\end{aligned}
\]

Thus both original readouts are even. The complete unfiltered
determinant probe transforms covariantly by the same unitary spin
matrix; its physical pairings remain invariant. The proof does not
assert that the vector itself is unchanged. The transformation applies
separately in each independent thermal history of the numerator.

## Acceptance scope

The result excludes one proposed symmetry shortcut. It does not
determine the actual mixed signed center, show that this center is
nonzero, exclude the physical determinant at an admissible tuned mass,
or provide a fixed-trajectory residual family. It therefore closes no
new leaf of the unchanged acceptance criteria and receives zero new
completion credit. The reviewed score remains `1011/25=40.44`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/oriented_acceptance_35`.
