# Independent review of the adjoint full-operator audit

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/qcd_transfer`.
Human operator: Li Botao. Date: 2026-12-01.

Reviewed authored file: `adjoint_full_operator_audit.md` by
`/root/chiral_transfer`.

Exact reviewed SHA256:
`f3f3083e3c1dae7fdd2c97caa3fbded1a2df86d9d7e702b6ff6883f947bafa03`.

Its source-manifest SHA256:
`518cadf7bc967fab0662dc79e7fab6f2ba6f2deef2b59ba6268f3ffb75e3dd96`.

Donor repository and immutable commit:
`yang-mills-group/OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`.

## Verdict and exact scope

Accepted as a bounded finite full-operator derivation and source audit.
The fundamental-to-adjoint norm bound, the Hermitian Wilson-kernel gap,
the constant spin real-form identity, the complete Ginsparg–Wilson
identity, and the stated complete-operator locality bounds are justified.
The temporal-only seam extension is correctly distinguished from literal
instantiation of the donor's lattice frame.

The revised artifact removes the occupied-band orientation construction.
It neither adopts that method nor claims an alternative proof of its
measure statement. All spinor and adjoint-color entries remain in the
operators used here. This review authorizes no new regulator route,
milestone completion, or score change.

No Lean compilation was performed. Exact source hashes and independent
finite matrix calculations are separate from the analytic review.

## 1. Admissibility and kernel estimates

The source's operator norm convention is explicit in
`YM/CF/Operator/Basic.lean`, lines 6–9. Its generic `WilsonFrame` in
`YM/CF/Operator/Gap.lean`, lines 21–34, requires four unitary translations,
their commutation with spin, Hermitian Clifford matrices, and the
chirality identities. It does not fix SU(5) or its matter representation.

On the complexification of the real adjoint of SU(2), conjugation on
traceless two-by-two matrices is unitary in the trace Hilbert norm.
The author's two-term triangle inequality therefore proves

\[
 \|\operatorname{Ad}(U)-1\|_{\rm op}
 \le2\|U-1\|_{\rm op}.
\]

The same elementary plaquette must occur on both sides. The resulting
constants are exact:

\[
 2\cdot\frac1{120}=\frac1{60},
 \qquad
 1-30\cdot\frac1{60}=\frac12.
\]

`WilsonFrame.gap` and `bounded`, in `Operator/Gap.lean`, lines 199–236,
then give the claimed full-matrix inequalities

\[
 H^2\ge\frac12\,1,\qquad\|H\|\le13\le16.
\]

These concern the source's negative-mass Wilson kernel. They do not
establish an inverse bound for the physical massless fermion or an
admissible-background concentration estimate in the original gauge law.

## 2. Boundary-condition finding resolved in the revised artifact

The literal definition `Lat.seam` in `Lattice/Frame.lean`, lines 26–29,
places a negative sign across one cut in every direction. Thus its
`Lat.band` theorem uses antiperiodicity in all four directions.

For the original spatial-periodic, temporal-antiperiodic condition, the
spatial signs are one and the temporal sign depends only on the temporal
coordinate. The translations remain unitary. In a plaquette with two
different directions, translating in either direction does not change
the other direction's sign. Both ordered two-hop paths therefore have
the same real scalar sign. The source's commutator calculation
`shiftNear` applies with unchanged norm bound, after defining this
modified frame. The generic `WilsonFrame.gap` applies directly to that
frame.

The same signs are fixed independently of the gauge field, so they
preserve the finite propagation and local link dependence used below.
This analytic extension is justified. It is not a claim that an
appropriate Lean frame definition has already been added or compiled.

## 3. Full-matrix spin real form

I independently checked the exact four-by-four matrices in
`Lattice/Cliff.lean`, including all Clifford products, chirality,
the transpose and unitary identities for `spinJ`, and

\[
 \texttt{spinJ}\,\operatorname{cc}(\texttt{spinJ})=-1.
\]

In a real orthonormal adjoint-color basis, each link is a real orthogonal
three-by-three matrix. Its color action commutes with the spin factor.
The finite site permutations and both sets of real seam signs preserve
the same relation. The source definitions of `lap`, `diff`, `inc`,
`H0`, and `H` use real scalars and operator sums and products. Thus the
claimed complete identity follows without discarding any field:

\[
 H(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})
 =(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})
                  \operatorname{cc}(H).
\]

An adjoint translation satisfies this relation as well: if a unitary
translation intertwines with a unitary spin real form, taking adjoints
and multiplying by that real form on each side gives the stated
adjoint intertwining identity. In the present real-color basis it also
follows directly from realness of the translation matrix.

The identity alone is not an unsquared Majorana measure normalization,
a determinant-phase theorem, or a discrete axial-measure theorem.

## 4. Complete overlap identity and locality

The author uses the complete operator from `Lattice/Overlap.lean`,
and not its restriction to selected columns. The real series in
`Operator/Series.lean` has

\[
 \|1-H^2/256\|\le511/512<1.
\]

The complete involution identity for `polarity` and the full chirality
identity give, by ordinary matrix multiplication,

\[
 \texttt{chir}\,\texttt{overlap}
 +\texttt{overlap}\,\texttt{chir}
 =2\,\texttt{overlap}\,\texttt{chir}\,\texttt{overlap}.
\]

The full-operator series tail has exactly the asserted bound because

\[
 \frac{\|H\|}{32}\frac1{1-511/512}
 \le\frac{16}{32}\,512=256.
\]

Each translation has range one, `H` has range one, and
`slack(H)=1-H^2/256` has range two. Multiplication by chirality acts at the same site.
The finite series polynomial used in the audit consequently has range
at most \(1+2k\), including at \(k=0\), and has the corresponding
local dependence on gauge links. These are the generic operations in
`Lattice/Local.lean`, lines 20–117.

Taking a matrix entry cannot increase the operator norm. For separated
entries the polynomial entry vanishes; for two gauge fields agreeing in
the stated neighborhood their polynomial entries agree. Thus the one-
and two-field bounds are respectively

\[
 256(511/512)^k,
 \qquad512(511/512)^k.
\]

This is a direct complete-operator proof. It does not use the donor's
occupied-band locality theorem as a replacement for a field-preserving
calculation. The locality statements remain restricted to the admitted
fields and to distances measured on the fermion lattice.

## 5. Source and mass conclusions

The completed donor theorem fixes three copies of the SU(5)
antisymmetric-two-index plus antifundamental matter. Its gauge no-mass
argument does not transfer to a real adjoint: the invariant color metric
permits the scalar Majorana bilinear. The revised audit correctly leaves
the original source dictionary, normalization, phase, and exact axial
Jacobian as separate obligations.

In particular, evenness of a finite index does not imply divisibility
by four. The displayed axial factors at indices four and two are
respectively one and minus one. Neither the kernel gap nor the
full-matrix real form supplies the missing admitted-sector divisibility
statement. The conditional discussion therefore does not establish the
massless trajectory or replace Wilson B08.

## 6. Exact verification actually performed

Companion script: `verify_adjoint_full_operator_review.py`.
Receipt: `adjoint_full_operator_review_receipt.json`.
The executed receipt has `passed=true`, using SymPy 1.14.0.

I independently recomputed the Git blob hash of all 16 cached files in
the original source-retrieval manifest. All matched. I then reran the
source check using the revised manifest: all 11 retained sources matched,
and the current receipt records `verified_blob_count=11` and
`source_hashes_checked=true`. Those byte identities are evidence of the
inspected source content, not a proof replay.

The matrix fixtures also run independently of any source cache:

```sh
python -I -B verify_adjoint_full_operator_review.py
```

To repeat the additional source-identity check, supply the manifest and
a directory containing its exact source paths:

```sh
python -I -B verify_adjoint_full_operator_review.py --manifest adjoint_full_operator_sources.json --source-cache /path/to/source-cache
```

Without these optional arguments the script explicitly records that no
source hashes were checked; it does not assume a private scratch path.

The independent finite fixtures retain 24 spin-color-site entries on
the rectangular \(1\times1\times1\times2\) torus. They use rational,
noncommuting adjoint rotations of actual SU(2) elements and a nontrivial
site gauge transformation. They check both all-direction antiperiodicity
and the original spatial-periodic, temporal-antiperiodic signs. Every
translation is unitary. Hermiticity, the full spin intertwiner, gauge
covariance, and preservation of the spin pairing by gauge congruence
all have exactly zero residual.

Each fundamental link in these fixtures has distance at most \(1/6250\)
from the identity, so the plaquette bound follows from

\[
 4/6250<1/120.
\]

The rectangular fixtures check the abstract full-matrix algebra and seam
handling; they are not claimed as literal cubic `Lat.frame` instances.
The all-volume and cubic-lattice conclusions rest on the analytic
operator arguments above. No finite test is used to infer a continuum
limit, physical source normalization, or an all-scale interacting bound.
