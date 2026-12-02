# Independent review of the Gauss-electric coercivity supplier

2026-12-02. Reviewer: GPT-6 Astra Pro `/root/november_relative_bridge`.
Author reviewed: GPT-6 Astra Pro `/root/actual_signed_face`; the separate
`/root` contribution to the uncertainty subsection is included in this
review. Human operator: Li Botao. No author files were edited.

**Disposition: ACCEPT within the stated positive-form supplier scope.**
I found no blocking mathematical or source-scope issue. This acceptance
does not certify the complete Ward residual, a negative integrated
numerator, a critical trajectory, or a score increase.

## Frozen inputs

All paths in this table are in `science-next/actual_signed_face/output`.

| File | SHA256 |
|---|---|
| `gauss_electric_coercivity.md` | `a66ef9685ac90d8cb5ad09432ea9a087c0a5c7ebda7692b58ebbb1b938fd6197` |
| `verify_gauss_electric_coercivity.py` | `d4f35fcfc6e63b95d2eb7b02f180721e73c5c2a6dbd77e4c9d16db44b32b62e5` |
| `gauss_electric_coercivity_sources.json` | `ab101277442232e4104b5b60f1b853b8b59b73b1d4625e809bc7474d42aebc54` |
| `gauss_electric_coercivity_receipt.json` | `b0bd77b28100bd8742e0b0ed42e01cb2bcc690fb78bd9a0ee0d92e76d7c47ae1` |

## 1. Source and normalization verification

I fetched all six source-manifest files at their stated immutable commits
and compared the UTF-8 byte counts, Git blob hashes, and SHA256 values.
All six agree exactly with the manifest. I read the portions actually used:
the complete 64-state color decomposition and native charge contact; the
outward endpoint conventions; the original Weyl matrices; the complete
point-split force; the full coherent source-map boundary; and the
source-plane theorem's mass domain, marked operator, propagated columns,
and equation (29).

I additionally fetched the complete original `source_transfer_theorem.md`
at commit `74550a0e38db543b07de0ee34fc4efd85aec0222`, path
`n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md`.
Its Git blob is `75324f1cb1179284b54652d2eb2dc8f16e2087a5`, SHA256
`2957edc0d24f105e3a76027259bd089a6a7ae08cb2b47fe95d146829b0970de3`,
and UTF-8 length 23939 bytes. Its Sections 1–2 give
`psi=v`, `bar(psi)=u^T epsilon`, the complete graded coherent map,
and the separate left-annihilation/right-creation insertions. These
support the displayed canonical column while also showing why its
undressed square must not be identified with the full electric mark.

In particular, the source-plane theorem is valid for
`-3/4<=m<=1/2592`, `beta>=1`, all `3|N`, `N>=36`. Its equation
(26) uses exactly the two propagated arcs displayed in the new proof.
Its equation (29) has precisely the constants copied into equation
(17). Thus the auxiliary value `m=-1/2` and every complex source
pair are within the cited domain. No unproved mass-window enlargement
or replacement of one thermal arc is used.

## 2. Endpoint signs, all representations, and sharpness

With the author's differentiation convention, the coordinate vector
fields have

\[
[L_a,L_b]=-\epsilon_{abc}L_c,
\qquad [R_a,R_b]=\epsilon_{abc}R_c.
\]

Consequently both `-iL` and `iR` have the ordinary Hermitian
`su(2)` commutator. The symmetric derivative is their difference,
and the Gauss generator is their sum, exactly as stated. This checks
the sign which later produces the positive charge term in the square.

For arbitrary half-integer endpoint spins, the pair difference square
is bounded below by `(j-k)^2+j+k`. The three pair Casimirs commute
with the total endpoint spin. In the physical singlet decomposition
that total spin equals the matter spin `r=0,1,2`; hence

\[
r(r+1)\le3r\le3\sum_i(j_i+k_i)
\le3\sum_{i,a}(-iD_i^a)^2.
\]

No high endpoint representation is excluded by this argument. The
native full-Fock contact `3 rho^2` then gives constant `9`.

The proposed sharpness states are legitimate gauge-invariant spin
networks. Put spin 1 on a closed spatial cycle, couple its two
endpoint representations to spin 2 where required, and contract
with the onsite matter spin-2 representation to a singlet. Nonzero
intertwiners produce a nonzero section: integration of the independent
link matrix coefficients by Peter–Weyl orthogonality reduces its
squared norm to positive intertwiner norms. This argument includes
the one-charged-vertex construction for the local bound and the
all-charged-cycle construction for the spatially summed bound.

## 3. Full four-row square and source position

Expanding both Weyl blocks gives the fixed-direction color matrix
`2 delta_ab+i epsilon_abc rho_c`. For two distinct directions,
the two blocks give a color-symmetric bilinear multiplying the
antisymmetric Clifford direction factor; the commuting electric
derivatives cancel the reversed pair. For distinct sites the two
canonical anticommutators give zero, including shared-link cases
because the left and right actions commute.

For the remaining same-site color term,

\[
\frac i2\epsilon_{abc}\rho_c[-iD_i^a,-iD_i^b]
=-\rho\cdot(J_{{\rm out},i}+J_{{\rm in},i}).
\]

The original Gauss equation changes this to `+rho^2` after the
direction sum. Thus the full canonical square is exactly
`2 sum(-iD)^2+sum rho^2`. The spatial charge contact is exactly
`3 sum rho^2`. Writing their actual form values and applying the
previous bound yields `3R/(2E+R)<=9/5`, with equality on the
all-charged cycle. This verifies the constant and its claimed
sharpness without discarding any canonical spin row.

The proof correctly distinguishes this explicitly written canonical
differential operator from the full coherent electric clover mark.
It also distinguishes acting at the outer propagated cut from
acting at the marked source inside a thermal arc. Its final scope
paragraph retains every density derivative and point-split force
term and assumes no inverse-arc conjugation estimate.

## 4. Domains and column families

On a fixed finite spatial lattice, the finite Peter–Weyl cutoff
commutes with every left/right derivative and with the Gauss
projection. Applying these cutoffs to a vector in the finite sum
of derivative form domains converges in form norm. Matter charges
and canonical CAR matrices are bounded. Therefore the core
identities and inequalities extend to the claimed closed forms.
Individual color derivatives may leave the physical subspace;
their norms are correctly taken in the ambient kinematic space,
and the summed form is gauge invariant.

Applying the positive forms column by column and taking monotone
sums is valid. The original propagated current columns have
nonempty smooth convolution arcs at every allowed finite cutoff;
all canonical coefficients are smooth on the compact spatial-link
space in the cited mass interval. No full spacetime Pfaffian
inverse is needed for this domain statement.

## 5. Independent uncertainty calculation

I checked the full derivative/Cauchy–Schwarz calculation. For each
of the three cyclic base plaquettes, only the outgoing part of its
chosen `D_i` differentiates the plaquette. With the prescribed
`T_a=-i sigma_a/2`,

\[
\sum_aT_a^2=-\frac34I,
\quad
\sum_aD_i^a\operatorname{tr}(T_aU_p)=-\frac32q_p,
\quad
\sum_a[\operatorname{tr}(T_aU_p)]^2=1-q_p^2.
\]

For the `3N^3` plaquettes, integration by parts and the complete
column sum give

\[
\frac94(3N^3)^2(1-\epsilon)^2
\le8(3N^3)\epsilon\,
\frac{\sum\|D\,\mathrm{column}\|^2}
     {\sum\|\mathrm{column}\|^2}.
\]

The resulting constant is `27/32`. The full contact has upper
bound `18N^3` times the column norm, so its relative constant is

\[
18\cdot\frac{32}{27}=\frac{64}{3}.
\]

The Casimir/electric-derivative ratio is at most
`(64/9) epsilon/(1-epsilon)^2`. Inserting that ratio into
`3R/(2E+R)` gives exactly

\[
\frac{96\epsilon}{9(1-\epsilon)^2+32\epsilon}.
\]

Both substitutions are monotone on `0<epsilon<1`: the derivatives
of the two variable factors are respectively
`(1+epsilon)/(1-epsilon)^3` and
`864(1-epsilon^2)/(9+14epsilon+9epsilon^2)^2`, both strictly
positive there. The proof expressly makes no smallness assertion
on the finite prefix where its cited source-plane upper bound is
at least one.

## Executed verification and disposition

I ran

```text
python science-next/actual_signed_face/output/verify_gauss_electric_coercivity.py
```

All **1065 exact assertions passed**, with the proof and verifier
hashes in the frozen-input table. I also independently recomputed
the six source byte counts, Git blob hashes, and SHA256 values
from fresh immutable-commit reads; all match.

The accepted new statements are the exact Gauss/contact inequalities,
the full canonical square, their closed-form extensions, and the
uncertainty bounds at the specified actual propagated source cut.
The full gauge-integrated Ward sign and all frozen score gates
remain outside this review's acceptance.
