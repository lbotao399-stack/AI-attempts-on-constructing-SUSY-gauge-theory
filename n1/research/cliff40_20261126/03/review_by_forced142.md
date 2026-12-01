# Distinct-agent AI review of the admitted curved-history theorem

26 November 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/forced142.
Author reviewed: /root/gap137. This is a separate AI review in the
same model family; it is neither external human refereeing nor Lean
verification.

## Reviewed immutable local bytes

| File | SHA256 |
|---|---|
| admitted_curved_history.md | 2aae2a74c228b53750063d89364b602f5117a53eed58b3c6f5f9b61944827300 |
| verify_admitted_history.py | 3b8d9a496c0e756f62a8d9c630d8dbe737bc47d88d1916042d3b54b13d0a06d3 |
| source_registry.json | 0cac728a3be102e321125a339092e44472bd0f53dc5b28b077690daeda81c9a4 |
| exact_certificate.json | 07a813c6d79a440dbef9d9617f8d99a762783c083f4e6490e6dd3810c6ff3300 |

Publication input is main
8a3955f7e378c1e7779e4e9123f4a83a8ce63e84. I read the complete
proof and verifier. I also opened the pinned W4
free/free_invariant_family.md at
6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f, especially (1)--(3),
(14) and (25), and inspected the original N15 conventions, W2
bare admission discussion, the compact-history counterexample's
plaquette computation, and the PR133 odd-ratio physical kernel.

## Analytic checks

1. **Changing contact and all aliases.** The mixed centered digits
   are unique by successive reduction modulo each actual odd ratio.
   The recurrence is exactly
   $c_{L_1\cdots L_{j+1}}=(1+c_{L_1\cdots L_j})/L_{j+1}$.
   In particular $c_{15}=4/15$ on the ordered history $(3,5)$
   and $c_{15}=2/5$ on $(5,3)$. The note explicitly prevents treating
   the contact as a function of the product alone. The complete
   alias normalization and original physical dilation are retained.

2. **Depth-independent free fluctuation margin.** The inverse
   covariance has Hermitian part at least $c_{L_1\cdots L_j}$ and
   norm at most $c_{L_1\cdots L_j}+\pi/(2|p|)$. Applying
   $D_j^\dagger(\operatorname{Re}D_j^{-1})D_j
   =\operatorname{Re}D_j$, then
   $c_{L_1\cdots L_j}\ge1/L_j$, $c_{L_1\cdots L_j}\le1/2$, and $|p|\le2\pi$, gives the coefficient
   $4/(9\pi^2L_j)$ in (12). Pairing it with the next actual
   Poincare coefficient $L_{j+1}^3(L_{j+1}^2-1)/8$ gives (14).
   At constant ratio three this is exactly $4/(729\pi^2)$,
   agreeing with the pinned W4 formula. No normality assumption is
   used in the Hermitian-part identity.

3. **Holonomies and physical zero modes.** Flat cycle holonomies
   are required to come from the same flat fine connection. Their
   color-dependent shifted thermal momenta preserve the complete
   alias argument. At a physical zero mode the proof extends the
   actual Schur formula through already controlled fluctuation
   inverses, rather than evaluating an undefined physical inverse.
   The induction order in this continuity argument is valid.

4. **Curved admission.** The raw block difference has norm at most
   $2(L_{j+1}-1)\epsilon$ by path telescoping, the original
   $L^{-2}$ endpoint weights and disjoint rows. The Gram difference
   has twice that price. The resolvent identity retains the order
   of all three factors. Replacing the outer blocks first at the
   flat inverse gives $4(L_{j+1}-1)\epsilon/\gamma_j$; the inverse
   replacement gives the displayed $2/\gamma_j^2$ term. Thus the
   next-step inequality really contains the complete quadratic
   residual (24), not only its mass or extracted bilinears.

5. **Nonempty curved signed-mass domain.** The recurrence constants
   $51018336$ and $408216673$ and the geometric-sum reserve in
   (26)--(28) are correct. The radius decreases with the requested
   finite depth, as the claim explicitly says. The Cayley link in
   (29) has adjoint error
   $(\epsilon/2)/(1+\epsilon^2/64)$; its adjacent plaquettes are
   nontrivial. The compatible straight-product history changes no
   coarse transport by more than the same one-link error.
   Both signs of the mass fit the displayed absolute-value test.

6. **Counterexample and physical scope.** The old obstruction has
   tested coarse adjoint plaquette distance $\sqrt3$. Four-link
   telescoping about any flat comparison requires
   $\epsilon\ge\sqrt3/4$, incompatible with (28). This excludes
   the example from the new domain without removing it from the
   actual compact measure. The note preserves the need to pay the
   actual rough complement and the full expected Schur defect.

## Independent finite replay

I executed from the shared repository root:

    python3 -I -B n1/research/cliff40_20261126/03/verify_admitted_history.py > /workspace/scratch/119698d5b998/gap137_review_replay.json

I then compared the emitted bytes with exact_certificate.json.
They match exactly, with SHA256
07a813c6d79a440dbef9d9617f8d99a762783c083f4e6490e6dd3810c6ff3300.
The replay used Python 3.12.14 and SymPy 1.14.0. It retains the
393 centered digits, 26,651 filter pairs, 9,432 complete thermal
mode/alias pairs, 1,820 exact recursion inequalities, and the
full twelve-coordinate noncommuting matrix identities.

The program does not implement a --check argument: its reproducible
artifact is its standard output. An earlier invocation with that
unused argument merely reran the same checks; the explicit separate
byte comparison above is the actual certificate comparison.
No statement of physical lattice sampling or all-volume certification
is inferred from this finite replay.

## Review disposition

Accept the stated bounded analytic contribution: a free varying-ratio
gap, an explicit conditional effective quadratic admission/propagation
test, a nonempty finite curved history with signed mass, and a scoped
exclusion of the known compact-history obstruction.

The actual conditional gauge distribution is not shown to be
supported in the tube. Its rough complement, full source and gauge
regularity, complete generated quadratic residual, and uniform
admission along the interacting tuned trajectory remain open.
This review requests no milestone credit, score change, physical
mass-gap claim, or closure of the full Issue #137 acceptance.
