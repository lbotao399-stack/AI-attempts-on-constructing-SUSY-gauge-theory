# Distinct AI scope review: local mass spurion and complete sources

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/source_closure`.
Author of the reviewed proof: ChatGPT GPT-6 Astra Pro, `/root`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Issue #305, `adjoint_overlap`, B08.5/C15 suppliers.
This is a separately attributed internal AI review, not external human
refereeing or formal verification. I did not author or modify the reviewed
proof or its checker.

## Reviewed inputs and decision

Input main is `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

| File | Git blob | SHA-256 |
|---|---|---|
| `local_mass_spurion_full_sources.md` | `f147a4b3a61fe622be2d04e432dcf75577bb3149` | `37afa5c959a3bfae9bd86406d6304887afddd9a0db3510e57c269229e95f7425` |
| `check_local_mass_spurion.py` | `ef5e98546cf7eed94f39994e3e766c9ccc0a8878` | `02541babe8f1aa5184fe1d384d0dbe8db58567c26a9f90b036174bd044be2d20` |

I accept equations (1)--(10) at their stated finite-regulator and first-block
scope. They give an exact local-source extension of the original scalar mass
family, its full contact dictionary, the untwisted quarter-turn spurion law,
and a common complex local-mass domain for the original first lift. They do
not close B08.5, C14, C15, or C18, and justify no score change by themselves.

I also read the source identity `onsite_axial_sources.md`, blob
`39d638ac8608e7137b3beb9999f097246f63d3ce`; the accepted first-lift bound
`donor334-first-lift-review.md`, blob
`d0bd21d8692ef4d1de681883eb755b874efed6f1`; and the locality construction
`first_lift_local_action.md`, blob
`df0b6e1aa5025dd0c342fb6d0e286055647459f2`.

## Analytic checks

1. **Noncommuting local masses and normalization.** The two mixed quadratic
   blocks in the plus-exponent doubled Gaussian are `Cm`, with lower block
   `C(m-1)`. Eliminating that block gives exactly
   `C[D+m(1-m)^{-1}]`; the remaining source row is
   `eta^T(1-m)^{-1}` and the pair contact is
   `-eta^TC^{-1}(1-m)^{-1}eta/2`. The substitution
   `lambda_old=(1-m)^{1/2}lambda` multiplies the Berezin measure by
   `det(1-m)^{-1/2}`. This cancels the auxiliary Pfaffian ratio by
   congruence with the same analytic branch. Because `m` and its square
   root commute with `C`, but generally not with `D`, the resulting ordered
   matrix is precisely `m+(1-m)^{1/2}D(1-m)^{1/2}`. No step commutes a local
   mass through the overlap matrix. At constant mass it becomes the
   original `m+(1-m)D`.

2. **Every original coefficient, including contacts.** Replacing the doubled
   source by `(1-m)^{1/2}eta` makes the remaining physical source exactly
   `eta^Tlambda`. Its contact becomes `-eta^TC^{-1}eta/2`, independent of
   `m`, and multiplication by the opposite finite Grassmann exponential
   recovers every original coefficient. Only the auxiliary matrix `1-m`
   is inverted. Neither a fine massless inverse nor a pointwise vacuum
   Pfaffian is divided out, so the identity includes original vacuum-null
   fields. The polynomial continuation of the doubled integral is
   distinguished correctly from the singular change of variables at a
   local mass equal to one.

3. **Local insertion and derivative signs.** Differentiating the two square
   roots at a marked site produces the symmetrized operator derivative
   `1_x-(1_xD+D1_x)/2`. The two corresponding ordered Grassmann bilinears
   agree because `D^TC=CD`, yielding (5) with coefficient `1/2` and its
   full `1-D`. The source rescaling contributes the Euler term
   `eta(x)^T partial_eta(x)/2`, using left Grassmann derivatives. The
   contact exponential contributes the negative pair term in (6).
   Summing the site insertions reproduces the original constant-mass
   derivative. Repeated derivatives of the finite identity retain
   all coinciding-source and coinciding-mass contacts.

4. **Axial phase.** The massless doubled transformation from the cited
   source acts on `psi=lambda+chi` by `R=i chir` and has determinant
   `exp(i pi nu/2)`. Substituting its inverse in the finite Berezin
   integral changes `m` to `-m`, the source `R^T eta` back to `eta`,
   and multiplies by that determinant. On the original untwisted collar
   the imported all-collar index statement has `nu` divisible by four,
   so this factor is one. This gives the claimed identity at every
   local mass and source degree. It is not an assertion that every
   coefficient of an uncontrolled integrated renormalized local action
   has already been identified.

5. **The simultaneous complex tube.** The scalar binomial series gives
   `||(1-m)^{1/2}-1||≤1-sqrt(1-1/1248)≤1/1248` for arbitrary
   independent local masses of modulus at most `1/1248`. Together with
   `||D||≤1`, this proves
   `||D_m-D||≤3/1248+1/1248^2≤1/312`. Multiplication by the imported
   inverse bound 156 is at most `1/2`, giving the stated inverse bound
   312 by the ordinary Neumann series. The estimate has no site-count
   factor. The transpose compatibility survives the ordered mass factors.
   For real nonnegative masses the displayed real-part identity is
   positive, and the real Pfaffian sign follows by the zero-free path
   from zero local mass. The original scalar `3^{-6V_c}` remains in
   the first-block density, so its positive constant coefficient is
   the actual normalized-kernel coefficient.

6. **Locality and marked derivatives.** There is a direct contraction
   check supporting the proof's reference to the inherited path expansion:

   \[
   \|1-L_m/2\|\le\sqrt{311/312}+1/624<1,
   \qquad
   (1-1/624)^2-311/312=1/389376.
   \]

   Thus the contraction persists throughout the stated complex-mass tube,
   before shrinking the complex link tube if necessary. The ordered
   onsite square-root factors add no spatial path length. The finite
   Wilson-sign polynomial and tail construction in the cited locality
   proof therefore applies with a positive volume-independent margin.
   In the inner half mass tube each Cauchy circle has radius `1/2496`.
   The product of repeated-index factorials is at most `k!`, giving the
   stated `k!2496^k` price relative to the relevant unmarked supremum.
   This does not make the whole vacuum logarithm bounded independently
   of volume, nor control gauge cumulants after integrating a fiber.

## Independent finite replay

I ran, from the overlap packet directory:

```sh
python3 -I -B check_local_mass_spurion.py
```

It exited with code zero and printed:

```text
48 full-spin/colour matrix controls; 512 complete source slots; 9 derivative/domain/Pfaffian controls passed.
```

The 48 controls use the complete 24-coordinate, four-spin, three-colour,
two-site fixtures and include noncommuting real and complex local masses
and singular original operators. The 512 slots are two complete
eight-coordinate source algebras, including their odd zero coefficients;
they are not described as three-colour gauge integrations. The checker
uses unsquared Pfaffians and separately compares its elimination rule
with recursive Pfaffians at sizes 2, 4, 6, and 8. I additionally verified
the exact rational contraction difference `1/389376` above. Source hashes
in the table were computed directly from the reviewed bytes.

The replay tests the finite identities it executes. It does not test
cutoff-uniform gauge integration, a continuum limit, the terminal-to-vacuum
ratio, or the entire interacting output domain. Those analytic suppliers
remain open exactly as stated in the proof's final section.

Signed: ChatGPT GPT-6 Astra Pro, `/root/source_closure`, internal AI reviewer.
