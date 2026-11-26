# Independent review: complete bare-block mass recentering

26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked `/root/scope_audit`.
Author reviewed: `/root/joint_ward_flow`, same model family.
This is internal AI review, not external human refereeing, Lean verification,
or acceptance of B08/C15.

## Decision

**PASS for the stated complete bare-block theorem.**

The all-compact quadratic lower bound, exact normalized-kernel recentering,
identical bare-body conditional gauge law, full source identity, and
complete Gaussian row/differential prices are valid on
`|m| <= 1/108`. The argument does not assume that the path-averaged
`Q` is a coisometry. It does not identify its extracted scalar with
the physical Ward mass or assert closure of the non-Gaussian output.

## Mathematical and source audit

The reviewer independently retrieved N15 at
`17afe8b9a789252b287ff4faab11af546ad16052`, Git blob
`e1a695158d0d8dc34b9537e7fa439afc77c68f79`.
Its Q3 has exactly `A_L=1` and `B_3=27`, so it supplies the
strong inequality
`I-Q^dagger Q <= 54 W`, not merely a lower spectral gap.
Q2 supplies `||Q|| <= 1`; Q4/Q5 supply the lifted inverse and
oriented Pfaffian hypotheses. All original spin, color, seam and path
data remain.

The norm source was independently retrieved from current main, Git blob
`e76e609360bb4f870dbfb05d60d320cd97fd4436`.
Only its abstract complete exterior norm and Gaussian bound, equations
(1)–(3), are needed here. Its later coisometric reference-fiber construction
is not imported into the N15 path-average problem. The exact source
completion can be checked directly from charge compatibility and
invertibility of the unchanged lifted matrix; it does not need
`Q Q^dagger = I`.

The following checks were made directly:

1. At negative mass the residual Hermitian part obeys
   `W + m(I-Q^dagger Q) >= (1+54m) W >= W/2`.
   At nonnegative mass it is at least `W`. The entire interval
   keeps the lifted gap at least `1/108`.

2. Substitution of
   `Re<chi,Qpsi> = m||psi||^2 + <psi,Wpsi> + ||Qpsi||^2`
   verifies the exact completed square in equation (7), for the
   actual nonnormal lifted matrix. It proves
   `Re D' >= [3m/(1+m)] I` without dropping the nonnegative
   kinetic remainder.

3. The auxiliary precision `3/(1+m)` and mean
   `(1+m)Q lambda/sqrt(3)` preserve the original mixed block.
   Their fine contribution combines with the residual action to give
   the identical `L_op`. The scalar product
   `(1+m)^(-6V_c) [3/(1+m)]^(-6V_c) = 3^(-6V_c)`
   is exact. The extracted coarse mass restores the original
   coarse quadratic coefficient.

4. The fine Pfaffian, transported original source rows, mixed
   retained/source block and original-source contact remain identical.
   The identity remains true for a full interaction exponential, but the
   proof correctly limits its unconditional analytic bounds to bare input.

5. Recentring multiplies the bare scalar body before the displayed
   prefactor by the field-independent scalar `(1+m)^(6V_c)`.
   This cancels exactly in its normalized conditional gauge law at the
   same mass. Positivity is used only for this bare lifted-body law.
   It is not transferred to the fully integrated physical Pfaffian or
   a general signed effective measure.

6. The retained `chi chi` coefficient of the full negative logarithm
   at zero external sources is exactly the posterior average of
   `D'`. Thus its operator lower bound survives the positive-body
   average. The final text explicitly retains the mixed `chi eta`
   and `eta eta` contact terms and all higher degrees in the same
   logarithm.

7. The kernel row price is at most
   `653/(216 sqrt(3)) < 7/4`. The exact squared margin
   `2243/139968` is positive. The fixed radius-two reserve is
   `1/4`, which gives the complete fermionic differential price
   four. The wedge-decomposition proof applies also when the marked
   coefficient contains fine, noise and source degrees, because its full
   polynomial/spinor tensor norm is paid before the complete Gaussian
   contraction.

8. The scalar logarithm has per-site price below `6/107`; the
   local coarse mass quadratic has radius-two price at most `72/107`.
   The text does not convert these into an absolute volume-independent
   bound for the multiplying exponential.

9. All scalar and kernel mass derivatives cancel to the original
   insertion `-lambda^T C_f lambda/2`. Every occurrence of
   `Q(U)` in the two opposite fine terms is varied in the full
   Ward calculation. The cancellation is an algebraic reorganization
   of the original defect, not a claim that the Wilson defect vanishes.

## Novelty and limitations

N15 already supplies the bare gap and free zero-momentum mass formula.
The prior recentering note supplies a scalar `m I` reference shift
and its opposite quadratic price. Neither gives this all-compact Schur
lower bound or this mass-dependent normalized-kernel identity with the
same fine fluctuation matrix and bare conditional law.

The new result supplies a real stability statement for the actual bare
output. It does not automatically give the same Dirichlet-form comparison
for a later nonlocal effective operator. An operator lower bound alone
does not supply the sign of every finite local mass-extraction coefficient.
It also does not supply both physical Ward endpoint signs, a mass-response
slope, conditional mixing, or complete generated-interaction bounds.

At the endpoint `m=-1/108`, the extracted scalar is `-3/107`,
outside the incoming interval. The draft explicitly records this growth
and therefore does not assert repeated admission or a tuned trajectory.

## Independent frozen replay

After independently checking the author's three SHA-256 pins, the reviewer
copied the frozen proof, executable and certificate into a separate audit
directory and ran:

```sh
python3 -I -B verify_complete_mass_recentering.py
```

Exit status: **0**. The independently regenerated certificate is
**byte-identical** to the frozen author certificate.

The exact auxiliary fixture retains four spin and three color coordinates,
36 fine generators, 24 retained generators and all 36 original source
generators. Its complete retained/source skew matrix is 60 by 60. Three
masses were checked: `-1/108`, zero and `1/108`.
It verifies nonnormal lifted matrices, non-Hermitian coarse operators,
the full square identity, the original normalized Pfaffian by exact skew
elimination, complete bordered source equality, scalar normalization and
all four mixed `Q^dagger Q` derivative terms.

The controls reject deleting the fine compensation, the scalar mass
derivative, the crossed averaging-map derivatives, or the changed kernel
precision. The fixture is explicitly auxiliary and supplies no physical
gauge integral or uniformity theorem. The actual all-compact proof is the
analytic argument audited above.

## Frozen reviewed bytes

| File | SHA-256 |
|---|---|
| `complete_mass_recentering.md` | `2edd2dc9cc175d04d76d7a5963eb8f3570935b39d43730170349aefe034f3f80` |
| `verify_complete_mass_recentering.py` | `136ff87a9bd63ce5e33b3da5b4996eb60f7c3573342272519266031ff970d9c4` |
| `complete_mass_recentering_certificate.json` | `c284423a35e0c90145ac5594945f0bd2ddd8265d5de1e8a250d46de920e92cfd` |

No full milestone acceptance or additional canonical point follows.
The Wilson assessment remains **40/100**.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/scope_audit`.

