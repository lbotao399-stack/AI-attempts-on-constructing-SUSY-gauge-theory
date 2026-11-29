# Independent review of the nine-family determinant test

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`; human operator: Li Botao.
Author reviewed: `/root/signed_acceptance`.
Input: PR #230, `24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

**Decision:** the displayed sufficient certificate and its conditional
scope are correct. It has not been supplied with the physical numerical
or analytic inputs needed to exclude a determinant zero. No completion
credit is justified. This is a distinct internal AI review.

## Analytic checks

1. I expanded the two inherited inverse identities directly from
   `P=(partial_0^c hat c_1) hat tau_1-(partial_0^c hat c_2) hat tau_2`
   and `hat_delta=hat c_1 hat tau_2-hat c_2 hat tau_1`. Both cross terms
   cancel with the stated signs. The strict Wronskian is an inherited
   physical theorem and is not established by these algebraic checks.
   At `P=0`, squaring and adding the inverse identities yields exactly
   equation (11). Its denominator cannot vanish when the Wronskian is
   strictly positive.
2. For any real linear combination of the two complete electric
   sources, normalized-Haar Cauchy--Schwarz proves equation (7). Thus
   its matrix inequality uses the full source-weighted squared
   remainder. The same-gauge fermion copies in this auxiliary square
   are distinct from the two independent physical gauge histories
   used to form the numerator and determinant. The note preserves
   that distinction.
3. I expanded the determinant of the error matrix minus the finite
   center outer product. The fourth-degree center term cancels;
   the mixed contribution has the displayed positive coefficient
   inside that determinant, hence the negative mixed term on the
   right side of (10c). Negative diagonal entries and a negative
   determinant are precisely the three possible strict failures of
   positive semidefiniteness of a real symmetric two-by-two matrix.
   The argument includes zero and rank-one error matrices and uses
   no inverse. It excludes the origin allowed by the error inequality;
   it does not claim that a compatible origin is an actual physical
   zero.
4. Taking the trace of the complete error inequality and applying
   the vector triangle inequality gives the final bracket in (12).
   Substitution into the exact identity at `P=0` gives its determinant
   margin. A strict positive bracket and enclosures of the other
   actual factors are still missing. The test is only required on a
   certified possible numerator-zero set. No new all-mass sign,
   simple-root, uniqueness or exact-root obligation is introduced.
5. I independently checked the sign of the finite-character Ward
   residual by expanding the integral of `Q_xi(w_J exp(-S_f) O)`.
   Moving the fermion-action derivative to the left gives precisely
   `Q_xi w_J+w_J Q_xi(S_W/g_N^2)` and the original `Q_xi O` contact
   on the right. The complete finite-character boundary follows from
   the inherited character derivative identity. It cannot be deleted
   from finite signed centers. The mass insertions and actual-current
   normalization derivatives are retained.

Nine is the number of specified full weighted families, not the cost
of evaluating them. The full original sources appear in every family;
no clover corner, spinor, source polynomial or Pfaffian chart is omitted.
The determinant test is separate from the sixty-three-family complete
paired error Gram. It is not asserted to be uniformly sharper.

## Execution and source pin

I read the proof and verifier, checked all six input-copy blob identities
against a fresh nontruncated recursive tree of the pinned input, and ran

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_joint_remainder_20261129/signed/verify_electric_response_zero_exclusion.py
```

Both declared algebraic method groups passed. This replay adds zero
primary check groups. The source/hash checks are provenance checks,
not physical calculations. In particular the program reports zero
physical signed centers and zero physical weighted families evaluated.

The exact auxiliary positive/negative mixed-entry tests give determinants
`16/125` and `-176/125`, respectively, while keeping the same finite
center and diagonal errors. This verifies that the sign of the mixed
entry is used by the criterion; those numbers are not Wilson amplitudes.
The rank-one, zero-error and strict-versus-equality cases also pass.

The adjacent binding receipt identifies the exact reviewed proof,
program, certificate and input manifest. Neither the ledger nor direct
Ward files were modified. Reviewed score remains `1011/25 = 40.44`.
