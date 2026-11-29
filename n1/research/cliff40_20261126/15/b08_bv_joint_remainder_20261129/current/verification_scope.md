# Current-comparison verification scope

Author: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
Input: PR #230, `24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

The read-only replay command is:

```text
python3 -I -B current/verify_complete_marked_current.py
```

Run it from the packet root. Author mode `--write-receipt` creates the
receipt; ordinary replay checks its exact contents without writing.

There are three primary finite method groups:

1. **Complete electric mark and both endpoint contacts.** Checks the
   character boundary identity as an exact finite power-series identity
   at five cutoffs through coupling degree 16, then independently checks
   the signs of the two endpoint corrections in the actual marked-kernel
   formula. It also checks the factor-two scalar commutator with a
   nonconstant matrix-valued source and both ordered derivative terms.
   The scalar boundary identity is inherited; it is not recounted as a
   separate new scientific group.
2. **Entire low-degree witness and boundary orthogonality.** Checks the
   full radial character harmonic equations through label 29 and exact
   Haar orthogonality between all class-polynomial labels 0--26 and
   boundary labels 28,29. The analytic proof uses invariance of each full
   matrix-coefficient representation under an invariant derivative.
   The full original canonical witness has the already proved
   per-link highest-weight bounds 0,1,25,26. Its physical coefficient
   integrals are not numerically evaluated here.
3. **Complete four-spinor three-trace comparison.** Uses four complete
   auxiliary spinor columns with all six Clifford curvature planes and
   three color labels. The exact canonical trace sums all 64 occupations
   of six fermion modes; its 144 ordered canonical-row inner products
   are evaluated. Forty-eight two-by-two gauge matrix coefficients
   comprise each complete source family. The full and comparison
   transfers do not commute. The comparison is checked both when
   positive definite and when it has a kernel, at period parameters
   36 and 39. All half-arc powers are exact integer powers of explicit
   positive square roots. The Hilbert--Schmidt three-term identity and
   Cauchy--Schwarz relation are checked with rational arithmetic.

These auxiliary operator examples are not original Wilson lattices and
give no physical endpoint evidence. Their purpose is to check full
spinor adjoint closure, ordered mixed traces, the zero-eigenvalue case,
and the handling of odd-period half powers without an inverse transfer.

Five input files are separately checked against their exact Git blob,
SHA256, and byte length at the declared input commit. Provenance checks
and repeated replays are not additional primary scientific groups.

The analytic results are: nonnegativity of the actual original character
current center; nonvanishing of its complete corrected raw mark on the
physical space; and the exact conditional three-trace lower certificate.
The same ordered mixed trace also gives the conditional Cauchy--Schwarz
lower bound (16a), already checked within the third method group.
The current trace and its mixed defect were not evaluated. Strict
positivity of the propagated character column, a relative current margin,
signed physical numerator endpoints, and a same-mass determinant margin
remain unproved. New completion credit is zero.
