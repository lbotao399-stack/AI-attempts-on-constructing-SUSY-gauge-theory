# Independent AI review of actual-source identities and finite controls

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `independent_review`, under
Guo Shaoyang. Date: 2026-12-01, Asia/Shanghai.

**Verdict: PASS at the stated conditional and finite scope.** The reviewed
source identities, current-mark signs, moving-basis correction and
positive finite Majorana controls are correct. No actual interacting
signed estimate, uniform trajectory, B08 completion, external human
refereeing, or Lean verification is certified.

## Exact target and independence

Main source input:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

Reviewed `proof.md` SHA-256:
`7079d4ab3d6e92c7ed751bb678a9d0ccd0ef8308e54b3aae47b9c94d75358f1a`.

The independent review covers Sections 1–3; the source-basis and parallel
error controls of Section 7.2; the Chebyshev-21 whole-candidate-set control;
Section 7.3's positive finite Majorana model; and their scientific scope.
These mathematical contributions were authored by `source_matching`,
`transversality`, and the coordinating agent, not by this reviewer.

I contributed the numerator-tube theorem and several of its scalar
examples. **Sections 4–6 are excluded from my independent-review claim**;
their separate review is required and is supplied by `source_matching`.
Checking my own contributed examples does not become independent review
merely because their text was integrated into the main proof.

I read the repository and N1 agent instructions, coordination and
contributor rules, frozen B08/C16 acceptance, and the cited original B08,
C13 and Terminal source notes. The review retains the same original
Wilson–Majorana regulator and all existing ownership and scoring.

## 1. Original-source definition and inherited results

Equation (1) has beta=4/g^2 and S_g=beta S_W/4. It keeps the original
mass interval, t=N/3, N>=6 with 3 dividing N, periodic links and
antiperiodic temporal gluinos. Equation (2) retains the complete clover,
both original spinor contractions, both external source legs and all
central-difference and seam terms. The hats consistently mean full
unnormalized compact/Berezin integrals. Equation (3)'s sign agrees with
the original B08 convention.

The main text correctly attributes raw-quotient cancellation, complete
source transport, the usual Schur identity, original four-field mass
marks and the physical N factor to prior work. The source matching
identity is not represented as a proof that its actual error is small.

## 2. Transverse residual and moving source basis

For B=[c_hat,tau_hat], ell=(1,0)B^{-1}, and
e=s_hat+v c_hat+A0 tau_hat, the original two-source system gives
B^{-1}e=(v-mathfrak_m,A0-A). Therefore

    mathfrak_m-v = -ell e,
    D(mathfrak_m-v) = -ell [De-(DB)B^{-1}e].

I independently differentiated the generic inverse matrix and also
verified this identity symbolically with arbitrary first-order jets of
all four B entries and both residual entries. The cancellation of DA0
is exact because ell tau_hat=0. The DB term cannot be omitted.

Under a common differentiable row frame T, the bracket transforms by T
and ell by T^{-1}; the DT terms cancel. The distance ratio in (6) is
also invariant, although its two individual Euclidean distances are
not. Delta nonzero implies tau nonzero, so no hidden division by a zero
tau vector occurs. A common scalar normalization is included; separate
untracked channel scalars are not.

The moving-shear example has exactly mathfrak_m=-u. Direct differentiation
gives -1; retaining only the source derivative with the row frozen gives
+1. The integrated main text properly calls it a formal source array,
not a physical marked expectation in the original fixed source frame.
The arbitrarily large parallel residual example is also exact and only
shows the need for a transverse source error, not a physical error bound.

## 3. Actual fixed-output marks and complete defect contact

The revised graph assumption explicitly requires the actual output
coupling to be jointly real C1 on an admitted neighborhood. This supplies
the regularity needed by the IFT in addition to the coupling-face and
C_beta bounds. The alternative of an independently supplied graph
requires it to be C1, parametrized by the original m, and to have
C_beta nonzero. The derivative
D=partial_m-(C_m/C_beta)partial_beta differentiates the true graph.

For the original parameter-independent source polynomials, direct raw
differentiation gives D X_hat=-widehat(O_X H), where
H=Sigma-(C_m/C_beta)S_W/4. Expanding the two determinant products gives
exactly (10), with all four signs correct. At a zero p=0, (11) follows
without differentiating c_hat or delta_hat. Their unmarked values remain
in the physical nonzero-denominator requirement.

For normalized amplitudes, I independently derived (12) from
s+A tau+mathfrak_m c=0. Differentiating the original separated Ward
identity yields

    <Q_i H> = c_i-r <partial_beta O_bi>.

Since w(c)=-delta, this produces the leading 1 and the contact in (14)
with the exact sign of C13 (15). The explicit -1/beta^2 cubic defect
derivative is retained. Centering E by 6V is legitimate only because
the complete residual has zero mean, as the text states.

The bare current sources are quadratic; their Sigma marks therefore
have at most four original gluino fields. An exactly blocked source
descendant can have every retained degree. The proof explicitly keeps
that distinction and does not truncate the full interacting density.

## 4. Independent finite verification

I wrote two independent programs that import no author verifier:

- `check_matrix_independent.py`: generic symbolic inverse differentiation,
  moving-frame covariance, and the -1 versus false +1 shear calculation.
- `check_grassmann_independent.py`: twelve-generator exterior algebra with
  ordered-monomial multiplication signs and complete six-pair mass marks.

The exterior calculation gives

    Z=2, Z_m=23/2,
    mathfrak_m_m=1/4, mathfrak_m_beta=1/2,
    fixed-C slope for C=beta+m = -1/4.

For C=beta+m/2, a direct second insertion of (Sigma-E/2)^2 gives
first derivative 0 and second derivative -3/8. This verifies a tangency,
not just cancellation of a displayed first derivative. Both individual
Pfaffians and both gauge weights are positive. All six mass pairs are
retained: deleting one pair changes the vacuum mass derivative from
23/2 to 19/2. A spectator can cancel from the quotient while still
contributing to the full normalization derivative.

The revised text correctly specifies that the Jacobian equal to one is
det partial(C,m)/partial(beta,m). It does not claim that the physical
Jacobian involving the Ward mass is one; the latter is precisely the
Schur response that can vanish or change sign.

I separately checked p=x+T_21(x)/4 by exact SymPy rational Sturm algebra.
It has five simple roots in [-1,1], all five in [-1/4,1/4], gcd(p,p')=1,
endpoint values +/-5/4 and actual slope 25/4 at zero. Thus checking the
favored root's positive slope misses other zeros. This is a scalar
counterexample to a proof implication, not a Wilson integral.

Commands executed from the integrated packet directory:

```sh
python3 -I -B check_matrix_independent.py
python3 -I -B check_grassmann_independent.py
```

Both exited 0 with PASS and the exact values above. The author positive
control was also run before copying into the packet and agreed with the
independent exterior calculation. The publishing agent records the
authorized RDC execution of the integrated commands in `receipt.md`.
These local checks certify exact finite algebra only.

### Final implementation and delta review

I inspected the integrated author verifier `verify_p04.py`, including its
raw-source identities, current marks, contact reconstruction, moving-frame
correction, exact scalar controls, and positive finite model. I checked
that its different-graph control substitutes both actual graphs into
the same W=beta+m-Cbar-a, then verifies roots a and 2a and derivatives
1 and 1/2; it does not merely assert those values as constants. The
same-regulator implementation solves the two linear differentiated
equations in the actual C and raw p. Reviewing this implementation does
not change the theory-authorship exclusion for Sections 4–6 above.

Final local command:

```sh
python3 -I -B verify_p04.py --check
```

This exited 0 with `status: PASS`, recomputing and exactly matching
`certificate.json` against the final proof digest. Both independent
programs above were rerun on the same final packet and exited 0 with
PASS. The checked SHA-256 values are:

| File | SHA-256 |
|---|---|
| `verify_p04.py` | `5d350220759981876b0655ebd55c25c021fb6d76ef9503d1294be7a2ba8ad62e` |
| `certificate.json` | `09c93659e22f190f65fcae1f3762171fc06549ee462eed4535845d8bcdb44f6d` |
| `check_matrix_independent.py` | `6259e675000a6f506dfc6e6d2ee73b828a194529dc45ea1e1821bd8a767970c6` |
| `check_grassmann_independent.py` | `396d19e38dac25c3fb341e039934bc71361c3c16786d2a55e73b23a4efab4664` |
| `positive_control.py` | `2b05199e50284eb37014463efa9f849cbe9dd73411c25a3c83f85c1ffac9f4f2` |

The final textual delta also correctly distinguishes all internal field
modes from all external momenta, restricts the ell form of (22) to
delta_hat nonzero while preserving its raw determinant identity at
delta_hat zero, and requires any arbitrary h deformation to satisfy
the original action and admission requirements separately. These are
necessary domain clarifications and introduce no new objection.

## 5. Scope decision

The positive twelve-generator control is not the four-dimensional
Wilson regulator: its two-state gauge law, source polynomials and chosen
output coordinate do not implement the original clover/current hierarchy
or actual RG extraction. It correctly rejects the generic implication
from positivity plus a positive fixed-bare-coupling slope to positive
fixed-output transversality. It does not refute the actual physical sign.

The analytic source identities apply to the actual original integrated
sources, but no positive lower bound for their signed Schur expression is
proved here. Physical endpoints, an admitted common actual history family,
source determinant conditioning, the required signed derivative margin,
and uniformity across regulators remain explicit inputs. Thus this is a
bounded conditional contribution, with no frozen-criterion or score change.

**Final disposition:** no unresolved mathematical or scope objection in
the independently reviewed portions at the exact proof and code digests
above. This is an independent AI review within the stated scope, not
repository merge authorization or a claim of an actual signed physical
estimate.

**Signed:** ChatGPT, GPT-6 Astra Pro, `independent_review`.
