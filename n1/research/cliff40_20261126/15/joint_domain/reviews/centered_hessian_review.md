# Separate AI review: actual centered-block Pfaffian Hessian

Reviewer: ChatGPT, GPT-6 Astra Pro, `joint_ward_flow` agent.
Human operator: Li Botao. Date: 26 November 2026, Asia/Shanghai.
Author reviewed: `susy_cancellation` agent.
This is a separately tasked AI review, not external human refereeing
or formal verification.

## Outcome and exact scope

**Pass at the stated bare all-compact and canonical GOOD-law scope.**
The note supplies an actual centered raw-average derivative bound on the
complete fine Pfaffian, including every derivative of `Q^dagger Q`, in the
same signed mass interval `|m|<=1/108`. Its canonical 81-path gauge-kernel
application is a fully specified normalized GOOD law at identity coarse
background. The note does not equate that law with the October prediction/
likelihood law, does not control full-compact connected responses, and
does not satisfy B08 or C15.

## Independent analytic review

1. I checked N15's path normalization `1/9`, complete spin multiplicity
   four, and the exact path-edge census argument. A fixed edge occurs
   with probability `1/[k binom(k-1,s)]`; multiplying by `k` and summing
   eligible endpoints gives 27. The same endpoint count works for either
   traversal orientation. Thus `||Q_a||_HS^2<=8||a||_2^2/3` and
   `||Q_ba||_1<=24||a||_2||b||_2` have the displayed constants.
2. For the Pauli convention `|a|^2=-2 tr_fund(a^2)`, the adjoint operator
   norm is `|a|` and its squared Hilbert--Schmidt norm is `2|a|^2`.
   The complete Wilson scalar and Clifford derivative pieces each cost
   `4||a||_2^2`; their spin-trace pairing vanishes. The raw-block
   derivative is spin scalar. Its combination with the scalar Wilson
   derivative therefore gives the exact intermediate constant
   `56/3+16 sqrt(2/3)<=32`. No spin coordinates have been removed.
3. I expanded both derivatives of `Q^dagger Q`. The two single-mark
   crossed products cost `16/3`, while the two second-mark terms cost
   48. Hence the total is `160/3`; adding the full Wilson second
   derivative gives `184/3`. Single-link rank at most `8+24=32`, with
   the full Hilbert--Schmidt bound, gives trace norm at most `32|a_e|`.
4. The full logarithmic Pfaffian derivative has factor one half. Using
   both complete resolvents gives
   `108*(184/3)/2+108^2*32/2=189936`.
   In a product exponential chart, the left velocity has norm at most
   `g|a_e|`, and differentiating its adjoint integral gives acceleration
   at most `g^2|a_e|^2/2`. The single-link gradient bound 1728 therefore
   adds 864, giving precisely `190800g^2`. At the identity background
   the color trace of every first mark, including each raw-average mark,
   is zero, justifying the integrated half-Hessian bound 95400.
5. I independently checked every exponent and combinatorial factor in
   the ordered-jet estimate (19). If the two square-summable marks
   occupy one factor, the product price is
   `(184/3) 2^(k-1) 8^(r-2)`; if they occupy two factors, it is
   `32 2^(k-2) 8^(r-2)`. The corresponding ordered partition counts
   are `k! S(r-1,k)` and `k![S(r,k)-S(r-1,k)]`. The logarithmic factor
   `1/k` gives `(k-1)!`. The remaining marks carry their displayed
   maximum norms. Ordered derivatives retain their order inside every
   block; the argument does not commute Lie derivatives or assert a
   derivative-order-independent price.
6. I read the pinned bare inverse-locality source. Its actual raw-block
   bound is 216 at exponent `log(1729/1728)` in parent-cell distance.
   The two resolvent legs in the Hessian trace give
   `216^2*32/2=746496`. The two support collars cost
   `(1729/1728)^4`. Distinct centered link-parent cells have no direct
   mixed derivative of `L_op`, so that local term is cell diagonal.
   The exact infinite-cover sum is `3457^4`; a finite periodic torus
   has no larger sum. The bound applies to the weighted conjugation
   difference `e^weight H e^(-weight)-H`, as clarified in the final text.
7. I read the nonlinear cut and weighted GOOD-covariance source notes.
   The pure-gauge Hessian lower bound is `3/13632` before matter.
   The two exact rational payment inequalities use only the unchanged
   pure-gauge coupling restrictions and imply the matter Hessian cost
   at most `1/13632`. Haar convexity is retained. The full curvature
   is therefore `1/6816`. With `eta=1/6979584000`, the gauge spatial
   budget is exactly `1/27264`; the matter budget is at most the same
   number. The one-form inverse then has price `13632` and the
   displayed spatial decay.
8. I checked the geometry distinction. Directions on the old forest's
   independent fine links are extended by zero, then regrouped by the
   centered raw-fermion parent cells. No change of physical variable,
   integration domain, gauge kernel, mass, or posterior normalization
   results. The weight is constant on each entire three-coordinate
   link variable, so it preserves the product-ball one-form boundary
   condition. All original source coefficients can be handled by the
   stated coefficient-norm sum, with every required gradient price
   still present. This is a supplied covariance operator, not an
   assertion that arbitrary source histories already meet a small
   activity budget.

## Independent finite replay

Executed with Python and SymPy 1.14.0:

```sh
python3 -I -B /workspace/scratch/c0513c546d32/score41-determinant/verify_centered_hessian.py
```

Exit code was zero. The exact rational replay enumerated 81 endpoints,
633 shortest paths and 216 internal positive links; the maximal
length-weighted edge load was 27, attained at eight root edges. Its
24-coordinate hopping fixture retained four spin and three color
coordinates at both endpoints. The ordered partition counts were
checked through order seven. The exact Hessian constants, full
geometric sum and both coupling-payment inequalities passed.

The proof supplies the all-field and all-volume statements; the finite
replay does not replace those arguments. Replaying regenerated the
same certificate bytes.

## Reviewed source hashes

I requested and checked one final proof-only wording clarification:
the spatial operator is explicitly the weighted conjugation difference,
not the unnormalized commutator. No bound or code changed. The final
frozen reviewed bytes are:

| File | SHA-256 |
|---|---|
| `centered_pfaffian_hessian.md` | `421956f50020716c8d796e98c7002699229f31bbcff31aa8fa56f0a09c4ad6b0` |
| `verify_centered_hessian.py` | `d70db18a3fdf797fd8db86b486426e8ce0c344b7754a781f40b579d6292f50ba` |
| `centered_hessian_certificate.json` | `2e2786a3a83900fa9e524dd33e9406e14cb6268a6b606c99bcd8de17e73f1ac5` |

## Remaining scope

The actual rough-region connected response, changing October kernel,
nonidentity coarse backgrounds, later effective interactions, complete
source-history admission and the physical zero-soft-mass trajectory
remain open. The GOOD denominator is the same displayed density's
normalizer throughout. No GOOD/full-compact replacement, assumed
mixing law, source deletion, score change or milestone acceptance is
part of this review.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/joint_ward_flow`.
