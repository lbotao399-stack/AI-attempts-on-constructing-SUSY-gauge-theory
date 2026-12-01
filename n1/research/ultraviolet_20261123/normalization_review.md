# Independent review of the dyadic Majorana normalization result

Reviewer: `ym_mechanism`, 2026-11-23.

Reviewed draft:
[dyadic_majorana_normalization.md](dyadic_majorana_normalization.md).

Reviewed prerequisite: the submitted `wilson_majorana_reflection.md`, its exact crossing certificate, and the earlier independent reflection review. No repository files were edited during this review.

## Verdict

**No blocking gap found** in the proof for `0 <= kappa < 1/6` on dyadic open time slabs. The doubling inequality and strict lower bound are valid with the stated character expansion, temporal boundary prescription, one-adjoint-Majorana content, and even-slab Berezin orientation.

The proposed separate endpoint extension at `kappa=1/6` is also sound. Its proof is given below; it does not preserve the displayed positive quantitative bound with factor `1-6 kappa`.

## 1. Reflection and Grassmann signs

The prerequisite uses the antilinear order-reversing reflection `Theta chi = -C gamma_0 chi_reflected`. Its crossing identity is the correct one for the exponent `-chi^T C D chi/2`.

For parity-homogeneous half-polynomials `P,Q`, the two signs from moving opposite-half odd factors past one another and reversing the order under reflection cancel:

`(Theta(P) P)(Theta(Q) Q) = Theta(QP) (QP)`.

Every linear crossing factor has square zero. Its exponential factors as the product of `1+Theta(F_a)F_a`; every finite subset therefore gives a reflected square with nonnegative scalar coefficient for nonnegative hopping parameter.

A half-slab has `12 L V_s` generators. Full reversal has sign

`(-1)^[(12 L V_s)(12 L V_s-1)/2] = +1`.

The reflection matrix has determinant one in each spin block. The top-coefficient functional consequently maps `Theta(B)B` to the squared modulus of the complete half integral. In particular, a possibly negative canonical half-slab normalization does not introduce a sign in the doubled slab.

The explicit spin basis has `Pf(C)=-1`. With its spin-color ordering, a canonical one-time-slice Pfaffian has zero-hopping sign `(-1)^(V_s)`. The draft correctly keeps `|Z_1|` and `|Z_L|^2`. An assertion `Z_1>0` in that convention would be wrong for odd `V_s`; the draft makes no such assertion.

## 2. Gauge fixing and boundary dependence

For fixed temporal links on each open chain, recursively transforming the site variables sets all temporal links to the identity. Every spatial link undergoes independent left and right multiplication by fixed group matrices, preserving its Haar measure. Each adjoint Grassmann site change has determinant one. The removed normalized Haar integrals are exactly one.

No closed temporal holonomy survives, and there is no residual constraint between the spatial variables of the two halves. The half action includes precisely the internal open-slab hoppings and plaquettes. This identifies the half integral with the standalone open `L`-slice partition function, in modulus regardless of half orientation.

The step must not be transferred without proof to periodic time, prescribed temporal boundary data, or a supertrace. The note correctly retains open time.

## 3. Seam counting and the lower-bound term

There is one crossing temporal-spatial plaquette for each positive spatial bond on the boundary slice, hence exactly `3 V_s` crossing gauge factors. The trivial character is one-dimensional, so its coefficient is exactly `a_0=integral W`; no dimension factor accompanies it.

All other terms in the character expansion have nonnegative coefficients and decompose into paired representation matrix coefficients. Multiplication by the half density and the fermionic crossing factors leaves a sum of reflected squares.

The valid inequality occurs after integration. It retains the all-trivial-representation term and the empty subset of fermionic crossing factors. This gives exactly

`Z_(2L) >= a_0^(3 V_s) |Z_L|^2`.

This is not a pointwise ordering of Grassmann integrands or Pfaffians. Absolute uniform convergence of the character expansion, boundedness of all half-density coefficients on compact gauge space, and finite Grassmann dimension justify termwise integration.

## 4. The one-slice base and iteration

On one slice, spatial covariant shifts are unitary. Therefore

`Re D_3 >= (1-6 kappa) I`.

For `kappa<1/6`, every singular value is at least `1-6 kappa`. Gamma-five Hermiticity gives a real determinant; continuation in hopping from zero, which encounters no singular matrix, makes the determinant strictly positive. Since `det C=1`, the Pfaffian square equals this positive determinant, and the Pfaffian retains its common zero-hopping sign for every background.

There are `12 V_s` singular values. Thus

`|Pf(C D_3)| >= (1-6 kappa)^(6 V_s)`.

The common sign justifies moving the modulus outside the gauge integral, giving the claimed one-slice lower bound. Positivity of the pure-gauge one-slice integral follows from positivity of `W` near the identity.

The recurrence exponent is correct:

`1+2+...+2^(j-1)=2^j-1`.

Consequently the final bound has gauge-seam exponent `3 V_s(N_t-1)` and fermionic exponent `6 V_s N_t`. Strictness is established for dyadic lengths `N_t=2^j`, `j>=1`; a claim for every temporal length would require further work.

## 5. Independently confirmed endpoint extension

At `kappa=1/6`,

`Re D_3 = (1/6) sum_i (2I-T_i-T_i^dagger)`.

Its quadratic form is `(1/6) sum_i ||(I-T_i) psi||^2`. A zero mode must be parallel under every spatial covariant shift.

Let the finite spatial periods be `N_1,N_2,N_3`. Choose constant links

`U_1=exp(i epsilon sigma_1)`, `U_2=exp(i epsilon sigma_2)`, `U_3=I`,

with `0<epsilon<pi/max(N_1,N_2)` and epsilon small enough that every plaquette lies in the neighborhood where `W>0`. Such a choice exists because the plaquettes converge to the identity as epsilon decreases to zero.

Parallel transport once around the first cycle forces each spin-color value into the fixed axis of `Ad(U_1^N_1)`; the second cycle forces it into the distinct fixed axis of `Ad(U_2^N_2)`. Both holonomies are nonidentity rotations because `0<N_i epsilon<pi`. The intersection is zero. This argument includes periods equal to one.

Thus `Re D_3` is positive definite at this background and on an open neighborhood. By continuity from `kappa<1/6`, every background Pfaffian at the endpoint has the common sign or is zero. It is strictly of that sign on the identified open set, whose gauge weight is positive. Therefore `|Z_1|>0` at the endpoint, and the doubling inequality yields `Z_(2^j)>0` there as well.

The explicit lower bound with `(1-6 kappa)` becomes zero at the endpoint. Endpoint strictness must be stated separately, using this open-set argument.

## 6. Independent exact replay of the negative-background certificate

I wrote and ran `audit_majorana.py` in this review directory. It reconstructs the adjoint rotations from

`R = [(w^2-|v|^2)I + 2 v v^T + 2w [v]_cross]/(w^2+|v|^2)`

and uses last-pair Pfaffian elimination, independently of the author's first-pair implementation.

It reproduces the quoted exact negative rational Pfaffian for the twenty-four-dimensional two-slice matrix at `kappa=83/500`, checks its square against the exact determinant, checks `Pf(C)=-1`, checks the positive zero-hopping even-slab orientation, and checks the reflected identical-halves inequality on a noncommuting background. All checks passed.

This is a valid ordinary Wilson-weight counterexample to pointwise Pfaffian positivity inside the enlarged interval. It is not asserted to lie in the support of an arbitrarily small admissible cap. The draft states that distinction correctly.

## Scope

The result repairs finite-volume normalization in a larger hopping interval. It does not identify an interacting critical mass, prove a uniform continuum estimate, supply the mixed gauge-fermion multiscale theorem, or establish supersymmetry Ward identities. The draft's limitations are appropriate.
