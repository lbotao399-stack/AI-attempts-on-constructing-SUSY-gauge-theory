# Same-mass margin threshold and finite-mass inverse tails

## 1. The scale of the actual determinant

At the identical `(N,m,beta,t)`, write `c=c2(t)>0`, `d=delta/c^2`. If a retained two-history integral gives `delta_R` using the **original** vacuum Z, set `d_R=delta_R/c^2`. Import #223 `inputs/cut_rate.md` (24) on its forest interval:

    epsilon_N = sup_m |delta-delta_R|/c^2,
    limsup log(epsilon_N)/(N log N) <= -5/2.                 (M1)

No numerical onset is supplied. The exact acceptance test is

    |d_R| > epsilon_N  =>  |delta| >= c^2 (|d_R|-epsilon_N). (M2)

Consequently the absolute-to-relative error costs the inverse determinant margin: `|delta-delta_R|/|delta| <= epsilon_N/(|d_R|-epsilon_N)`. If retained amplitudes were normalized by a retained vacuum `Z_R`, first multiply their determinant by `(Z_R/Z)^2`. Truncating the denominator c is also not licensed by (M1).

Suppose on a specified *common mass domain* `liminf inf_m log|d_R|/(N log N) >= -alpha`, with alpha<5/2. Then for any eta>0 with `alpha+2 eta<5/2`, eventually `|d_R|>=exp[-(alpha+eta)N log N]`, `epsilon_N<=exp[-(5/2-eta)N log N]`. Their ratio tends to zero; (M2) supplies a genuine uniform margin on that domain. At alpha=5/2 rates alone do not decide: `d_R=epsilon_N`, `d=0` satisfies (M1). Thus `-5/2` cannot itself certify denominator nonvanishing. This is an exact threshold for the stated rate information, not a physical asymptotic construction.

## 2. The missing direction in the complete physical column

Use the full real Hilbert columns of `inputs/longitudinal.md` (3)–(5), with no current projection. Put `x=[chi]`, `y=[partial_0^c T_0]`, `J=gamma0`, `a=<x,Jx>=c1/c`, and `r=Jx-a x`. Their exact identities imply

    ||x||=1,   <r,x>=0,   ||r||^2=1-a^2,
    d = a <x,y>-<Jx,y> = -<r,y>.                            (M3)

The inherited strict current shape `|a|<1` gives `r!=0`, but only an **upper** bound `|d|<=sqrt(1-a^2)||y||`. A lower bound requires signed alignment of the actual response y with r. A lower bound on the E/B Gram, or on ||y||, is insufficient. Adding any multiple of x to y leaves d unchanged. The electric/magnetic split here is used only to retain the original complete x; no electric-only denominator is introduced.

## 3. A finite-regulator inverse-mass-moment certificate

Here “tail” means sampling the bare mass on a positive-length compact real interval I contained in the original physical mass domain where Z(m)>0, by normalized Lebesgue measure, **not a physical random gauge-field determinant**. At a fixed N,beta, `p(m)=Z(m)^2 delta(m)` is the actual real mass polynomial, of degree at most `D=12N^4-2N/3-1`, by `inputs/running_domain.md` (2). This imported theorem does not certify that prescribed K0=1 avoids its exceptional couplings.

Conditional on p being nonzero of actual degree d>=1 with leading coefficient a_d, write `p=a_d product_j(m-z_j)` over complex roots. Let `Zmax=sup_I Z(m)`, finite and positive, and `B=Zmax^2`. If `|delta(m)|<=u`, then `|p(m)|<=Bu`; at least one root has `|m-z_j| <= (Bu/|a_d|)^(1/d)`. The intersection of each complex disk with the real axis has length at most twice that radius. Therefore

    Prob_I(|delta|<=u) <= min(1,K u^(1/d)),
    K = (2d/|I|) (B/|a_d|)^(1/d).                          (M4)

Using `E X^q=q integral_0^infty t^(q-1) Prob(X>t) dt`, for `X=|delta|^-1` and `0<q<1/d` gives

    E_I |delta|^-q <= K^(d q)/(1-d q).                      (M5)

The split is at `t=K^d`. If d=0, `|delta|>=|p|/B` instead. Zero polynomial, uncertified coefficient, or unknown normalization constant: no conclusion. The weaker exponent q<1/D is available whenever nonzero p is independently certified, but the constants still depend on its **actual** degree and leading coefficient. This adds an absolute sublevel certificate to the inherited zero-count statement without pretending those inputs were computed.

If an actual real zero m0 of p has multiplicity k and Z(m0)>0, analyticity gives `|delta(m)|` comparable to `|m-m0|^k` locally. For any mass sampling density bounded below near that zero, inverse q-moments diverge for q>=1/k (including logarithmic divergence at equality). Thus finite polynomiality permits heavy inverse tails. Excluding them uniformly needs actual zero exclusion or a stronger, quantified same-mass transversality/conditioning theorem. A mass-average bound cannot certify the determinant at a prescribed tuned mass.

These proofs do not supply the actual coefficient a_d, cutoff-uniform K, or the retained margin in (M2). No endpoint or numerator sign is analyzed.
