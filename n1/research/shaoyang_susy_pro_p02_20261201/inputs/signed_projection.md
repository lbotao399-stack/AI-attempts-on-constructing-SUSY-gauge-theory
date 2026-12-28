# The actual signed projection missing at the two endpoints

## 1. Same law and the raw numerator

Use exactly the normalized original Wilson–Majorana thermal law, periodic links and antiperiodic temporal fermion, `3|N`, `N>=36`, `t=N/3`, `beta=4 log N`. Choose the common forest interval

`J_N=[max(-1/2592,-3/(25 log N)),1/2592]`.

This is inside the signed cap of #239 and the improved current-floor domain of #223. This inclusion is not a claim that the eventual tuned masses lie in J_N. All formulas below hold at each endpoint separately, with its own original partition Z and complete readouts.

From `inputs/original_condition.md` (3.2), keep

`P = hat_b1 hat_tau2 - hat_b2 hat_tau1 + m hat_delta`,
`hat_delta=hat_c1 hat_tau2-hat_c2 hat_tau1`.

Each product has two independent gauge/Berezin histories. No replacement by a one-history product is made. Write `p=P/Z^2`, `D=hat_delta/Z^2`. In the complete real derivative-weighted Hilbert space of `inputs/complete_thermal_gram_remainder.md`, let x be the full current column, y its complete `coth(tE/2) gamma_0` column, and b the full magnetic column. Zero-gap derivative weights are assigned exactly as in that input; ordinary zero-gap contributions remain in c2. Every momentum, spinor, electric boundary order and thermal orientation remains. Put

`G=<x,x>>0`, `d=<x,y>=partial_0^c c1`, `H=<y,y>`,
`M=<b,b>`, `K=G H-d^2>=0`, `W=c2 G+c1 d>0`.

H is the actual second moment, not its upper bound `G+2 c2/t`. The exact inherited identities are

`q=d x-G y`, `v=c2 x+c1 y`, `p=<b,q>`, `D=W-<b,v>`.

Thus the original numerator is a **signed mixed projection**, not a positive Gram norm. These are identities after the full physical contractions, including the original Wilson/cubic/source contacts.

## 2. Exact reduction and minimum relative norm gap

Set `a=<b,x>` and `z=<b,y-(d/G)x>`. Orthogonal projection gives

`p=-G z`,
`D=W(1-a/G)-c1 z = W(1-a/G)+c1 p/G`.                       (1)

For K>0, Bessel's inequality is exactly

`M >= a^2/G + G z^2/K = a^2/G + p^2/(G K)`.                (2)

Equality in (2) means b has no component orthogonal to span{x,y}; the physical b need not satisfy equality. Hence for **fixed actual** a,G,H,d, the least magnetic norm compatible with a proposed numerator value p is

`M_min(p|a)=a^2/G+p^2/(G K)`.                              (3)

This is sharp as a Hilbert-space information bound, not an assertion that arbitrary equality cases are realizable physical currents. No artificial Gram configuration is offered as a physical counterexample. Equivalently, with `M_perp=M-a^2/G`,

`|p| <= sqrt(G K M_perp)`.

The normalized missing signed observable is

`rho = -p/sqrt(G K M_perp) = z/sqrt((K/G) M_perp)` in [-1,1]. (4)

When K or M_perp vanishes the numerator vanishes identically, so it cannot supply a strict endpoint sign. Otherwise, knowing all nonnegative quantities in (2)–(4), even exactly, still supplies an interval containing zero for p. A smaller absolute magnetic budget alone cannot establish either strict sign by this enclosure. This is a limitation of this information, not a theorem that physical signs cannot hold.

For a proposed rigorous signed enclosure `z in [z0-e,z0+e]`, the precise remaining margin for positive P is `-z0-e>0`; for negative P it is `z0-e>0`. The strict relative threshold is `e/|z0|<1` with the required sign of z0. A zero-centered estimate never reaches that threshold. This is a checkable missing input, not a numerically evaluated physical margin.

A determinant margin additionally requires

`W(1-a/G)-c1 z>0`.                                        (5)

For example, bounds `a<=a_hi`, `|z|<=z_hi` certify it if `W(1-a_hi/G)>|c1| z_hi`. Both endpoint signs plus continuity of P give a zero of P; regularity there still needs a determinant certificate. No conditioning at the endpoints alone proves regularity throughout J_N.

## 3. Why the bare m term does not supply the lost sign

The original remainder `r=(hat_b1 hat_tau2-hat_b2 hat_tau1)/Z^2` obeys the exact identity

`r = <b,q+m v>-m W`, `p=m D+r`.

Its offset `-mW` cancels the apparent bare-mass anchor. A norm bound on the full magnetic column yields

`|r+mW|^2 <= M [G K-2 m c1 K+m^2 V]`,
`V=<v,v>=W^2/G+c1^2 K/G`.

It cannot be substituted as a small estimate on |r| without its offset. This cancellation occurs at both endpoints of the same J_N, including its shrinking negative endpoint. It retains the covariance of numerator and determinant errors which would be lost by independent maximization. Equations (1)–(3) sharpen the diagnostic by removing the component parallel to the full current before estimating the numerator.

## 4. All center sectors and the error paid by #223

The complete center sum is never deleted in (1). If used computationally, split each of the two independent original histories after the full Ward identity into `|D_center|<=3N` and its complement, including every flat center lift. Use the original Z, not a conditioned partition. Write exactly

`p/c2^2 = p_keep/c2^2 + e_P`, `D/c2^2 = D_keep/c2^2 + e_D`.

#223, `inputs/complete_electric_column_and_cut_rate.md` (24), supplies limsup logarithmic absolute-error rate at most -5/2 on N log N, uniformly on J_N, for these two-history remainders. They remain signed unknowns, bounded in modulus; neither is set to zero. Thus for each fixed eta>0 the errors are eventually at most `exp[(-5/2+eta)N log N]`. No numerical onset or finite-N constant is supplied by that asymptotic statement.

The positive endpoint certificate would require a *positive* `p_keep/c2^2` larger than the absolute error; the negative endpoint requires its negative counterpart. The source supplies neither retained sign. This is precisely the unresolved relative gap; a tail rate does not fill it.

As a second route, #239's absolute magnetic budget at m+=1/2592 equals `9704448/(64825 N log N)` for N>=2982. Its own inherited positive-endpoint frequency theorem says G decays exponentially in N. Since `V>=W^2/G`, its sufficient determinant test eventually fails. We replay that input's exact rational identities, and do not recast it as a counterexample to the actual determinant.

## 5. Next calculation

Evaluate or analytically bound the signed z (equivalently the retained two-history numerator) at one endpoint with a strict relative error and certify (5). A proposed pointwise reduction of the complete defect to clover norms is excluded by the positive-measure original-model result in `physical_stress_test.md`. An integrated cancellation with full contacts remains a viable, unproved alternative. No endpoint has yet been proved to dominate its full remainder.
