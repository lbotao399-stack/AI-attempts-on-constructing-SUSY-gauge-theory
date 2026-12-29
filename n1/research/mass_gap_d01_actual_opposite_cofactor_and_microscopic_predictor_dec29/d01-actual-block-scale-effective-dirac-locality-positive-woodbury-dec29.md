# Actual same-history compressed effective Dirac locality from block-scale spectral detector

Exact deterministic supplier for a further step toward concentrated physical low-mode regularity. Not a convergence theorem, no actual detector occurrence, no score. Uses original literal regular half-overlap D (normal, Re D=D†D, K=D^-1−1 anti-Hermitian), actual normalized partial B=Ḃ_j contraction, positive coefficient λ=b_j^-1 e^{Z_j}<1/2, b=b_j. Actual K_eff=λ B K B†, D_eff=(1−K_eff)^−1. We work regular D (no kernel) and require true full bare E=1_{|D|<t} detector |Bv|≥σ|v| for ALL v in E, σ∈(0,1], at block physical t comparable to λ. This is NOT the prior tiny ultrasoft E only; it is an explicit stronger actual scale condition. No spectral vacancy required, and t is true physical singular cutoff.

1. Exact positive Woodbury identity.
Let A=I−λ BB†≥(1−λ)I, Q'=B†A^-1B, so Q'≥B†B and |Q'|≤2. Since K_eff anti-Hermitian, D_eff†=(1+K_eff)^−1. Exact Woodbury on actual matrices gives
 D_eff†= A^-1 − λ A^-1 B (D+λ Q')^-1 B† A^-1.       (1)
Indeed 1+K_eff=A+λ B D^-1 B†. The plus sign in D+λ Q' is essential (using D_eff rather than D_eff† directly would flip sign and lose coercivity). No integrated effective action or reference law.

2. Deterministic actual regulator gap from full-low detector.
For a unit fine v put ε=|(D+λQ')v|. Positivity Re D=D†D and Q'≥B†B gives
  λ|Bv|² ≤ Re<v,(D+λQ')v> ≤ ε,
and |Q'v|≤2|Bv|, hence |Dv|≤ε+2√(λε). Write v_E=Ev, v_H=(1−E)v. Normality and true spectral high floor t give
    |v_H|≤(ε+2√(λε))/t.
Let μ=min{λ,t,t²/λ}. If ε≤c σ² μ with c=1/256 or smaller, then |Bv|≤√c σ, |v_H|≤(c+2√c)σ≤3√c σ. As B contraction, |Bv_E|≤4√c σ≤σ/4, whereas true detector demands ≥σ√(1−9cσ²)≥σ/2. Contradiction. Thus
       s_min(D+λQ') ≥ c σ² μ.                    (2)
For t comparable to λ, μ~λ: true block scale gap linear in λ, not the weaker real quadratic gap t². Handles arbitrary number of nearby heights and degeneracy.

3. Weighted resolvent locality in actual coarse units.
Use original locality of D (uniform Wilson kernel contour gap) and previous literal B locality note: B scalar path occupancy and matched physical coordinate distribution give exponential endpoint moment on scale b, uniformly bounded row/column and weighted Schur commutator (for fixed original plateau constants). For any site z define X_z(x)=dist_lat(x,z)/b on fine and Y_z(y)=dist_lat(by,z)/b on coarse (periodic actual seam lifts, distance scalar). Let weighted conjugation of a fine operator M be M_α=e^{α X} M e^{-α X}; for B between grids take B_α=e^{αY}B e^{-αX}, adjoint conjugated B†_α=e^{αX}B†e^{-αY}. Original exponential moments imply for |α|≤α0,
      |D_α−D|≤C|α|/b,
      |B_α−B|+|B†_α−B†|≤C|α|.
Proof elementary mean-value difference factor |e^{α(X(x)−X(x'))}−1|≤C |α| dist(x,x')/b e^{|α|dist/b}, same cross-grid endpoint distance; use both row/column sums via actual occupancy, no count. Literal B rectangular row/column powers b²,b^-2 cancel in Schur (previous exact proof), all charge/AP signs modulus unchanged. Consequently |A_α−A|≤C λ|α| and inverse bounded by 4 if α sufficiently small; Q'_α−Q'≤C|α|. For actual G=D+λQ',
      |G_α−G|≤C |α|(b^-1+λ).
Take
      α_* = min{α0', c' σ² μ/(b^-1+λ)}
with fixed small c'. By (2) Neumann inverse gives |G_α^-1|≤C/(σ² μ) for |α|≤α_*. Apply (1) after identical weighted conjugation to obtain
      | e^{α Y} D_eff† e^{-αY} |≤C(1+λ/(σ² μ)).
In particular by taking z=by' and sign appropriate,
      |D_eff(y,y')|≤C(1+λ/(σ² μ)) exp[−α_* dist_lat(by,by')/b].
One may bound the conjugation difference by resolvent identity and product telescoping:
      |(D_eff†)_α−D_eff†|
        ≤ C|α|[λ + λ/(σ² μ)
                      + λ(b^-1+λ)/(σ^4 μ²)].
At t~λ and λb=e^Z with actual polynomial wave, this is genuine block-scale locality with polynomial constants/range when σ^-1 polynomial (uniform if σ and λb bounded). Uses actual D and actual B, no bare inverse gap except regular D for K expression and detector on low.

4. Exact perturbative comparison consequence and residual.
If another actual same-grid reference (D_R,B_R) has same λ, uniform original Wilson gap and detector at comparable t, (1) and (2) yield ordinary operator stability
 |D_eff−D_eff,R|
   ≤ C [ (λ/(g g_R))|D−D_R| 
       +(λ+λ/g+λ/g_R+λ²/(g g_R))|B−B_R| ],
g,g_R their actual G spectral gaps (and same λ<1/2). This follows from A^-1 difference Oλ δB, Q' difference OδB, and resolvent difference G^-1(G_R−G)G_R^-1. If t~λ, σ~1, simplifies to C(λ^-1δD+δB). Local weighted difference version follows by the same conjugated resolvent formula with genuine local source support; not claiming arbitrary gauge perturbations are small relative λ. Bare rough links have δD typically much larger than λ once b large, so comparison to flat does NOT establish effective ellipticity from a microscopic weak plaquette bound.

To finish actual concentrated-mode route one needs an original same-history coarse local principal operator comparison (or local analogue with actual positive detector) showing no substantial concentration on a fixed number of coarse cells without an actual nonweak birth. The integrated fitted kinetic/constant comparison is not the actual raw Gaussian K_eff on each draw; cannot substitute it. Incremental λ_step~L^-1 only could help if earlier raw effective difference has genuine irrelevant/error cancellation; arbitrary drift multiplies at each scale. Neither this nor detector at full block-scale E proved by earlier microscopic tiny-low estimates. Thus exact locality supplier and scale-correct gap, but no uniform geometric occurrence, no score.
