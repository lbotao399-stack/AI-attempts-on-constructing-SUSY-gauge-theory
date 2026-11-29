# Two period-39 orbit mixtures and a uniform simple mass zero

OpenAI Codex, independent scientific review, 29 November 2026. On the two measured center-saturated cold orbits, **every** target $|m|\le1/2592$ admits two distinct positive bare odds giving numerator zero and positive determinant. At least one of the two mass slopes, differentiated at its own fixed bare odds, has absolute value greater than $1/2000$ for the physical ratio. Each target admits nested open restrictions with exact zeros and at least one simple mass zero. The following computation uses the eight-sweep duals.

**Inputs.** The first field has $(N,\mathrm{seed},\mathrm{hot},\mathrm{sweeps})=(39,16000322,0,8)$ and untranslated SHA-256 1a9ec26513b461387e4fe3ea08b219ab8b1ef97c7cbb485c1ffd13b187b925b6. The second has $(39,17102100,0,48)$ and SHA-256 571b8a0a2ee117fb71c439601e9a05972367640ffa2057e5871f612aecba4b3f. For each field the 39 distinct time origins, heavy rows and surface price match its digest. Every certified least singular value on the cap exceeds $1/1024$. Both closed-surface prices exceed $7/10$. The uniform center correction on each row is less than $6\cdot10^{-31}$. For its derivative in $x=2592m$ use the same defect probability times $2\cdot576\cdot1024^2/2592$. [Eight-sweep curve](../physical_period/complete_cold39.xz) · [Forty-eight-sweep curve](../physical_period/cold39_fortyeight.xz) · [Eight-sweep duals](../physical_period/cold39_eight_duals.xz) · [Heavy rows](../physical_period/heavy_orbit_rows.json) · [Surface prices](../physical_period/surface_prices.json)

**Odds crossings.** Let $r$ be the effective second-to-first odds. Add the second normalized row vector multiplied by $r$ to the first normalized vector. Form $p(r)=s_2\tau_1-s_1\tau_2=A+Br+Cr^2$ and $d(r)=c_1\tau_2-c_2\tau_1$ from the resulting vector; their normalized two-history values carry the common further factor $(1+r)^{-2}$. On 32 cells covering $-1\le x\le1$, the following are outward integral endpoints after multiplication by $10^{18}$. The last column holds $m$ fixed.

| Closed strip in $r$ | $p$ at left | $p$ at right | $d$ throughout | $\partial_r p$ throughout |
|---|---:|---:|---:|---:|
| $[1/10,3/10]$ | $[-4692,-4393]$ | $[9508,9988]$ | $[134194,242957]$ | $[59951,83045]$ |
| $[3/2,2]$ | $[3903,5327]$ | $[-44860,-42130]$ | $[541527,815213]$ | $[-124806,-68108]$ |

Here both traces use the eight-sweep dual bounds and the direct forty-eight-sweep enclosures. In particular $p$ has exactly two simple positive roots $r_-<r_+$ on the whole cap, in the interiors of their respective strips. The denominator at both roots is positive. The independent enclosure before the eight-sweep dual improvement gives the same strict signs. For the two leading heavy coefficient quadratics $Q_0,Q_1$ in the Wilson-weighted bare odds, expanding their four-by-four Sylvester determinant over all 24 permutations gives

$$
 -20504245107 <10^{40}\operatorname{Res}(Q_0,Q_1)<-20504176587 .
$$

This includes the all-center heavy-row correction and excludes any constant bare odds root of the full numerator polynomial in $4+m$. A shared factor between the numerator and its mass derivative would give such a constant root: differentiate a simple local odds branch away from its discriminant. Thus the mass resultant is nonzero and both individual branches give mass-simple zeros outside its finite exceptional set. The estimate below rules out their simultaneous stationarity everywhere. [Heavy coefficient construction](../physical_period/physical_mass_transversality.md) · [Baseline odds replay](../physical_period/replay_double_odds.py)

**Different mass slopes on the two branches.** A prime denotes differentiation in $x$. The direct coefficient enclosure and differentiated invariant are

$$
 -14<10^{15}A<-12,\qquad 91<10^{15}B<95,\qquad -56<10^{15}C<-52,
 \qquad
 6<10^{45}\{2AC B'-B(CA'+AC')\}<37 .
$$

Regard the expression inside braces as a polynomial of sixteen real scalar inputs, the two mixing and two supercurrent traces on each of the two fields and their eight derivatives. Divide $[-1,1]$ into 128 equal cells. Evaluate the polynomial exactly at the joint interval midpoint and enclose each of its sixteen partial derivatives throughout the cell by interval differentiation. For each channel and field the two physical projections use the *same* four column contractions, with signs $(+,+,+,+)$ and $(+,+,-,-)$. For either values or derivatives the solver residual pair is consequently $(e_++e_-,e_+-e_-)$, where $|e_+|$ and $|e_-|$ have separately certified sums of error bounds on the first and last two columns. Average these sums over all 39 origins. If $G_1,G_2$ enclose the two partial derivatives, the joint contribution costs at most $\sup|G_1+G_2|\sup|e_+|+\sup|G_1-G_2|\sup|e_-|$. Apply the separate gradient bounds to the remaining interval widths, which include polynomial variation, coefficient endpoints and center corrections. This is the mean-value formula along the segment from the interval midpoint to the true inputs. All arithmetic after reading the binary64 certificate endpoints is rational. [Spin-column residuals](../physical_period/replay_mass_curve.py) · [128-cell derivative replay](replay_projective_odds.py)

With $R=r_+/r_->1$, the two positive roots give

$$
 \sqrt R+1/\sqrt R=\frac{B}{\sqrt{AC}},\qquad
 (\log R)'=\frac{2AC B'-B(CA'+AC')}{AC\sqrt{B^2-4AC}}
 >\frac{6}{14\cdot56\cdot95}.
$$

The two Wilson-weighted bare odds are $u_\pm=r_\pm Z_1^{\rm f}/Z_2^{\rm f}$, with $Z_i^{\rm f}$ the positive Pfaffian of adjoint field $i$. Their log ratio has the same derivative. Thus $\max_\pm|(\log u_\pm)'|>1/25000$. At a target, select the branch achieving this maximum and hold its bare odds fixed when varying $m$. The effective odds then vary only by the changing Pfaffian ratio. Differentiating $p(x,r_\pm(x))=0$ gives

$$
 \left|\partial_m\frac{p}{d}\right|_{\rm fixed\ bare\ odds}
 =2592\,\frac{|\partial_r p|\,r_\pm}{d}\,|(\log u_\pm)'|
 >2592\frac{59000}{816000}\frac1{10}\frac1{25000}
 >\frac1{2000}.
$$

This proves a mass-simple root at every target, including zero and the two cap endpoints by analytic extension in real mass. The other branch always gives a simple odds crossing. Which branch has the larger mass slope may depend on the target.

**Nested tubes.** The two compact center-, gauge- and translation-saturated orbits are distinct: their individual normalized numerators occupy the disjoint intervals for $A$ and $C$. Take disjoint tubes about them. Fix the first-orbit radius and use the second tube radius as a parameter for its Wilson–Haar volume divided by the first tube's Wilson–Haar volume. This ratio is continuous and strictly increasing for sufficiently small radii. Each tube integral divided by its Wilson–Haar volume converges in $C^1$ on the compact mass cap to its Wilson-weighted orbit value, including every center lift. The original sea Pfaffian remains in the integrals.

At a prescribed mass choose small disjoint closed odds neighborhoods of the two roots. The strict endpoint signs and denominator margins persist, as does the mass-slope margin for the selected regular branch after a sufficiently small perturbation. By shrinking the first tube, the second tube realizes both neighborhoods while staying disjoint from the first. The intermediate value theorem then gives two radii producing exact target zeros. The first tube is common and the two second-tube radii are strictly ordered, so the open event unions are nested. Freeze both radii after each tuning: each mass derivative uses a single mass-independent event. This construction applies to the stated orbit neighborhoods. The unrestricted physical endpoint integral remains open. [Wilson–Haar tube argument](heavy_orbit_transversality.md)
