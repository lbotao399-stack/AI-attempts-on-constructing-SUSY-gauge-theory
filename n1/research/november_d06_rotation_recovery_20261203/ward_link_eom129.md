# R129: removing the gauge gradient residue with its actual Majorana link tangent in the separated physical Ward kernel

Issue #300 / PR #303, human Renko6626, original Wilson–Majorana only. Native Dot Astra author; separate mathematical/source review required. Input `6dae6c35524a11a609d60122d2fede178a893c6c`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Use E14 `c0622959cf28b586e86b71bf18abdea4ca146998` (4)–(8),(19),(21),(23),(29)–(30), true Wilson normalization/current `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` (1)–(7), R128 gauge `55de38e35ac8f1ea633fcd4afc45dbee282cc203` (1)–(6), Ward vertex `6c1b1f213dc0521c8c80204fb595b68927b40798` (4)–(6), Ward derivative `29fd77e32ebe8035229eb58c143b4c627640834c` §3, and R116 separated null-kernel argument `9dcfa3f04d992cad12cac8b5b1fedf37f29e49bc` §3. R129 local analytic estimates: `ward_residual129.md` Git blob `e20bacc705c5302dfc4cd4165ab1fa3275c0736e`. Gauge links periodic, native AP spin closure, actual single partition and all Grassmann components. Finite identities use N>2; estimates on the cofinal protection calendar there. No Codex.

**Result.** The potentially O(1) two-mark gauge gradient product in R128 (6) need not be separately mixed as a nondivergence source. It combines, **under the original physical separated insertion, with an explicit fermionic link tangent**, into an exact null score plus ordinary divergences. The new nondivergence is just the known cubic gauge residue and a specified remaining one-chord fermion mark, with genuine O(β^-1) local pair price. The external currents in this representation are gauge functions only. This is not the trivial rewriting of the whole V as div T using the full E14 displacement: the current here contains **no bare kinetic fermion stress**, and the remaining self sources carry explicit curvature factors. Contact effects of the auxiliary link displacement must still be charged. No W exponent or full D06 claimed.

### 1. Choose the precise link tangent and keep its contact

For fixed ν, write x→y=x+ρ, A=A_{νρ}, L_e=barF_{νρ}−A=(Tρ+Tρ*−2)A/4 as in R128. T acts periodically on gauge coefficients, with the original seam on spinors. For any real periodic test ε define the purely gauge, compactly supported (when ε is) vector field on original links
```
 Y_ε = Σ_{e,a} [(ε_x+ε_y)/2] L_e^a X_{e,a},      Y_ε λ =0 .
```
All coefficients are true gauge covariant, including base transports. With S=S_W/g² + λᵀ C D_W λ/2, define ℰ(ε)=Y_ε S−div_Haar Y_ε. **Exact original normalized compact IBP** gives ⟨ℰ(ε) O⟩=⟨Y_ε O⟩ for every original source polynomial, including its gauge-dependent rows; ⟨ℰ⟩=0. The fermion action sign is the positive Wilson sign in E14 (29), with e^-S and its original Berezin orientation. The equality is on undivided polynomials before gauge integration, including singular backgrounds. The right side is in general **nonzero** at overlapping reads; it is not legal to drop the tangent in a coincident two-mark product. For disjoint reflected copies of a fixed site coefficient of ℰ, the variation of the spectator vanishes. In the actual finite positive transfer their separated centered reflected square is a sum of nonnegative squared slab elements with positive thermal factors, so the coefficient's open kernel vanishes on the positive support of X (common padding, both arcs as in R116). Equivalently retain this score with all its exact displaced-source contacts and only use the following equality of separated readings. Nothing about deformed Pfaffian signs is required.

### 2. What is left after subtracting the two action derivatives?

Set Bsum_ρ=Σκ B_{κρ} and Δ⁻_μ=I−τ⁻_μ on periodic scalar gauge-invariant densities, av⁻_ρ=(I+τ⁻_ρ)/2. The native force is X_e S_W=−2 Bsum_ρ at its lower endpoint. Thus the ε site coefficient of YS_W is −2Σρ av⁻_ρ⟨L_e,Bsum_ρ⟩. Use R128 gauge (1) **before** the separate integration by parts on L:
```
 G = Σρ [Δ⁻_ρ ⟨Tρ F_{νρ},Bsum_ρ⟩ −2⟨A_{νρ},Bsum_ρ⟩−2⟨L_e,Bsum_ρ⟩] .
```
Since −2(I−av⁻) = −Δ⁻, the uncancelled nondivergence at this step is exactly −2Σρ⟨A_{νρ},Bsum_ρ⟩, with no gradient product involving L. Now use the first product identity and (4) from the pinned R128 gauge proof. The resulting literal field identity is
```
 G−(Y S_W)_site = Σμ Δ⁻_μ J^new_{μν} + C_ν/2,
 J^new_{μν} = ⟨TμF_{νμ}−L_(x,μ),Bsum_μ⟩
              − Σρ⟨Tμ A_{νρ},f_{μρ}⟩
              + δ_{μν}/4 Σ_{κρ}⟨f_{κρ},Tν f_{κρ}⟩.                  (1)
```
C_ν is the **same** cubic-chord cube/commutator residue (3) in R128. Tμ F_{νμ} in (1) is the transported field evaluated at x+μ. These bilinear currents and their original gauge-stress counterpart have fixed actual normalized local pairs O(1) after factors g^-2=β/4, by chord moments. No assertion that each is conserved.

For fermions let R_ν=δ₁D−[∇ν^c,D] be the *unchanged* original uniform Wilson defect. The matrix D_L=Σ_e X_{e,L_e}D_W has only its two genuine endpoint blocks per bond (positive and negative hops, AP seam unchanged). Thus the literal Y variation of the action at arbitrary ε is λᵀ C {ε,D_L} λ/4 with the **same sign, endpoint average and overall factor** as V^f. Subtracting this term leaves the single physical Grassmann mark
```
 V^{f,rem}(ε)=λᵀ C {ε,R_ν−D_L} λ/4 .                            (2)
```
Its positive hops are the last three actual terms of R128 Ward vertex (6) (ad(A)Tρ Wν−ad(B)Tρ∇ν−E_{νρ}), and its negative hops are their full −Tρ* (·) Tρ* restorations, before both original spin projectors and the −Σ combination. Every finite row in (2) is therefore still a single true ad(F_p) on ordered transports or a two-chord remainder. Both endpoints of ε are kept; no separate fermion current is needed here. Equations (1),(2) amount to jointly removing a link derivative of the full action; attempting to discard only YS_W would leave the real Majorana tangent and would give the wrong physical observable.

### 3. Exact coefficient of the Haar contribution

On the cofinal N>2 torus the two leaves of A(x+ρ) omit e=(x,ρ), likewise the two leaves of A(x−ρ) and the backward basing bond. In Tρ A(x+ρ), differentiation of the explicit adjoint basing U_e has zero contracted divergence since the adjoint structure constants have zero diagonal. Thus div_e L = −div_e A/2. R128 gives F=(A+Tρ* A)/2; explicitly F(x)=[A(x)+Ad(U_(x−ρ,ρ)^-1) A(x−ρ)]/2. E14 (6) then gives at each e
```
 div_e L = −div_e F_{νρ}(x)
          = +(3/8) Δ⁻_ν Tr P_{νρ}(x) .
```
For ρ=ν both sides vanish (P_{νν}=I). Consequently (div Y)_site=Σμ Δ⁻_μ H^L_{μν}, with H^L_{μν}=δ_{μν}(3/8)Σ_{ρ≠ν} av⁻_ρ Tr P_{νρ}; precisely the negative of the original E14 (8) Haar bond stress, not an omitted vacuum constant. Center the current per mass when taking spectral norms (its deterministic constant vanishes under Δ⁻). This sign is for subtracting the **score** YS−divY, not YS+divY.

Combining gives the following exact finite identity for actual source polynomials at their original anchors, in the site convention V^g=div T^g+G/g²:
```
 V_ν = ℰ_site + Σμ Δ⁻_μ [T^g_{μν}+J^new_{μν}/g²+H^L_{μν}]
                      + C_ν/(2g²) + V^{f,rem}_ν .                (3)
```
Only after passing to separated source readings or positive-support slab elements may ℰ be erased. At constant test the global sum of the explicit divergences is zero, but the finite-field quadratic example of R128 need not cancel pointwise: its contribution to ℰ includes precisely the full local action derivative. No contradiction, no regulator change.

### 4. Quantitative consequence and boundary

The pair of C/(2g²) has genuine fixed-local O(β^-1) price by R128 gauge §4; (2) has O(β^-1) pair, incl. literal overlaps, by R129 Ward residual §§1–3. Their mixed pair is O(β^-1) as well: on good fields the one bosonic leg βχ³ times the fermionic one-Wick bound Cχ has expectation O(β·β^-2) by same-law Hölder, no crossed Grassmann pairing with a bosonic mark; restore bad undivided comass and center separately. Hence the **whole residual in the physical separated equality** has O(β^-1) local two-mark bound, without a cancellation assumption on these two signs. The full Ward vector including the divergences has *not* been given this bound for arbitrary momenta. For a fixed common symmetric pad and real physical reflection signs, project the whole equality (3) into the required parity; local support and chord classes survive reflections. Transpose/reflection of backward differences translates the bond anchors as in R128 §3. The residual's fixed separated reflected square then bounds its p-averaged intrinsic forward squared mass on 0≤h≤H₀ by C_{H₀}β^-1. In the same norm the centered pure gauge currents have O(1) total bounded-h mass, with actual space multiplier 1−e^(-ip_μ) and time multiplier 1−e^(-h) in the chosen orientation. Thus on |p|≤u, |h|≤u≤H₀, with normalized transverse counting and ordinary intrinsic weights, the full V costs at most C_{H₀}(u²+β^-1); this is not a supremum over individual momenta or a bound for the DC weighted R127 target at order W²B₀. A useful next task is actual thermal transmission of the remaining cubic gauge and one-Wick responses and the **pure-gauge** current divergences. No tuned or D10 hierarchy, G/credit or rotation verdict.

**Replay.** Independently of symbolic simplification of (3), `python -I -B verify_ward_link_eom129.py` passed its pinned R128 true SU(2) four-axis fixture and 81 R129 site force/EOM subtractions, 243 own-link Haar divergences differentiated in all three left generators, 81 Haar site flux differences and 21 original two-end AP adjoint Majorana tangent/charge checks. `lake env lean -t0 -DwarningAsError=true WardLinkEom129.lean` passed five finite normalization, sign and difference declarations with standard axioms only. No formalization of the full compact-measure or reflection-positive reconstruction is asserted.
