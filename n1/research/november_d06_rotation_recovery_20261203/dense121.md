# R121: dense shifted rosters with a bounded actual angular cost

D06 Issue #300 / PR #303; original Wilson–Majorana only, human operator Renko6626, native Dot root companion to the independent blocks review's strengthening. Input 07dd3c7a5f78a164b0e4d498e0819affc06e94b1; main 30547abd7e244914dc7db866fa854e93794b83bb, frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Original all-AP strict inner subpole, β=4 log N, actual X/T thermal state and signed normalization. No Codex. Inputs blocks121 and uniform121, in particular genuine uniform interpolation of the final wavefunction translations. Removes the m=oβ hypothesis of blocks121 for a physically sized **per-ordered-label** local-angle split. This is NOT a uniform resummation of the derivatives or a complete physical hard result.

## 1. A uniform one-face moment proportional to its share of the marks

Fix any deterministic label n≤C₀β with n_e marks on active stored spatial edges E, m=|E|≤n. At each touching spatial plaquette p write t=n_p/β for its mark share, where n_p=Σ_{e∈p} n_e. Require

    1/β ≤ t ≤ 9/40      (every touched face).

A face with n_p=0 simply has s_p=0 and weight 1. Use exact uniform121 constants q=.99, κ=.22, L=.187, a=.995, d=.43, c'=2(1.01)^3, and h*=a q d−L·9/40=.3814965>3/8. R120's actual normalized angular law, uniform interpolation and noncommuting conditional recursion give for the sum s_p of resultant chords of its at most four edges a uniform C in the scalar tail:

```
P(s_p≥r)≤ C exp[-a q' β r+κ n_p q'^2] for 0≤q'≤q,
P(s_p≥r)≤ C exp[-a q β r+L n_p].
```
The finite net K^4 and drift Cq't are uniformly bounded here. No independent physical link hypothesis. Let r*(t)=2κ t q/a. For r≤r*(t), optimize q'=a r/(2κ t), rate a²r²/(4κ t). The net exponent after paying c'βr² is at least k β r²/t, with exact constant k=a²/(4κ)-c'·9/40> .65. For r≥r*(t) use the fixed-q rate. The net rate divided by r is

    H_t(r)=a q - Lt/r - c' r.

For r>0 and t>0 this is concave in r (second derivative -2Lt/r³). At r=r*(t) it equals a q−L a/(2κq)−c'r*(t); at d it is aq−Lt/d−c'd. Both are decreasing in t and at t=9/40 the exact inequalities are >.35 and >.001, respectively. Therefore H_t≥1/1000 over [r*(t),d] uniformly for t>0. Also r*(t)<d. The strict Gaussian rate and the linear positive rate avoid a factor K^4 per face in the moment's multiplicative bound: apply tail integration to s_p∧d,

```
 E exp(c'β (s_p∧d)^2)
   =1+∫₀^d 2c'βr e^{c'βr²} P(s_p>r)dr
   ≤1+Cβ∫₀^∞ r e^(-.65 β r²/t)dr
        +Cβ∫₀^∞ r e^(-.001 β r)dr
   ≤1+C(t+1/β)≤1+C't.                                           (1)
```
This is a genuine uniform moment improvement when n_p/β is small, not an independent subtraction of a physical marginal.

For local near, s_p≤d for every active face. With g=c'/4 apply the same generalized Hölder/Finner argument of blocks121 §1a to f_p=1_{s_p≤d} exp(gβ s_p²), independent auxiliary edge variables. By (1),

    E[1_localnear exp(gβΣ s_p²)]
      ≤∏_p(1+C t_p)^(1/4)≤exp[(C/4)Σ t_p]
      =exp(C n/β)≤exp(C C₀).                                    (2)

The equality uses precisely four actual spatial faces incident at each stored link. There is now no exp(Cm) angular overhead, even on densely connected active supports of cardinality Θβ. The far local probability is bounded by C m exp(-h*β) as in uniform121, since each face has t≤9/40.

## 2. A separate globally bounded real-angle gate

It remains necessary for the actual site complex weighted comparison to have total *real* angle R=oβ (and not merely each face bound separately). Introduce an additional gate on the already paired, real base resultant shifts:

    Σ_e u_e≤G,   u_e=|Q_e−1|,

where G is a fixed constant depending only on C₀ and the cofinal kernel bounds. This is not a total intermediate chord bound, though the latter dominates it by the triangle inequality. For instance take q_w=1/2. The normalized true theta² v_beta measure pi_beta has sup_largeβ E_pi exp(q_w βu)=M_w<∞ by R120 actual scaled angular exponential moments. From independence of individual auxiliary jumps,
```
P(Σ_e u_e>G) ≤ P(Σ_{i=1}^n u_i>G)
            ≤ exp[−q_w βG] M_w^n.
```
Choose G≥(C₀ log(max(M_w,1))+h*+1)/q_w. Then this additional omitted probability is ≤exp[−(h*+1)β], more than enough as a bare linear angular factor. G need not be small and has no claimed explicit finite-β value. Under both gates every individual chord≤d and the total resultant angle satisfies R≤1.01 Σ_e u_e≤1.01G, uniformly. Therefore the actual nonmagnetic J_F ratio exp(CR) is bounded, and PR53 sign-to-absolute comparison holds for the true marked-site scalar ratio (sup exp(Oβ), rather than exp(Oβ²)). The constant-G gate is applied after all mixed derivatives, exactly as the local near gate; no cutoff derivative.

## 3. Actual ordered estimates without sparse restriction

Apply blocks121 §§2–3 with this double near region. Actual real base magnetic cost is bounded by gβ Σ_p s_p² after the same Young 1/100 polar enlargement. The independent per-mark Cauchy radii r_e=ξ n_e/(1+D_e+√(β n_e)) satisfy sup r_e small and Σ r_e≤C√(mn/β)≤C n/√β≤C√β=oβ, even m=Θβ. Thus PR53 absolute comparison in the complex circles remains valid; partial terminal pressure exp(Cβm/N) is uniformly bounded. The nonmagnetic exp(CΣr_e) is absorbed into the per-derivative C^n, not a factor per untouched link. The coefficients a,b and actual fixed CAR endpoints have the same complex radius and derivative bounds. The near base angular/Fock factor is (2) times bounded exp(CR). Consequently (4) of blocks121 now holds with C e^{Cm} replaced by C (depending on fixed C₀), I_beta=(3+o1)/β:
```
 ||J^-1 E_near J||_{T,2}+||J* E_near* J^{-*}||_{T,2}
  ≤ C I_beta^n ∏_{n_e>0}[C d_a,e(1+D_e+√(β n_e))]^{n_e}.
```
Far Eq.(5) holds with C(m+1)exp(-h*β+.48S+o(ell)+O(1)) replacing its original bare factor, because the extra total-resultant gate has strictly smaller bare probability and the actual midpoint derivative estimate is uniform in all real base parameters. Again the probability factor is integrated linearly using the Hilbert triangle, not square rooted. The two orientations and exact paired identity remain those of blocks121 and original X/T.

No m=oβ restriction remains. This still requires local n_p≤9β/40, n≤C₀β (and genuine uniform final interpolation). The derivative constants remain nonnumerical; C^n, site separated commutators and actual physical sources/contacts need a true summation argument. No global physical residual, hard V, soft H3, Ward or D06 completion follows from the bare angular bound. This is a concrete intermediate-order ingredient, not a new regulator or a change of score.

Finite Lean checks coefficient and endpoint margins; exact Python checks variable-share guards, not constructive Gibbs.

Root actual native replay: strict Lean 4.36/mathlib lake env lean -t0 -DwarningAsError=true Dense121.lean exit 0, five finite declarations only standard propext/Classical.choice/Quot.sound, no sorryAx; python3 -I -B verify_dense121.py exit 0: 22,725 exact variable-share tail guards and 324 exact group-increment chord isometries. Analytical source and moment proof separately independently reviewed.
