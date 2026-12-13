# R190: the actual dense slow sector also has small fluctuations under adjacent-pair redraws

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only, operator Renko6626. Native Dot derivation and separately attributed check. Input ea22f6011328b8a51c067bc824f6e6b863e54945; observed main 46949282b1886f485cb50bfdb0db12561ae2159f; frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Original unit-quaternion link metric and Wilson plaquette normalization. Actual R134 short-read positive law after signed scalar restoration, equal even all-AP N⁴, β=4 log N, strict homogeneous common subpole mass; R189 growing P∼sqrt N for physical pricing. The fixed-period geometric construction below can take N divisible by 6, including the R75 ternary subcalendar. Other deterministic pair packings obeying the stated incidence rule also work. No signed conditional expectation, no switch of routes.

**Result.** An extensive deterministic active roster S consisting of pairs of original links that share a real Wilson plaquette has an actual strong-exterior reversible diffusion gap cβ. Even with the full compact Majorana trace coupling pairs, its same-law conditional redraw form is controlled by the original dense four-color form up to an actual paid rare probability. Thus the R189 long-heat scalar's conditional variance is small under these adjacent-pair redraws beyond the strictly plaquette-separated R154 setting. One can also replace both source slots by the corresponding genuine **local paired conditional means** at the first-band physical price (companion note). The fine retained exterior still carries an unknown angular contrast.

Pins: R134 [short-read law](clip_entropy134.md) 910b34a068585baa255d1135b4571d86ac7204f4, §§1–3; R84 [actual fixed-cluster moments](center_quotient_covariant_transport.md) cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1; R154 [conditional Hessian proof](mask_gap154.md) 199289fca28db4431575d9f1cfdf02c29449ab5c §§1–2 and [four-color orbit](mask_gap_review154.md) 6f163c716e4761f1edce4de00e525286f8649507; R155 [grouped Bochner](diffusive_review155.md) 55a17445d128d9d81ed4b8add915a7e06d68c522 §1; R158 [actual dense gradient](transported_heat_ward158.md) 3999db9b06897ba1766b2f9f4e16ce38a6bc39f0 §1; R189 [long unmarked law](long_scalar_angular189.md) 67aaa14817dc75b005183ca5421a4c4b59fab641. R167's different one-link result after marginalization, d381822f38841d79237cf58e599a194c8a1a8dd0, does not give the simultaneous pair conditional below.

## 1. Sharp leading sphere gap, robust to the true single-link fermion tilt

On S³ with unit round metric write ν_λ proportional to exp(λ cos θ) times Haar, polar θ relative to the true staple. For λ large,
```
   gap(ν_λ) ≥ λ − C λ^(4/5).
```
Unlike a constant-ratio Poincaré bound, the coefficient 1 is needed against the shared face. Here is a direct proof. Decompose in S² harmonics of degree l and conjugate the radial weighted measure p_λ(θ)=exp(λ cos θ) sin²θ by multiplication with √p_λ. The nonnegative form becomes a one-dimensional Schrödinger form with Dirichlet radial endpoints (Friedrichs interpretation) and potential
```
   λ² sin²θ/4 − (3λ/2) cosθ − 1 + l(l+1)/sin²θ .
```
This follows from ((log p)'/2)²+(log p)''/2; on smooth polar data the conjugated radial function vanishes at 0,π, and the identities extend by the form core. Use a quadratic partition of unity with two endpoint intervals of radius 2r and the remaining middle, r=λ^-2/5, all cutoff derivative costs O(r^-2). The middle potential is at least cλ²r²−O(λ), and near the south pole at least (3/2−o(1))λ. Near the north pole the lower comparison is the half-line oscillator λ²θ²/4 + l(l+1)/θ² −3λ/2, with loss O(1+λ²r⁴). Its ground energy is lλ: complete the square with the logarithmic derivative (l+1)/θ−λθ/2 of its explicit positive ground. For l=0 the next energy is 2λ, by odd extension and the one-dimensional oscillator ladder (odd quantum numbers 1 and 3, after the same subtractive constant). Impose one codimension-one condition on the cutoff north l=0 component by requiring orthogonality to that ground; all l≥1 need no extra exclusion. The minimum over this codimension-one form subspace is ≥λ−Cλ^4/5 after the partition cost. Min-max gives the first nonzero eigenvalue: constants are the unique ground of the original smooth connected sphere. No pointwise global convexity of cos θ is used.

If μ on the slice has density e^F/normalizer against ν_λ with ||∇F||∞≤C, use the unitary map h=e^(F/2)f / sqrt(normalizer). Its Dirichlet energy is ∫||dh−h dF/2||² dν_λ, at least (1−λ^-1/2)∥dh∥²−C λ^1/2∥h∥². Apply the same codimension-one min-max, not unchanged orthogonality of constants. It retains λ−Cλ^4/5. R134 §1 supplies exactly the needed dimension-free bound of the complete rooted log trace on each original link, with every other link held and no Pfaffian division.

## 2. A true extensive shared-plaquette conditional

Choose pairs that have exactly one common elementary face; no plaquette contains active links from different pairs. For example for N multiple of 6, at each base x with all four coordinates 0 mod 6 choose the two opposite direction-1 links of the (1,2) face at x. The unique shared face and separation persist under periodic wrap, translations and proper rotations. Excluded pairs may be removed deterministically (e.g. all those touching the R75 raw coarse paths). Fix the actual exterior Y. For each member e, the five **unshared** fundamental staples add to B_ext,e(Y). The shared face term, with its two other links held, is a real bilinear b(U_e,U_f) between unit quaternions; fixed multiplication, conjugation and reversal are linear orthogonal maps, so its mixed tangent block has op norm ≤1. The whole mixed gauge Hessian is a direct sum of off-diagonal two-link blocks, of norm ≤β, not twice β and not proportional to the number of pairs. The true remaining fermion Hessian off-diagonal norm is ≤2H with H=C(1+log β)² by R134.

On a strong Y require |B_ext,e|>2+κ for every active e, κ=1/4. For any completion of the partner, the full one-link tilt has λ≥(1+κ)β (the shared staple has norm one), so §1 gives each tilted slice gap ≥(1+κ)β−Cβ^4/5. Let L be the positive active scalar generator. The exact R154 integrated mixed-coordinate identity, including the nonnegative cross gradient squares, entails
```
   ∥Lu∥² ≥ [κβ−Cβ^4/5−2H] ∥∇_S u∥² .
```
Indeed the one-link gaps pay Σ∥L_e u∥², and only the off-diagonal Hessian can cost the displayed β+2H. Applying to the first nonconstant eigenfunction gives a uniform gap ≥cβ on this true interacting conditional. Integrating out the partner first or replacing the full joint interaction by independent pairs would not prove this.

At base law the event that the exterior condition fails at e implies, for every e value, Σ_(five unshared p) (1−c_p)≥3−κ, because the sum of c_p is ≤|B_ext,e|. R84's actual fixed-cluster moment at s=15/16, restored to μ_c as in R154, gives a probability C exp[−(15/16)(3−κ)β]+sp. The union costs O(N⁴), so for each such S the total bad held probability is ε_pair≤C N^(-101/16)+sp. This is at homogeneous base, not a simultaneous statement for varying affine source profiles.

## 3. Compare the real pair update to the original dense generator

Use a fixed proper four-color R154 layout. Partition S into T_j=S∩color_j. On strong Y, for L_j the sum of its original single-link generators, the grouped mixed identity gives
```
   Σ_j ∥L_j u∥² ≤ ∥Lu∥² + (β+2H)∥∇u∥² ≤ C∥Lu∥² .
```
The gauge pair endpoints are necessarily in different original colors, and all other gauge mixed terms are zero. The fermion off-group Hessian is bounded by subtracting its diagonal pinching. Solve Lu=h−E_Y h in the actual conditional Hilbert space and test each L_j u against h−P^Y_{T_j}h; its conditional mean is zero. Cauchy yields Var_Y h≤CΣ_j E_Y|h−P^Y_{T_j}h|². Integrate over strong exteriors; global conditional variance for each T_j is bounded above by that for the larger original color, since T_j is a subset. The four colors have fixed positive weights in the original R158 translation/proper rotation orbit (the parity/color orbit is finite independent of N). On weak Y use ||h||∞². Thus, writing P_S for the true global conditional projection holding its complement and A for the original dense loss,
```
    ∥(I−P_S)h∥² ≤ C 〈h,A h〉 + C ε_pair ||h||∞²               (1)
```
for all bounded h (smooth approximation/density in the strong conditional). All probabilities and projects are in the same original μ_c. This is a comparison for a particular pair roster, not an arbitrary large block of active plaquette interactions.

For v_p=H_t q_p with the R189 t∼a^-11/5/(β^6(log β)^2), the first term is ≤CM_m/(1+t) and ||v_p||∞≤CN². The physical first-band price a^-2 K^8 sends its squared conditional variance contribution to zero at O(a^9/5 polyβ)+O(N^-169/80 polyβ). On the R75 subcalendar one may omit pairs meeting raw paths, so F_raw⊂F_held exactly. The orthogonal tower then pays the first interior term (I−P_held)v_p, but not (P_held−P_raw)v_p. Matching the retained fine field to the coarse skeleton, or estimating its signed angular contribution without doing so, is still the central missing step. Nothing here proves the full unmarked quartic moment vanishes, extends the marked R160 time or establishes tuned D06.
