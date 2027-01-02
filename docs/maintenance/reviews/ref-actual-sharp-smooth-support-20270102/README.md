# Exact support obstruction to identifying the native sharp Flow launch with the smooth physical Target

This concerns the literal author overlay replayed for PR #1639, formal pin `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`, upstream `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. Source SHA256 of the exact checked files is recorded below. It is a finite-law obstruction to an *unproved identification*, not a counterexample to the existence of a continuum theory, not a critique of the internal theorem on its own sharp model, and not a claim of a mass gap. Existing source-adaptation packets for the actual altered smooth target are separate mathematical suppliers; this result makes explicit why they cannot be omitted from the native assembly.

## 1. Which native theorem actually uses which law?

`Paper.Target.IsCutoff` fixes ONE smooth trace function `c`: nonnegative, positive at identity, zero off the operator-chord collar 1/1000. Its physical `wilsonWeight` is a product of `exp(beta/2 Re tr P)c(P)` over positive sorted plaquettes on the actual fine `GaugeField (N*2)`. `latticeIntegral` uses the original massless overlap on `fermionLinks U`, not the fine links as independent fermion arguments. The final observable in that file is normalized by the physical `latticeIntegral ... 1`.

In contrast `Paper.Flow.bareDensity` is exactly
```
 if forall p, SU.group.chord (Lattice.faceValue V p) <= t then
   exp(-beta * basicP P.K.top.clip V) * changeM P.U V babyM
 else 0.
```
`YM/CF/Vale/Sail.lean:capP` uses precisely the indicator of `flags q.threshold U = empty`. Its `launch` has initial regular and exceptional arrays both zero. `Paper.Step13.cap_bare` rewrites the same flag predicate; `History.bare` identifies the ACTUAL effective top density with `bareDensity`, and `step13` explicitly asserts that equality for all V and tau. Thus in this theorem the sharp indicator is **not merely a local proof-chart separator inside a smooth full physical density**. It is the bare law of the asserted native history. `History.total` preserves its partition, not automatically the smooth Target partition. `Month.boot` (`YM/CF/Vale/Archer.lean`) forces `H.radius k = temp(hat L x k)` with `temp(x)=exp((log log x)^2)/sqrt(x)` (`YM/Pressure/Seeds.lean`). The original expected x-growth and `temp → 0` give shrinking top cut as depth increases. In the SU2 model `SU.group.n=1`, and `Gauge.chord=||matrix−I||_F/sqrt(repDim)`; for an SU2 matrix this equals the fundamental operator chord because the two singular values of `g−I` coincide. In particular there is no hidden constant converting a fixed collar into the shrinking cut.

The exact native Step13 proposition may be correct on its own sharp law (strict replay is a separate task). The complete mathematical same-law source and fitted scalar comparison demanded by the target construction cannot substitute this theorem without a distinct bridge. Prior source packets 103 (`PR1639-6bd1-Step10-Step13-actual-original-complete-map-and-all-compatible-fixed-depth-crosswalk-with-Joined-native-dec30.md`) and 107 (`PR1639-Step14-actual-common-vacuum-holomorphic-cutoff-diagonal-and-two-flow-literal-source-dec30.md`) already explicitly separate the original altered physical smooth source from the native deterministic/sharp identities. The obstruction below is about the literal finite equality that would otherwise be implicitly inserted between them.

## 2. Positive physical gauge/Pf open set eliminated by the sharp cap

For any fixed admitted Target cutoff c, continuity and c(I)>0 supply a fixed chord radius r_c>0 such that c(g)>0 when ||g−I||<r_c; conjugate inverses of any chosen g remain in this neighborhood. Fix an even raw period 2N>=4, and choose any 0<t<r<min(r_c,1/1000). Let
```
 g = diag(exp(i theta), exp(-i theta)), theta=2 asin(r/2),
 U0(0,axis0) = g,         U0(e)=I for every other positive raw edge e.
```
The six positive sorted plaquettes incident to this one raw edge have g or g^-1 (three each); all other plaquettes are identity. This follows by inspecting the actual four edges in `Paper.Step02.plaquette`; its endpoints are distinct at this side. Every plaquette is in the fixed positive physical cutoff neighborhood, so `wilsonWeight beta c U0>0` for every finite real beta. Yet the sharp predicate with threshold t is false (the six chord-r faces), so the native sharp top density is zero under any genuine face-preserving physical identification of its Pane input with the literal raw links. This conclusion does not depend on its different clipped numerical exponent or on the fitted beta.

There is no zero-mode loophole at this witness. `Paper.Functional.fineSite` places the fermion root at 2x+1 in EVERY raw coordinate; `fermionLinks` only reads the positive step from this root and the next positive step of the same axis. Both raw edges in every such hard-two path in direction mu have odd coordinates in each transverse direction. The changed edge starts at all-even zero, hence it is read by no fermion link. Thus `fermionLinks U0=trivialField N` EXACTLY at every allowed N. `Paper.Positivity.gluino_free` supplies strict positivity of the actual massless Pf divided by the literal charge orientation at the trivial field (no physical inverse assumed elsewhere). In particular this applies at the actual all-AP cut `opposite N`. The real positive oriented target scalar integrand
```
 f(U) = wilsonWeight beta c U * Re gluinoIntegral (opposite N) (fermionLinks U) 0 0
```
is positive at U0. By positivity of every c and continuity of the original gauge weight, there is an open neighborhood of U0 within its nonzero support. The latter implies regularity of the literal fermion links by `Paper.Wilson.wilsonFamily.regular`; the original overlap/Pf continuity on that regular set (`Paper.Functional.integral_continuous`, `links_continuous`) implies f remains strictly positive on a smaller neighborhood. A chord-r face still has chord>t on another open neighborhood. Intersect them and obtain a nonempty open O of the actual full independent raw link Haar space with f>0 and sharp top density identically zero. Product probability Haar has full open support by `Paper.Haar` instance `IsOpenPosMeasure`.

By `finite_functional`, the target oriented massless scalar denominator Z>0 at each finite beta,N. Consequently its normalized probability assigns strictly positive weight to O whereas any normalized sharp-law measure supported on the sharp predicate gives O zero measure. (No positivity statement about arbitrary marked Pf products is needed.) The measurable observable 1_O times Grassmann unit distinguishes the laws. If continuity of tests is required instead, take a continuous nonnegative bump inside a compact neighborhood inside O, positive at U0, so its physical expectation is strictly positive and sharp one zero. In particular finite unnormalized or normalized **all-word** comparison cannot be obtained by changing only a nonzero scalar normalization or phase. This is true for a fixed c, every sufficiently deep threshold t_k, every finite large period. The witness may be chosen with a fixed r independently of the raw side. The OPEN SET and its probability may depend on beta,N; this proof gives NO uniform total-variation lower bound in the ultraviolet and does not exclude a common continuum limit after a justified same-source comparison.

The diagnostic `verify.py` checks the complete finite signed face and hard-two path incidence at N=2,3,4,5 using exact integer exponents of g, not approximate spin eigenvalues.

## 3. Exact source restoration that keeps the original smooth cutoff

Do not change c to a discontinuous or depth-dependent cutoff in Target. The following direct scalar repair is compatible with the actual earlier altered smooth startup. It is NOT an assertion that the existing native `launch` with zero exceptional array admits the new source without modification.

Write s=r_p^2=2−Re tr P (exact SU2), c'=c(P)/c(I). On a fixed neighborhood of identity, smooth trace c'>0, and its real logarithm has expansion log c'=−kappa s+q(s), q=O(s^2) with all fixed smooth derivatives in the trace argument. No analyticity of arbitrary smooth c is needed; beta dependence below is analytic with fixed cut geometry. Take an ordinary smooth trace cutoff chi(r_p) equal one at r_p<=t and zero at r_p>=2t, where 2t<r_c. Define `E_cut(P)=chi(r_p) q(s)` and extend by zero without evaluating log c' where c'=0. Set `zeta=beta+2 kappa`. Let the genuine earlier clipped rows use clip(r)=r²/2 for r<=t and b_f t r for r>t, with fixed 0<b_f<1/2. Then the exact identity before any tag/owner selection is
```
  exp(−beta r²/2)c' = exp(−zeta clip(r)) exp(E_cut(P)) K_cut(P),
  K_cut(P)=exp(−zeta(r²/2−clip(r))) exp(−E_cut(P)) c' exp(kappa r²).
```
On every good face (r<=t) K_cut=1. On every actual failed face (r>t), r²/2−b_ftr >= (1/2−b_f)r². The compact normalized c' is bounded by C_c; also `|E_cut|<=C t^4` and `|kappa|r²` bounded. Thus uniformly including zero support and complex trial zeta with Re zeta>0,
```
 |K_cut(P)| <= C_c exp(C t^4+4|kappa|) exp(−(1/2−b_f) Re zeta t²).
```
When the original delayed schedule has Re zeta*t² comparable to S_x²→∞, absorb the fixed prefactor and obtain exp(−c S_x²) **per distinct actual failed positive face**. On good faces all derivatives of the residual E_cut carry the true smooth local normalized t⁴ price. This restores the exact scalar on all configurations, not just the weak chart, and the original fixed c is untouched. Restore exp(beta)c(I) ONCE per original positive face. For allowed plateau c=1 near I, kappa=0 and E_cut=0; for convolution cutoff kappa and q are generally not zero and must be retained.

This does not prove the current `basicP P.K.top.clip` is definitionally this altered clipped action: the desired startup must use the actual registered rows or prove an exact bridge to them. The failure set B(U)={positive plaquettes with chord>t} determines a unique product of K_cut over precisely B(U). Group those true faces by the actual seed/owner packing before graph integration; do not insert a second independent rare price on the same face or discard the B≠empty sectors as the native launch currently does. Restore physical fermion state on the raw field through the actual full ordered repair/retained reference, including true hard-two read dependencies and any rank/index charge difference. The earlier actual same-law startup E/K and raw restoration constructors are mathematical suppliers of this piece. Native `launch` with K=0 and `cap_bare` cannot remain the theorem's unqualified smooth top equality; an amended `launchSmooth`/source law with genuine E_cut and nonzero forced K (and its original exact source and numerical certificate) or an explicit separate smooth physical hierarchy theorem is required. Preserve complete primitive supports, the beta-independent collar and one normalized Haar/tag law, original fixed same-process scalar/fit comparison, and no physical mass-gap assumption. This packet supplies the exact scalar local price and obstruction; it does not provide the full native altered startup/compiler and no T05/T13 score is requested.

## Source pins

```
8f8d61b905d8a7671355fa6671b92d49b22a892fbf3e8b328190b4be9c08483d  Paper/Target.lean
4e295f9758b71dce2fdc487d5cd5164354cc53dec0bad136c77ffbe22d2d6d6c  Paper/Flow.lean
4e3d7562a6a6d2c39bef3c0b6e7653b373f6792843115d13fe61726f4dd19490  Paper/Step13.lean
56fb93f8f86fcdc1af08088fcce05e3eab4229b86750431ad59c0adbb76cf7b9  Paper/Functional.lean
46a8f4511f700222c63d78cd4a80ae03ad0edebc2904d7e8cd67d5f6ea084514  Paper/Positivity.lean
e8d9f79e1cc56907f532994e799a9fbfd895d6a6e7991ef353282ebbf9d8ae66  Paper/Step02.lean
f112d38fb9fee041196f5eba38e94565d68d3a9adde95da9972987097181eeaf  Paper/Haar.lean
96eed65965f8af97abb3250c3355c03c9c9e2910ce9463deb3c4abc74af824f1  YM/CF/Vale/Archer.lean
adb9c4d3e0de1ba4a3c6f551ebc995a5e05e7f7dd83379da5f2c7cfa1d4323c1  YM/CF/Vale/Sail.lean
ac93d1b5bfb48b696700dd199cbf525c6a25b3db2ae806a19d6ade203b1c69c3  YM/Pressure/Seeds.lean
dfa5f7411b6482cfe2544a58677ecabf9e484b390520736ca0a18daf8dd006cb  YM/Gauge/MatrixGroup.lean
```
