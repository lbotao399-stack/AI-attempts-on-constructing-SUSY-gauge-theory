# Actual Step19(a)/20 compact positive-halfword heat graph core

Task issue #1655, owner formalization PR #1639, adjoint-overlap; human
operator Renko6626, author native Dot subagent, no Codex, no remote writes,
no change to formal ledger or existing locked packets. This is a graph
domain proof for the **same** canonical Hilbert and its **same** actual
selfadjoint nonnegative H. It is not a generic new Hilbert, a proof of
full smooth-current domain, or a physical Ward/cone result.

## Provenance and scope

- Owner #1639 b28074f4b86e95f47f00c28cc11098f62223bd4d, paper/main.tex
  dced5402295acb2daf1d8e8f6b5f57215e11d835, claims.json
  c903cc5fdd66aa8dc6514b6e08a3ce3d7c034472, STATUS.md
  e2aa8959d5dfdaaebc43b42b9bc720e653f8ba4a (47.97/100, 8/30,
  Step19 null at this exact pin).
  AGENTS.md 33ffce81f0eaf7d29dbb1ed1f3e8ba9a2ab6e9fd.
  Target.lean 967fa99dc901bf0d66349b641fde1156cf62364c; actual
  66-label jointly-smeared word type, time axis 3. No enlargement
  of Target's field type by fiat.
- Main 2e325b417dc0ca6f56edf94f385a1dd475cb23a4, original
  n1/research/overlap_adjoint_20261205/overlap_forward_cone_dec26.md
  blob d62c681a43badce702f3eccd0bf1cf00f0b3b70a,
  §§1–2 and original Operators Thm3(c).
- Same main's mass_gap_u05_actual_forward_cone_dec29:
  THIN_WARD_SOURCE.md 281d0e02b4fc24ba511461eba6619b8f7912c4a7,
  THIN_WARD_ROOT_REVIEW.md 2dce13f8c34eaf726e47536dbff6657ddc2fddac,
  SOURCE.md c2581924fffaf440d1db1f4f47c51862f0ed971b,
  OriginalU05HeatGraphPower851.lean a3e2d42132f91ac54e7c21f40b2e77fbc6db7056.
  Exact scalar E^k exp(−sE)≤k!s^-k argument is already in the
  original donor; the short 4.32 proof is directly via Mathlib
  pow_div_factorial_le_exp. The prior note gives the mathematical
  graph-core argument; the missing contribution here is the
  literal actual unbounded graph/Hilbert and compact-word-support
  binding, not a claim of having discovered that argument.
- Same main's mass_gap_actual_native_presector_graph_and_stone_replay_20261229:
  ActualGraphCyclicFromRegularization.lean
  25824960e3d908fa3d885fcedf65dd3fdb2e55c1,
  ActualOriginalGraphCyclic.lean 12202dfdec63d99ea5cc7d304b2162a497a39377,
  README.md 3da1295c6b214eea2f3f32706ccf5e9b47cd3212.
  Earlier theorem is for independent XuGap JointSpectrum/ContinuumFields
  resolution and assumes a regularizing family, seminorm bound,
  approximation, and approximation of regularized generated words.
  This proof instantiates actual R, heat, pullback domains and canonical
  compact word span in Lean4.32 directly; not an import/port of a
  different model's Hilbert or of its full spectral smoothness.
- Reuses exact earlier #2107/#2091 reflected canonical full-Schwartz
  source hierarchy, actualJointTensor, support-preserving compact
  cutoff convergence, actual sourceGram continuity and actual
  half-word time flow. Reuses locked generator, spectral-flow and
  real-time modules (WeightedPhase.resolvent_selfAdjoint).
  Lean4.32.0 and Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
  No new Mathlib leaf or heavy rebuild.

## Five exact new modules

1. **HeatGraphProfiles.** For a bounded resolvent spectral coordinate
   r>0, let λ=r^-1−1. On [0,1] the profile
       f_{s,k}(r) = λ^k exp(−sλ)  (s>0)
   extends continuously by zero at r=0, including k=0. No inverse
   of R or bounded-spectrum assumption. Norm bound k!/s^k via the
   exact Taylor monomial bound. Actual CFC gives bounded operators
   T_{s,k}=f_{s,k}(R); T_{s,0}=E(s). Scalar recurrence
       r(f_{s,k+1}+f_{s,k})=f_{s,k}
   holds also at r=0. CFC gives R(T_{s,k+1}+T_{s,k})=T_{s,k}.
   The exact two-sided inverse graph of R=(I+H)^−1 implies
   T_{s,k}y∈Dom H and H T_{s,k}y=T_{s,k+1}y. This does not
   consume a spectral joint measure, cone or unbounded CFC.
2. **EnergyGraphPowers.** Define H^0 with full domain, and H^{n+1}
   as the exact H-after-H^n composition with pullback domain
       {x∈Dom H^n : H^n x∈Dom H}.
   Graph introduction/elimination proved, decreasing domains,
   and H^k E(s)y=T_{s,k}y for each actual vector y. E(t) preserves
   every H^k domain and commutes on that domain. All uses of
   H^k here refer to actual LinearPMap values including domains.
3. **CompactHeatWords.** A compact strict-half joint test has a
   strictly positive minimum normal-coordinate margin δ; for
   the empty word choose a positive margin vacuously. Translate
   the actual joint test backwards by s=δ/2, with fixed labels,
   proving its entire topological support remains in the strict
   half by continuous-preimage support geometry. The translated
   test is compact, and actual timeShift s restores the literal
   original word. Thus plant(w)=E(s)plant(z), where z is another
   compact positive-halfword. Plant(w) lies in every H^k graph
   domain with
       ‖H^k plant(w)‖ ≤ k!s^-k ‖plant(z)‖.
   This allows arbitrary within-word coincidences; no pairwise
   separation or time ordering. The finite compact plant span
   belongs to every H^k domain and is preserved *algebraically*
   by E(t) for every t≥0, not only after closure.
4. **CompactPlantDensity.** Specialize Gram to the literal
   halfGram S actualJointTensor R axis u. The true compact cutoff
   converges in the Schwartz topology. Its two diagonal and
   cross Gram limits show squared Hilbert norm of cutoff plant
   minus original plant tends to zero. Therefore every full
   Schwartz word plant is in closure of the compact plant span;
   the original dense full word span yields exact compact-span
   Hilbert density. No arbitrary density assumption.
5. **CompactGraphCore.** For arbitrary x∈Dom H^N and ε>0, use
   strong continuity of E(t) on the finitely many vectors H^j x
   (j≤N) to choose *one* t>0 simultaneously. For this fixed t,
   continuity of the finitely many bounded T_{t,j} and actual
   Hilbert density give one finite compact plant sum z close
   enough in all those bounded images. Then y=E(t)z remains in
   the actual compact span and
       ‖H^j y−H^j x‖<ε for every 0≤j≤N.
   Consequently this one compact word span is a simultaneous
   graph core for every finite energy power; it is also contained
   in the intersection of all H^k domains. This is stronger
   than a separate unbound abstract graph-core premise. No claim
   about every direction's joint powers or Q-invariance.

## Physical work still open

The existing Step18/19 hypotheses (actual normalized common selected
source, contact and scalar correction identification, positivity,
translation covariance and diagonal boundedness) remain unchanged.
In particular this packet does NOT supply the actual point-field
multiplet or current Ward source needed for the forward cone.

Owner paper/ward README.md 2b9b1c37bda496f88ed336b11f6a8e62aadace43,
SmearedWard.lean 9c4858e78302f2e8c9d61f85628e8adbd2d2f714,
WickBridge.lean a9b0947d724b220ecafd6d6e89f8f33d06449d8e,
LatticeTest.lean 5e6a52f0a25c731f5ed770da5675631b6286111c,
Mixing.lean 63143e46367c19400809c8c405dbbacacc66fce8:
finite normalized tested Ward identity, common-column exact
mixing equivalence, and Wick sign/normalization correspondence.
Separated profile kills finite insertion contact when zero there;
the measured current residual and nonzero reference normalization
comparison remain Step25 inputs. WickBridge is conditional on
actual QuantumTheory fields, not their reconstructed realization.

Original ForwardCone §1 requires enlarged same-source point-word
current multiplet (including R/J/Jbar/Theta and odd variations),
separated smooth derivative bounds controlling short distances,
literal uncentered graded local derivations/flux identities (2),(3),
nilpotent/mixed translation bracket (4) with a>0, physical reflection
(6) and actual selected e=0. Section 2 uses thin hyperplane point
words, proper signed coordinate permutations with spin lift,
true flux remainder estimates, reflected norms and common
current/contact values. The donor thin-plane and conditional
algebraic/spectral receivers cannot supply those physical inputs.
This packet's compact joint Schwartz profiles do not construct
thin hyperplane point fields from distributions, extend the 66
Target labels to that multiplet, prove the measured residual or
normalize actual currents, establish supercharge adjointness,
provide U05 cone support, all-direction joint smoothness, boosts,
Minkowski fields or full Step19/20 closure. No circular use of
U10 spectral detector or full Spin(4) rotation as cone premise.

For the next mainline step, establish actual enlarged-source
smeared/point-current binding and quantitative normalized Ward
flux/short-distance estimates, or same-H smooth domain in all
four translations if genuinely needed. Keep the conditional
nature of the original physical hierarchy explicit.

## Reproduction

`bash replay.sh` with pinned owner checkout and existing exact
library/dependency overlays. It checks the earlier module manifests,
runs strict Lean --trust=0 -DwarningAsError=true on each new module,
audits every public declaration for only propext/Classical.choice/
Quot.sound (or axiom-free), and runs the exact rational/scalar and
support-coordinate supplemental mutation audit. No finite check
is substituted for the infinite-dimensional conclusions.
