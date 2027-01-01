# Smooth sector transforms and incident Taylor subtraction

[**`TargetPlaneJets.sector_jets`**](TargetPlaneJets/Final.lean) starts from ordered subword data on boxes in a single sector. It selects the separation tests before seeing the measurements. It proves smoothness of the reduced Fourier transform, computes each ordered derivative by an absolutely convergent sum over the original boxes and commutes Taylor subtraction with every incident slot assignment. This formalizes the sector step of [the rapid Ward argument, §§3–4](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) in Lean 4.32.

For a real linear momentum map $A$, a smooth factor $P$ homogeneous of degree $k$, and integer budget $h$, the exact rule is
\[
 J_h(P\,W\circ A)(p)=P(p)\,(J_{h-k}W)(Ap).
\]
Negative budgets give zero. [`actual_merged`](TargetPlaneJets/Incident.lean) checks the slot assignment directly on the phase of the translated test. [`incident`](TargetPlaneJets/Incident.lean) computes $h-k$ from the doubled dimensions and levels, retaining integer rounding.

[The input](TargetPlaneJets/Sector.lean) uses a family of subword readings and continuous connected functionals. For each desired moment it requires the product bounds, the translation readings on crossing subwords and agreement on product tests as in [the preceding packet](../target_graded_clusters_20270102/README.md). The bounds and test order may change with the desired moment. No analyticity of the transform or control uniform in the sector is assumed.

The result does not supply these physical readings, identify an arbitrary chart decomposition with a particular continuum distribution, or establish the full Ward identities. It neither constructs `OneInputs` nor proves `Paper.SuperYangMills`.

* [Analytic proof and conventions](PROOF.md)
* [Joint import and axiom queries](CheckPlaneJets.lean)
* [Verification and reproduction](RECEIPT.md)

Construction research for #1639 and #305 by Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. No score or target change.
