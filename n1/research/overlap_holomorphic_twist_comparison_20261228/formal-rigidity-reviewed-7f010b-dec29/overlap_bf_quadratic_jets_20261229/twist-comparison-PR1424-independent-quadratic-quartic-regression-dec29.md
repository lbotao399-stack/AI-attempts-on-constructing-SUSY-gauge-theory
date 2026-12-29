# Independent focused replay of PR #1424 (Dec29)

PR head 77176b485108e97b0634d624e3ec5f0db2610f41; source proof commit b417390aebf85eef5d4303fbe15da6fd91c9666c, base ff14eb0e7409878b1f2543586ef1b95bc8f97867. Directory n1/research/overlap_bf_quadratic_jets_20261229. Exact Git blobs retrieved through refs/pull/1424/head:

- README.md: 4ad37add829477852b77318e9b9d3577bff10584
- physical.md: 5d1aab16c14bd6a4473519838a2c6c056fa10f28
- quadratic.md: 33b45b173d9d6089438387cacb0b2835a6dd2a93
- check_bridge.py: a98b1a49aa0797b132ab8bf5514e26efedef1280
- check_bf.py: bdd67263b95f5ac3f624108eed25a3a5739b9f5a
- JetBridge.lean: e404f90d1bdbf9ca7772a8a145b372547914f5a6
- sources.txt: b0434b4956e59d4c15476a2bee655ae5b38195d1
- fans.md: 2b53299e232cd596096652747f16258f767e0cbf
- fans.py: df2c2560095f621d8ceca0595166ebd93a3000e5
- pure_bf.py: e8d344998239be401917da8024948781e1369b04
- marked.py: c0bbe222fae2dd73624cc2b40fea99440d193f26
- marked_two.py: cee1d74639204333eac6386d8fcf07fa0b53c3c6
- curvature_jets.md: 7a4f0d4dc7cb3df94f59ab3889da2002d5e67a0f

The independent replay loaded the exact source text of pure_bf.py, fans.py, marked.py, marked_two.py and check_bf.py into Python module objects, then computed the quartic and quadratic test directly using their definitions. No new algorithm was claimed. Code snippet after module import:

```python
fourth=times(O,O); res=loop(loop(fourth))
w=(Jet(B,0,Z),Jet(B,0,E2),Jet(C,1,E1),Jet(C,1,(1,1)))
print(len(res),res.get(w),res==combine((-1,tree(fan(2,fourth)))))
print(loop(O)==combine((2,axis(J1,E2)),(-2,axis(J2,E1))),
      loop(J1)==axis(G,E1),loop(J2)==axis(G,E2))
```

Independent stdout: `72 10/3 True` and `True True True`, exit 0. This establishes the monitored formal necessary relation and both normalized pair arrows in the given exact finite implementation; it is not an independent replay of all 13,094 tests or the 157 source/bridge assertions, nor a Lean replay.

Scope audit: the physical proof in physical.md uses the very same signed four-root selected physical calibration and its inherited local charge/stress/running and marked hypotheses, not an independent estimate. With the common fixed source units A=16oρ_F², B=√a zρ_Fρ_X, C=mρ_X²/4 and Q=−√a zρ_X/ρ_F, one gets t_O=−κ/(32o) and t_J=r_A m z⁻²/6. Both tend relatively to −g²/(32π²) using the two previously conditional signed density/scalar calibration results with g²=4/β. The free leading derivative independence argument is appropriately separated, taking collision of detector displacements only after the free limit. Ordered separated local flux sum is not the coincident marked product. The formal pure BF fans use LLC −g outside with h=ℏ g/(32π²), and the path parity is consistent with the corrected one-θ functional derivative convention; the quartic d₁² is genuinely nonzero and canceled by d₀d₂. This is NOT a calculation of spectral d₂ on a surviving representative, nor a physical higher source matching, nor proof of the full quantum ring. No score change recommended.
