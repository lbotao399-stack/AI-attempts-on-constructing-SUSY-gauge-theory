# Strict finite direct-path geometry replay

This kernel-checked source proves the literal coordinate-order path
earlier/later-coordinate constraints, positive unit step, unique
native child root, injection into five free endpoint coordinates
and cardinal bound m^5, and shifted periodic coordinate, box and
pair injections. The physical path law and its signed lift were
previously bound to the actual native Site and shift; see
DIRECT-PATH-GEOMETRY and NATIVE-BINDING-REPLAY. This geometry
does not establish a tilted probability or the actual native
all-history generator.

* Lean 4.32.0 Linux x86_64 Release, compiler commit
  8c9756b28d64dab099da31a4c09229a9e6a2ef35, executable SHA256
  e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550.
* Mathlib commit 81a5d257c8e410db227a6665ed08f64fea08e997,
  lake-manifest SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.
* Source DirectPathGeometry.lean Git blob
  481051fee86f81f51618e8875f7b4f53c9601b76, SHA256
  60f818438e654cc67f3db2f2defd435b4a03d7f7032fbc3dfea583e8dc5eedf9.
* Strict replay --trust=0 -j1 -DwarningAsError=true, exit 0.
  Olean SHA256 810228563fb4cefcc1baa98c1cf8458881678585123be96995bbb962636b37ce.
  Ten printed theorem reports in CHECK-DIRECT-PATH-LEAN.log,
  SHA256 caf15a14858b5901bcbb8eaafdd66a72f3076cf4e935e4c592be561c70b4491e.
  All reports depend on subsets of propext, Classical.choice, Quot.sound;
  no sorry or extra axiom. Imported PathMass was previously replayed
  on these identical versions.

With pinned Mathlib and prior PathMass object on Lean path, run from
repo root:

    lean --root=. --trust=0 -j1 -DwarningAsError=true \
      n1/research/u07_literal_observer_mass_20270102/DirectPathGeometry.lean

No grade transition from this finite geometry alone.
