# PR1639 referee T04 standalone strict Lean 4.32 mathematical donors (11 declarations)

Separate mathematical donor only, exact toolchain restored for author project. Author c32c7cf604695d1776e45e916c08ff5c53d679d8 native Step04 is not replayed by these files. No T04 grade increase or proof of full target. The standalone modules intentionally import only pinned Mathlib and, for MatrixContact, the verified RawContact module.

Compiler Lean 4.32.0 Release, x86_64-unknown-linux-gnu, githash 8c9756b28d64dab099da31a4c09229a9e6a2ef35. Mathlib Git HEAD 81a5d257c8e410db227a6665ed08f64fea08e997, installed via exact author manifest with official dependency cache. Direct invocation (from restored workspace):
  P=${WORKSPACE}/referee-exact/run/project
  L=${WORKSPACE}/referee-exact/run/elan/toolchains/leanprover--lean4---v4.32.0/bin/lean
  D=${REPLAY_DIR}
  export LEAN_PATH="$D:$(printf '%s:' "$P"/.lake/packages/*/.lake/build/lib/lean)"
  for F in RawContact MatrixContact CofinalSide; do "$L" -j1 --trust=0 -DwarningAsError=true --root="$D" -o "$D/$F.olean" "$D/$F.lean" > "$D/$F.log" 2>&1 || exit; done
Each actual command independently returned exit0 in sessions 70976, 74307, 71971 respectively. No warnings/errors in final logs. All 11 exact named axiom reports standard only (first eight propext/Classical.choice/Quot.sound, arithmetic three propext/Quot.sound). No author project writes. Actual matrix derivative uses the explicit real-to-complex scalar tower, matrix entry continuous linear functional, actual exponential differential and finite product rule. RawContact uses the exact same raw permutation polynomial as Paper.Pfaffian but not imported native type; finite phase derivative with no fieldwise denominator. CofinalSide proves exact positive integer divisibility and existence of sufficient ternary power, not analytical fit compatibility.

Exact durable source/log paths under strict:
- PR1639-c32-verified432-RawContact.lean, SHA256 04c47835f99546815af8837e70f423e984518f278099922c9311365365e9ee22; PR1639-c32-verified432-RawContact.log, ca1f797e3d2fef4d4d61cd67153becbcb43e028c16097902eb4c5b727a75a42a.
- PR1639-c32-verified432-MatrixContact.lean, c2a9aba10af0757971700eb360ba91c158395863089de4d77a3fff2191453d42; PR1639-c32-verified432-MatrixContact.log, fcf34fec219c9a126a2a17c3fd809117ef3718527441b6a470e02511a52a01ef.
- PR1639-c32-verified432-CofinalSide.lean, 32c5a020ce57d78e9f0a577ec5a0e340a7385bf0e0ec06519bc78cdf7030397c; PR1639-c32-verified432-CofinalSide.log, f0207d8d2315bec42ae7da63517c930d21d793cb33195ac6b0c0f79c6ea9535c.

The source files and logs also exist under ${REPLAY_DIR} with those exact names. All 11 named declarations:
raw_hasDerivAt, rawDifferential_smul, normalized_hasDerivAt, normalizedDifferential_smul, axial_contact_of_phase, entry_mul_deriv, exp_entry_deriv_zero, axial_rotation_entry_deriv_zero, cofinal_divisible, fixed_block_witness, le_ternary_power (namespace PaperContactDonor). The first derivative and scalar phase identity are exact finite polynomial identities, including any zeros of the empty Pfaffian; matrix and source adapter remains separate. NativeContact.lean and TargetWeight.lean are uncompiled candidates pending actual author baseline import availability. Do not count them here.