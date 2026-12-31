"""Use the repository's empty-kernel verifier with the packet selector of
#2302 (chidafenxiaogui-alt). The additional check examines both the price and its two applications.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile


def pinned_text(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"input changed: {path}")
    return data.decode()


def replay(research, lean, libraries, stage, modules, roots):
    original = pinned_text(research / "gap_of_theory_20261227/Replay.lean",
                           "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9")
    selector = pinned_text(research / "lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in",
                           "b3a5b16c0d18504c9391874d3d29466d6e3741a23fea143c0534c8d42dd58ed8")
    with tempfile.TemporaryDirectory(prefix="marked-product-kernel-") as fresh:
        driver = Path(fresh)
        code = original.split("def main (args : List String)", 1)[0] + selector.replace("ChargeCalibration", "MarkedProduct")
        marker = "  let all ← closure s.info (roots ++ literals)"
        if code.count(marker) != 1:
            raise ValueError("wrong replay driver")
        check = """  let proof := [`MarkedProduct.for_estimates]
  let finite := [`MarkedProduct.pair]
  let price := [`MarkedProduct.original_product]
  let negative := [`MarkedProduct.sampled_loop, `MarkedProduct.no_power, `MarkedProduct.no_step,
    `MarkedProduct.low_hit, `MarkedProduct.high_hit, `MarkedProduct.erased]
  for n in proof ++ finite ++ price ++ negative do
    unless roots.contains n do refuse s!"missing root {n}"
  let clean := [`LatticeGap.Existence, `LatticeGap.final_of_existence, `GoT.gapOfTheory,
    `LatticeDag.Decay.RunningWitness, `SparseRunning.NativePair, `SparseRunning.NoTraceCancellation,
    `ChargedWave.exclude, `ChargedWave.WaveData, `ChargedWave.pair_of_even, `ChargedWave.EvenSource,
    `ChargedWave.Price, `ChargedWave.Drift, `ChargedWave.odd_floor, `ChargedWave.minus_prod,
    `ChargedWave.priced_even, `ChargedWave.even_bounds, `ChargedWave.Transfer]
  let basic := [`MarkedProduct.common_cut, `MarkedProduct.bounded_center, `MarkedProduct.abel_bound,
    `MarkedProduct.variation, `MarkedProduct.harmonic, `MarkedProduct.weight_sum, `MarkedProduct.growth,
    `MarkedProduct.tail_sum, `MarkedProduct.loop_of_local, `MarkedProduct.exp_prefix,
    `MarkedProduct.compare, `MarkedProduct.last_pos, `MarkedProduct.actual_power]
  let tested := [`MarkedProduct.at_ends, `MarkedProduct.wave_form, `MarkedProduct.phase_error,
    `MarkedProduct.short_error, `MarkedProduct.half_iteration, `MarkedProduct.column_cap,
    `MarkedProduct.read_cap, `MarkedProduct.placed, `MarkedProduct.original_product]
  let grid := [`MarkedProduct.diverges, `MarkedProduct.polynomial, `ChargedWave.beat,
    `ChargedWave.positive_profile, `ChargedWave.modulus_band, `ChargedWave.Pair,
    `LatticeDag.Split.vac_ne, `LatticeDag.Energy.corr_two]
  for (phase, group, deny, demand) in [
      ("price", price, clean ++ [`ChargedWave, `LatticeGap, `MarkedProduct.One,
        `MarkedProduct.oscillation], basic ++ tested),
      ("finite", finite, clean ++ [`MarkedProduct.Selected, `MarkedProduct.Family,
        `MarkedProduct.One, `MarkedProduct.oscillation], basic ++ grid ++
          [`MarkedProduct.scalar_abs, `MarkedProduct.grid_read, `ChargedWave.sum_forward,
           `ChargedWave.plus_prod, `ChargedWave.scalar_cost, `ChargedWave.single_tests,
           `ChargedWave.simultaneous, `SparseRunning.pass_down, `MarkedProduct.block]),
      ("limit", proof, clean ++ [`MarkedProduct.pair, `MarkedProduct.single_source,
        `MarkedProduct.Realized, `ChargedWave.SingleTest, `ChargedWave.finite, `MarkedProduct.One,
        `MarkedProduct.oscillation], basic ++ tested ++ grid ++
          [`MarkedProduct.on_sum, `MarkedProduct.sum_error, `MarkedProduct.layer_limit,
           `MarkedProduct.closed_price, `MarkedProduct.finite_factors, `MarkedProduct.backward,
           `MarkedProduct.both_sides, `MarkedProduct.at_level, `MarkedProduct.fraction_range,
           `MarkedProduct.divide_error, `MarkedProduct.target_scale, `MarkedProduct.placement,
           `MarkedProduct.calibrated, `MarkedProduct.vanishes, `MarkedProduct.survives,
           `MarkedProduct.relative_of_tendsto, `MarkedProduct.pair_of_selected,
           `SparseRunning.successive, `SparseRunning.raw_iff, `SparseRunning.blocks_of_limit]),
      ("controls", negative, clean ++ [`ChargedWave, `LatticeGap, `MarkedProduct.original_product],
        [`MarkedProduct.even_cut, `MarkedProduct.odd_cut, `MarkedProduct.to_cut,
         `MarkedProduct.within_half, `MarkedProduct.two_read, `MarkedProduct.reverse_value])] do
    let used ← closure s.info group
    for (n, _) in used.toList do
      for b in deny do
        if b.isPrefixOf n then refuse s!"forbidden dependency in {phase}: {n}"
    for n in demand do
      unless used.contains n do refuse s!"missing dependency in {phase}: {n}"
    IO.println s!"{phase} dependency check passed, {used.size} constants"
"""
        (driver / "Check.lean").write_text(code.replace(marker, check + marker))
        (driver / "modules.txt").write_text("".join(n + "\n" for n in sorted(modules)))
        (driver / "roots.txt").write_text("".join(n + "\n" for n in sorted(roots)))
        core = lean.parent.parent / "lib/lean"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        subprocess.run([lean, "-j1", "--trust=0", "--run", "Check.lean", stage, core, *libraries],
                       cwd=driver, env=env, check=True)
