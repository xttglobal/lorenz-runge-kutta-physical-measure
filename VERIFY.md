# Verification record

Checked on 16 December 2026 from a copy of this repository with no build output for the project, with Lean 4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` (tag `v4.32.0`), the revisions pinned in `lake-manifest.json`, against an already built copy of that Mathlib revision and of its dependencies.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`: `beaeb9098bbfbebc077f9e1cfca1cc72988e1b808a5a3634b9283d2a0c7840dc`. To reproduce, run this at the repository root:

```sh
find . \( -path ./.lake -o -path ./certificates \) -prune -o -type f \( -name '*.lean' -o -name 'lakefile.toml' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The library has 15 modules and 5,274 lines: the root file `LorenzMap.lean` and the 14 modules of `LorenzMap/`. `Axioms.lean` (66 lines) is not part of the library. The only imports outside the repository are Mathlib modules. Every check below was run on exactly these sources.

## Build

`lake build` succeeded (`Build completed successfully (8670 jobs).`, including the replay of the prebuilt dependencies); 247 s wall, on two cores of a shared machine. Lean printed no warnings and no errors.

## Axioms

`lake env lean Axioms.lean` (7 s wall) printed the axioms of the 42 declarations listed there: each depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound` (`Rm_succ_sub` on none, `R_mem_Lam` on `propext` only). `#print axioms` follows the whole dependency closure, including Mathlib.

```
'LorenzMap.theoremA_of_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.transversality' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.false_of_psiData' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.core_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.core_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.core_finite_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.LeafMap.finite_orbit_of_not_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.unstable_mem_Λ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.unstable_sym_mem_Λ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.hit_mem_Lam' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.hit_not_Γ' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Lam_preimage_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Lset_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Lset_pre' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.hleaf_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.preimage_of_statementD' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Jb_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Jb_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Jb_sub_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Rm_succ_sub' does not depend on any axioms
'LorenzMap.closure_Rm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.Lam_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.R_mem_Lam' depends on axioms: [propext]
'LorenzMap.tau_continuousWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.returnMap_continuousWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.rk4_sublevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.rk4_iterate_tendsto_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.ae_tendsto_of_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.ae_generic_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.exists_ae_basin_Fh' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.basin_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.isInvariant_of_mem_basin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.eq_of_basin_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.rk4_null_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.measure_eq_one_of_basin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.tendsto_of_clusterPts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.isInvariant_of_clusterPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LorenzMap.eq_of_invariant_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Control: in the same environment, right after the build, a file outside the repository that imports `LorenzMap.Hypotheses` and proves `LorenzMap.A4 φ sd` by `sorry` makes `#print axioms` print `[propext, sorryAx, Classical.choice, Quot.sound]`, as it should. The control file is not part of this repository.

## Kernel replay

`lake env leanchecker -v <module>`, run once for each of the 15 modules of the library (`LorenzMap` and the 14 modules `LorenzMap.Chain`, `LorenzMap.Convergence`, `LorenzMap.Defs`, `LorenzMap.FlowApprox`, `LorenzMap.Hypotheses`, `LorenzMap.Interval`, `LorenzMap.LeafSpace`, `LorenzMap.Main`, `LorenzMap.OneDim`, `LorenzMap.Physical`, `LorenzMap.ReturnMap`, `LorenzMap.Section`, `LorenzMap.Statistics`, `LorenzMap.Trapping`), replayed every module in the Lean kernel, each with exit code 0 (one at a time, on one core; 162 s wall in total). Given `LorenzMap`, the checker also replays the 14 modules under that name (65 s); each of them was then replayed again on its own (6 to 8 s each).

## Source scan

The `.lean` sources contain no `sorry`, `admit`, `axiom` declaration, `opaque`, `unsafe`, `implemented_by`, `@[extern]`, `native_decide`, `Lean.ofReduceBool` or `set_option`, and no `#eval` or `#check`. The only `#print` commands are those in `Axioms.lean`. The only options set are those of `lakefile.toml` (`autoImplicit = false`).
