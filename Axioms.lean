/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LorenzMap

/-! Kernel axioms of the final theorem and of every declaration named in the results table of
`README.md`. Run with `lake env lean Axioms.lean` after `lake build`. -/

-- Theorem A from the stated hypotheses
#print axioms LorenzMap.theoremA_of_hypotheses

-- Proposition 5.1, and the contradiction that proves Proposition 4.15 on the leaf space
#print axioms LorenzMap.transversality
#print axioms LorenzMap.false_of_psiData

-- Statements (L1) and (L2) on an abstract leaf space
#print axioms LorenzMap.LeafMap.escape
#print axioms LorenzMap.LeafMap.chain
#print axioms LorenzMap.LeafMap.L1
#print axioms LorenzMap.LeafMap.core_fwd
#print axioms LorenzMap.LeafMap.core_meets
#print axioms LorenzMap.LeafMap.core_finite_compl
#print axioms LorenzMap.LeafMap.L2
#print axioms LorenzMap.LeafMap.finite_orbit_of_not_L2

-- The leaf space of N*: hits, preimages, distinctness, statement (D), the set J_b
#print axioms LorenzMap.unstable_mem_Λ
#print axioms LorenzMap.unstable_sym_mem_Λ
#print axioms LorenzMap.hit_mem_Lam
#print axioms LorenzMap.hit_not_Γ
#print axioms LorenzMap.Lam_preimage_section
#print axioms LorenzMap.Lset_dense
#print axioms LorenzMap.Lset_pre
#print axioms LorenzMap.hleaf_distinct
#print axioms LorenzMap.preimage_of_statementD
#print axioms LorenzMap.Jb_open
#print axioms LorenzMap.Jb_forward
#print axioms LorenzMap.Jb_sub_J

-- The return map: closure of images, preimages in Λ, continuity
#print axioms LorenzMap.Rm_succ_sub
#print axioms LorenzMap.closure_Rm
#print axioms LorenzMap.Lam_preimage
#print axioms LorenzMap.R_mem_Lam
#print axioms LorenzMap.tau_continuousWithinAt
#print axioms LorenzMap.returnMap_continuousWithinAt

-- The Runge–Kutta map: the region, and uniform convergence to the flow
#print axioms LorenzMap.rk4_sublevel
#print axioms LorenzMap.rk4_iterate_tendsto_flow

-- Statistics of F_h and of the Runge–Kutta map
#print axioms LorenzMap.ae_tendsto_of_zero_one
#print axioms LorenzMap.ae_generic_of_chain
#print axioms LorenzMap.exists_ae_basin_Fh
#print axioms LorenzMap.basin_of_blocks
#print axioms LorenzMap.isInvariant_of_mem_basin
#print axioms LorenzMap.eq_of_basin_ae
#print axioms LorenzMap.rk4_null_preimage

-- Convergence of μ_h
#print axioms LorenzMap.measure_eq_one_of_basin
#print axioms LorenzMap.tendsto_of_clusterPts
#print axioms LorenzMap.isInvariant_of_clusterPt
#print axioms LorenzMap.eq_of_invariant_generic
